-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Invariant join arguments (the last pass).

  An owned join parameter that receives the same variable at every jump is removed, and
  the join body captures that variable instead (`[join]`). A credit then keeps its
  description in the join body, so code generation can omit the stores of unchanged fields
  when it reuses the credit.

  The variable must be in scope at the join point and not be bound in its body or scope:
  every jump then passes the same one. If the body already uses that variable or an
  ancestor, including through a jump to another join, keep the parameter:
  consuming the parameter must leave that use live. The variable must not be borrowed at the
  join point (a borrowed parameter of the definition, lambda or join point it is in, or a path
  below one): the jumps then pass a duplicate of it, and the owned parameter cannot become a
  capture that is borrowed (it may be tested for uniqueness, for example).
  No path below it may be in scope at the join point,
  as the body would bind that path again when it reads the parameter. It is captured for
  one parameter only: two parameters that receive it hold two references (the jumps
  duplicate it), and the body would bind the same paths of both. A field that the branches read themselves is first
  brought into scope: elaboration reads a field where it is used, and `Paths` merges the
  reads only within a scope, before `Contify` makes the join point. When every binder of
  the variable in the scope of the join is a borrowed `[proj]` of the same variable in scope
  at the join point, that read moves to just before it. It cannot fail, and the variable it
  reads is live there, as the branches read it.

  A credit that `Reuse` asks for has no description. If the jumps pass different credits
  with the same declared description, or empty ones (which satisfy every description), the
  parameter gets that description, so the join body can still omit the stores: for example,
  the shared continuation of two branches that both took the block of the same box. Its
  names must be in scope at the join point, as substitution does not follow a name out of
  its scope (such as `z.contents` before the `[unbox]` of `z`); `SinkJoins` moves a join
  into the branch that binds the box.

  A recursive join point can only capture borrowed variables (`[join-rec]`): a borrowed
  parameter becomes a capture when every entry jump (from the scope or the other bodies of
  its group) passes the same variable and every jump in its body passes the parameter itself. The variable must be in scope at the join point
  and not be bound in the body or scope, and its type must not mention the type parameters
  of the join point. It is then borrowed or trivial there, as the jumps in the scope are
  tail calls that lend it.

  In a lambda, a variable is not captured if fields of it are bound outside the lambda:
  substitution names the fields of a captured variable by those paths, and the closure would
  then capture both the variable and its fields. Nor is a persistent variable (`[let-glob]`)
  captured, as the body would count it where it counted the parameter.
-}
module Lidar.Passes.StaticArgs( staticArgsProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.List( transpose )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Lidar.Name( Name )
import Lidar.Syntax
import Lidar.Types( Types(..) )
import Lidar.Traversal( varPath, whole, bindersE, descendAll, descendE, fvE, fvV, joinCaptures, joinRecCaptures, jumpArgs, lamsV, within
                      , bindVal, bindParts, paramPaths )
import Lidar.Passes.Common( mapAll, belowAny, borrowedOf, letGlobs, Scope(..), bindAlt, bindScope, defScope, inScope, restrictScope, scopeOf, substEIn, substJump, valueAt )

staticArgsProgram :: Program -> Program
staticArgsProgram prog = prog{ progDefs = [d{ defBody = jaE (declared (defBody d)) M.empty S.empty (borrowedOf (defParams d)) (defScope d) (defBody d) } | d <- progDefs prog] }
  where
    defParams d = case d of
                    DefFun{ defArgs = ps } -> ps
                    DefVal{} -> []


-- the declared descriptions of the credits that join parameters and `let`s bind in a
-- definition (its binders are fresh), and its persistent variables
data Declared = Declared{ dCredits :: M.Map Path (Maybe Contents), dPersistent :: S.Set Path }

declared :: VExpr -> Declared
declared expr = Declared (credited expr) (letGlobs expr)

credited :: VExpr -> M.Map Path (Maybe Contents)
credited expr = M.union here (getConst (descendAll (\_ e -> Const (credited e)) expr))
  where
    here = case expr of
             Join _ _ ps _ _ -> credits ps
             JoinRec _ ds _ -> M.unions (map (credits . joinParams) ds)
             Let x (VType (SReuse _ _ p) (RProd [])) _ _ -> M.singleton (bindScan x) p
             _ -> M.empty
    credits ps = M.fromList [(bindScan x,p) | (x,_,VType (SReuse _ _ p) (RProd [])) <- ps]

-- Variables used implicitly by jumps to each join in scope.
type Captures = M.Map Name (S.Set Path)

-- `outer` are the paths bound outside the innermost lambda, and `borrowed` the variables in
-- scope that are borrowed with all paths below them
jaE :: Declared -> Captures -> S.Set Path -> S.Set Path -> Scope -> VExpr -> VExpr
jaE decl joins outer borrowed scope expr
  = case expr of
      -- a borrowed parameter that the entry jumps (from the scope and the other bodies of the
      -- group) pass the same variable to, and the jumps in its body the parameter itself
      JoinRec t ds e0
        -> let caps = joinRecCaptures ds
               group = M.fromList [(joinName d,caps) | d <- ds]
               ds1 = [d{ joinBody = jaE decl group outer (borrowedOf (joinParams d)) (scopeOf (paramPaths (joinParams d))) (joinBody d) } | d <- ds]
               e0' = jaE decl (M.union group joins) outer borrowed scope e0
               bound = S.fromList (concatMap bindersE (e0' : map joinBody ds1))
               args j es = transpose (concatMap (jumpArgs j) es) ++ repeat []
               invariant tvs (x,Borrowed,t1) vs@(v : _) ws
                 | all (== v) vs, all (== bindVal x t1) ws, Just ys <- varsOf v
                 , all (\y -> inScope y scope && not (readIn scope y) && S.notMember y bound && not (fieldsOutside y) && capturable y) ys
                 , all (`notElem` tvs) (ftv t1) = Just v
               invariant _ _ _ _ = Nothing
               yss = [once $ zipWith3 (invariant tvs) ps (args j (e0' : [joinBody d' | d' <- ds1, joinName d' /= j])) (args j [body])
                     | JoinDef j tvs ps body <- ds1]
               uncaptured = foldr (.) id [substJump (joinName d) (\ts -> Jump (joinName d) ts . kept ys) | (d,ys) <- zip ds1 yss]
               ds2 = [JoinDef j tvs ps' (uncaptured body) | (JoinDef j tvs ps e1,ys) <- zip ds1 yss, let (ps',body) = capture scope ps ys e1]
           in JoinRec t ds2 (uncaptured e0')
      Join j tvs ps e1 e0
        -> let e1' = jaE decl joins outer (S.union (borrowedOf ps) borrowed) (bindScope (paramPaths ps) scope) e1
               caps = joinCaptures (\k -> M.findWithDefault S.empty k joins) (paramPaths ps) e1'
               e0' = jaE decl (M.insert j caps joins) outer borrowed scope e0
               args0 = transpose (jumpArgs j e0') ++ repeat []
               -- the reads of fields that every jump passes to an owned parameter
               hoisted = [(y,p,i) | ((_,Owned,_),arg : vs) <- zip ps args0, Just y <- [varPath arg], all (== arg) vs, not (inScope y scope)
                                  , y `notElem` bindersE e1', rs@((p,i):_) <- [readsOf y e0'], Just z <- [varPath (whole p)], all (== (p,i)) rs
                                  , length rs == length (filter (== y) (bindersE e0')), inScope z scope]
               e2' = unread (S.fromList [y | (y,_,_) <- hoisted]) e0'
               scope' = bindScope [y | (y,_,_) <- hoisted] scope
               bound = S.fromList (bindersE e1' ++ bindersE e2')
               args = transpose (jumpArgs j e2') ++ repeat []
               -- for each parameter, the variable that every jump passes to it
               invariant (_,Owned,_) vs@(v : _)
                 | all (== v) vs, Just ys <- varsOf v
                 , all (\y -> inScope y scope' && not (readIn scope' y) && S.notMember y bound && not (belowAny caps y)
                               && not (belowAny borrowed y) && not (fieldsOutside y) && capturable y) ys = Just v
               invariant _ _ = Nothing
               ys = once (zipWith invariant ps args)
               -- the description of every credit that the jumps pass to a credit without one
               describe (x,m,VType (SReuse f n Nothing) (RProd [])) vs
                 | (p:qs) <- [descOf v | v <- vs, not (isNoReuse v)], all (== p) qs, Just d <- p, described d
                 = (x,m,VType (SReuse f n (Just d)) (RProd []))
               describe p _ = p
               descOf v = varPath v >>= \y -> M.findWithDefault Nothing y (dCredits decl)
               isNoReuse v = case v of
                               VVal (NoReuse _ _) RUnit -> True
                               _ -> False
               described (Contents _ v _) = all (`inScope` scope') (foldMap fvV v)
               (ps',body) = capture scope' (zipWith describe ps args) ys e1'
               join = Join j tvs ps' body (substJump j (\ts -> Jump j ts . kept ys) e2')
           in foldr (\(y,p,i) -> Proj p i y) join hoisted
      -- the captures of a lambda are owned
      _ -> runIdentity (descendE pure (lamsV (\ps _ e -> Identity (jaE decl M.empty (scopePaths scope) (borrowedOf ps) (lamScope ps e) e)))
                                 (\xs e -> Identity (jaE decl joins outer borrowed (bindAlt expr xs scope) e)) expr)
  where
    -- only the captures are in scope in the body of a lambda (`[lam]`): substitution must not
    -- reuse the outer fields of a captured variable that the body destructures itself
    lamScope ps e = bindScope (paramPaths ps) (restrictScope (fvE e) scope)
    capturable y = not (belowAny (dPersistent decl) y)
    -- the descendants of a path follow it in the order of paths
    fieldsOutside y = maybe False (`within` y) (S.lookupGT y outer)
    -- a descendant of `y` is in scope: the body would bind it again when it reads the parameter
    readIn sc y = maybe False (`within` y) (S.lookupGT y (scopePaths sc))

-- the variables of a value that a parameter can capture: a variable, or a pair of them
varsOf :: VVal -> Maybe [Path]
varsOf v
  = case v of
      _ | Just y <- varPath v -> Just [y]
      VVal (SVar y) (RVar y') -> Just [y,y']
      _ -> Nothing

-- the join body captures the value `v` (variables) instead of each parameter with `Just v`,
-- which the parameters no longer contain
capture :: Scope -> [(Bind,Mode,VType)] -> [Maybe VVal] -> VExpr -> ([(Bind,Mode,VType)],VExpr)
capture scope ps ys body
  = (ps', substEIn (bindScope (paramPaths ps') scope) (valueAt sub) body)
  where
    ps' = kept ys ps
    sub = M.fromList (concat [bindParts x v | ((x,_,_),Just v) <- zip ps ys])

-- capture variables for their first parameter only: the parameters hold separate references,
-- and the paths that the body binds of them would be bound twice
once :: [Maybe VVal] -> [Maybe VVal]
once = go S.empty
  where
    go seen (Just v : vs) | Just ys <- varsOf v, all (`S.notMember` seen) ys = Just v : go (foldr S.insert seen ys) vs
    go seen (_ : vs) = Nothing : go seen vs
    go _ [] = []

-- the arguments of the parameters that are not captured
kept :: [Maybe VVal] -> [a] -> [a]
kept ys vs = [v | (v,Nothing) <- zip vs ys]

-- the variable and field of each borrowed `[proj]` that binds `y`
readsOf :: Path -> VExpr -> [(Val,Int)]
readsOf y expr = here ++ getConst (descendAll (\_ e -> Const (readsOf y e)) expr)
  where
    here = case expr of
             Proj p i x _ | Just _ <- varPath (whole p), x == y -> [(p,i)]
             _ -> []

-- remove the `[proj]`s that bind the variables `ys`
unread :: S.Set Path -> VExpr -> VExpr
unread ys expr
  = case expr of
      Proj _ _ x e | S.member x ys -> unread ys e
      _ -> mapAll (\_ -> unread ys) expr
