-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Inlining of structural values (the last pass).

  A structural value (variables, pairs, injections, `()` and literals) is rebuilt from its
  children at no cost, so `let x = ret v` becomes `e[x := v]`, at any type and however often `x`
  is used: a destructuring of `x` is that of `v`, which selects its alternative. A descendant of `x` is the descendant of `v` at its steps
  (`valueAt`). A name denotes the same value in the whole definition, so the substitution
  applies everywhere, including the descriptions that name `x` out of its scope.

  Afterwards the payload of a `box@r` names the same values as the description of `r`, so
  code generation compares them syntactically to omit the stores of unchanged fields. It runs
  after `StaticArgs`, so that a captured variable is inlined into the join body as well.

  In an enum alternative, a reused payload can name its old enum field instead of the
  equal constructor constant. Only variables still in scope are used; enum values carry no ownership. Descriptions
  and the checking rules stay unchanged.

  Bindings that keep the operand of a dereference or cast named are retained when
  inlining would require a fresh root, and so are those of values that are duplicated as
  a whole (`[dup]` takes a variable). Existentials are not inlined: unpacking a known
  `pack` would substitute its types. Nor is a value that names a persistent variable
  (`[let-glob]`) or one below it: the variable that it is bound to is counted.
  A let that owns references is also retained when a branching destructuring of it can
  consume it implicitly in a trivial alternative (`caseOwners`).
-}
module Lidar.Passes.InlineValues( inlineValuesProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Monoid( Any(..) )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( runIdentity )
import Data.Maybe( fromMaybe )
import Lidar.Syntax
import Lidar.Types( posField )
import Lidar.Traversal( varPath, tupleValues, injection, Visit(..), bindersE, descendA, descendAll, descendE, fvV, lamsV, visitVal, child, scrutVar
                      , subexprs, visitV, descendS, descendR, root, bindTys, bindParts, whole )
import Lidar.Passes.Common( mapAll, belowAny, borrowedOf, letGlobs, defGamma, descendTyped, defScope, perBody, Replacement(..), Subst, replacementFree, substEIn, substVars, substVType, trivialTy, valueAt )
import Lidar.Env( Env, envOf, M, ask, evalM, liftE, local )
import Lidar.Query( Gamma, inferVar, lamGamma )

-- the structural values bound by lets
type Values = M.Map Path Val

inlineValuesProgram :: Program -> (Program,[String])
inlineValuesProgram prog
  = perBody (\d -> evalM (reuseE (defBody d)) (envOf inlined,defGamma d,M.empty) ()) inlined
  where
    inlined = prog{ progDefs = map (inlineDef (envOf prog)) (progDefs prog) }

inlineDef :: Env -> Def -> Def
inlineDef env def
  = case def of
      DefFun{ defArgs = ps } -> def{ defArgs = [(x,m,substVType sub t) | (x,m,t) <- ps], defRes = substVType sub (defRes def), defBody = body }
      DefVal{} -> def{ defType = substVType sub (defType def), defBody = body }
  where
    (bindings,scruts,splitBoxes,tested) = valuesE (defBody def)
    -- A structural let can own a copy of a borrowed reference. A uniqueness
    -- test on that copy needs its owning root even when the pointers are equal.
    allVals = M.map snd (M.filter canInline (M.withoutKeys bindings tested))
    -- A join captures each owner once. Substituting a borrowed parameter for
    -- its owned copy can make a drop of the copy consume the borrowed capture.
    canInline (t,v) = trivialTy env t || not (any (belowAny borrowed) (fvV (whole v)))
    borrowed = borrowedIn (defBody def) <> case def of
                 DefFun{ defArgs = ps } -> borrowedOf ps
                 DefVal{} -> S.empty
    -- A dereference or cast of a variable binds a child of its operand path.
    -- Keep that path when substituting a literal would require a fresh root.
    kept = S.fromList [root n | x@(Path n _) <- S.toList scruts, Just (Replace _) <- [known allVals x]]
    -- Taking a box removes its path from scope. Keep separate roots when inlining
    -- would give another binder that same path: it may still be used after the take,
    -- including as a capture of a join reached from the unique branch.
    taken = S.map (resolved allVals) splitBoxes
    aliases = M.fromListWith S.union [(y,S.singleton x) | x <- bindersE (defBody def), let y = resolved allVals x, S.member y taken]

    separate | S.null taken || M.null allVals = S.empty
             | otherwise = S.fromList [root n | xs <- M.elems aliases, S.size xs > 1, Path n _ <- S.toList xs]
    candidates = M.filter (not . any (belowAny globs) . fvV . whole) (M.withoutKeys allVals (S.union kept separate))
    globs = letGlobs (defBody def)
    -- Only a let that owns references needs a distinct root for case accounting.
    counted = M.keysSet (M.filter (not . trivialTy env . fst) bindings)
    -- Retaining a structural let can leave a path named that previously resolved
    -- to a constructor. Check the remaining substitutions against those names.
    vals = complete (protectCases candidates)
    -- a `let` goes away only with all of its parts
    complete vs = M.withoutKeys vs (S.fromList [y | ys <- letParts (defBody def), any (`M.notMember` vs) ys, y <- ys])
    protectCases vs
      | S.null keep = vs
      | otherwise = protectCases (M.withoutKeys vs keep)
      where
        owning = M.keysSet vs `S.intersection` counted
        keep | S.null owning = S.empty
             | otherwise = caseOwners vs (defBody def) `S.intersection` owning
    sub = known vals
    body = substEIn (defScope def) sub (inlineE vals (defBody def))

-- The borrowed parameters of join points and closures in an expression.
borrowedIn :: VExpr -> S.Set Path
borrowedIn expr = here <> getConst (descendE pure (lamsV lam) (\_ e -> Const (borrowedIn e)) expr)
  where
    lam ps _ e = Const (borrowedOf ps <> borrowedIn e)
    here = case expr of
             Join _ _ ps _ _ -> borrowedOf ps
             JoinRec _ ds _ -> S.unions (map (borrowedOf . joinParams) ds)
             _ -> S.empty

-- the value of a variable, in terms of variables that are not inlined
known :: Values -> Subst
known vals x = resolve <$> valueAt vals x
  where
    resolve (Rename y) = fromMaybe (Rename y) (known vals y)
    resolve (Replace v) = Replace (runIdentity (visitVal parts v))
    parts = substVars (known vals) (Visit (descendS pure parts) (descendR parts))

-- The path a variable will have if it stays a variable after substitution.
resolved :: Values -> Path -> Path
resolved vals x = case known vals x of
                    Just (Rename y) -> y
                    _ -> x

structural :: VVal -> Bool
structural (VVal s _) = scan s
  where
    -- All raw values are structural.
    scan v = case v of
      SVar _ -> True
      STuple ws -> all scan ws
      SInj _ _ w -> scan w
      SUnit -> True
      SLit _ -> True
      _ -> False

valuesE :: VExpr -> (M.Map Path (Ty,Val),S.Set Path,S.Set Path,S.Set Path)
valuesE expr = here <> getConst (descendAll (\_ e -> Const (valuesE e)) expr)
  where
    here = case expr of
             Let x t (Ret v) _ | structural v -> (M.fromList (structuralParts x t v),mempty,mempty,mempty)
             Deref (SVar x) _ _ -> (mempty,S.singleton x,mempty,mempty)
             LetCast (SVar x) _ _ _ -> (mempty,S.singleton x,mempty,mempty)
             Dup _ x _ -> (mempty,S.singleton x,mempty,mempty)
             Destruct x _ -> (mempty,mempty,S.singleton x,mempty)
             ReuseBox x _ _ -> (mempty,mempty,S.singleton x,mempty)
             Lock x _ -> (mempty,mempty,S.singleton x,mempty)
             IfUnique (Path n _) _ _ -> (mempty,mempty,mempty,S.singleton (root n))
             _ -> mempty

-- the parts of a `let` of a structural value, with their types and values
structuralParts :: Bind -> VType -> VVal -> [(Path,(Ty,Val))]
structuralParts x t v = [(y,(ty,u)) | (y,u) <- bindParts x v, Just ty <- [lookup y (bindTys x t)]]

-- the variables of the parts of each `let` of a structural value
letParts :: VExpr -> [[Path]]
letParts expr = here ++ getConst (descendAll (\_ e -> Const (letParts e)) expr)
  where
    here = case expr of
             Let x t (Ret v) _ | structural v -> [map fst (structuralParts x t v)]
             _ -> []

-- A branching destructuring can consume its scrutinee implicitly in a trivial
-- alternative. Preserve both owners when substitution would identify nested
-- tests. Even a single test needs its owner if the other alternatives diverge:
-- CheckLinear then counts the references held by that owner. A jump can reach
-- a diverging join. Sibling branches have independent scopes.
caseOwners :: Values -> VExpr -> S.Set Path
caseOwners vals = snd . visit S.empty M.empty
  where
    -- The trivial arm can also discard a use of a different copy if that
    -- copy is substituted into the scrutinee's reference count.
    copies = M.fromListWith S.union
               [(m,S.singleton x) | x <- M.keys vals, Just v <- [known vals x], Path m _ <- S.toList (replacementFree v)]

    visit joins active expr
      | Just x@(Path n _) <- scrutVar expr, _:_:_ <- subexprs expr
      = let y@(Path m _) = resolved vals x
            (mayDiverge,kept) = children joins (M.insert y x active) expr
            held = if getAny mayDiverge then S.insert (root n) (M.findWithDefault S.empty m copies) else S.empty
            owners = case M.lookup y active of
                       Just z@(Path k _) | z /= x -> S.fromList [root n,root k]
                       _ -> S.empty
        in (mayDiverge,owners <> held <> kept)
      | otherwise = case expr of
                      Unreachable{} -> (Any True,S.empty)
                      Jump j _ _ -> (Any (S.member j joins),S.empty)
                      Join j _ _ body e ->
                        let (mayDiverge,bodyOwners) = visit joins active body
                            joins' = (if getAny mayDiverge then S.insert else S.delete) j joins
                            (result,owners) = visit joins' active e
                        in (result,bodyOwners <> owners)
                      _ -> children joins active expr
    children joins active = getConst . descendAll (\_ e -> Const (visit joins active e))

-- remove the lets of the inlined values, and the forms that use them as a whole
inlineE :: Values -> VExpr -> VExpr
inlineE vals expr
  = case expr of
      Let x _ (Ret v) e | structural v, all ((`M.member` vals) . fst) (bindParts x v) -> inlineE vals e
      Proj p _ _ e
        | Just z <- varPath (whole p), Just (Replace v) <- known vals z
        , Just _ <- tupleValues (whole v) -> inlineE vals e
      CaseV p alts
        | Just z <- varPath (whole p), Just (Replace v) <- known vals z
        , Just i <- injection v, (e:_) <- [e | (j,_,e) <- alts, j == i] -> inlineE vals e
      _ -> mapAll (\_ -> inlineE vals) expr

-- The enum facts are local to a branch, unlike the structural lets above.
type Reuse = M (Env,Gamma,M.Map Path RVal) ()

-- In an alternative of a case on an enum, the enum is known.
reuseE :: VExpr -> Reuse VExpr
reuseE expr
  = do (env,g,facts) <- ask
       let under g' = local (const (env,g',facts)) . reuseE
       case expr of
         CaseV p alts | Just z <- varPath (whole p), Right (R r) <- inferVar g z, enumType r
           -> CaseV (RV (RVar z)) <$> sequence [(,,) i x <$> local (const (env,M.insert x (S (SProd [])) g,M.insert z (RInj i r RUnit) facts)) (reuseE e)
                                           | (i,x,e) <- alts]
         _ -> descendTyped env g reuseV under expr

enumType :: RType -> Bool
enumType (RSum ts) = not (null ts) && all ((== RProd []) . snd) ts
enumType _ = False

reuseV :: Visit Reuse
reuseV = Visit (descendS reuseA reuseV) pure

reuseA :: AVal -> Reuse AVal
reuseA val
  = case val of
      BoxAt r v -> do (_,g,facts) <- ask
                      v' <- visitV reuseV v
                      t <- liftE (inferVar g r)
                      return (BoxAt r (case t of
                        S (SReuse _ _ (Just (Contents _ (Just (VVal SUnit old)) _)))
                          | VVal SUnit new <- v' -> VVal SUnit (restore g facts old new)
                        _ -> v'))
      Lam ps r e -> Lam ps r <$> local (\(env,g,_) -> (env,lamGamma ps e g,M.empty)) (reuseE e)
      _ -> descendA pure reuseA reuseV val

-- Prefer the old field's variable only where the branch proves it equals the new constant.
-- Description names may be out of scope, and must not become runtime uses.
restore :: Gamma -> M.Map Path RVal -> RVal -> RVal -> RVal
restore g facts old new
  | RVar x <- old, Just (R r) <- M.lookup x g, enumType r, M.lookup x facts == Just new
  = RVar x
  | RTuple ws <- new, RVar x <- old
  = RTuple [restore g facts (RVar (child x (SField i (posField i)))) w | (i,w) <- zip [0..] ws]
  | RTuple ws <- new, RTuple xs <- old, length xs >= length ws
  = RTuple (zipWith (restore g facts) xs ws)
  | otherwise = new
