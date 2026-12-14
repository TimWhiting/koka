-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Extraction of closed values (after Perceus and reuse).

  A function that builds a closed value builds it afresh on every call. A value is closed if it
  is ground (`Lidar.Ground`: literals, boxes, injections, tuples, and calls that the client
  evaluates), except that it may also read globals outside the recursive group of the function (by
  a `let glob`) and build closures whose captures are closed. This pass moves such values into
  top-level values: every closed `let` and every maximal closed operand of non-closed code, if
  the value allocates (a box, a string, a closure with captures, or a constant-evaluated call) and has a
  pointer type without type variables. Each becomes a `DefVal` `f@closed<n>` whose body is a
  single value (or constant-evaluated call): the extracted values and the globals it is built from are read
  by `let glob`s (`[let-glob]`), the other closed values it is built from appear as their
  values. A closure reads or binds its captures that way at the start of its body, so that it
  has no captures left. Structurally equal values share one global. C generation writes a
  ground global as static data.

  The pass runs after `Reuse`, so a construction that takes a reuse credit (`box@r`) is not
  ground and stays: only fresh allocations move, and no allocation moves to a consumer that
  would have reused it. An extracted `let` becomes a `let glob` of its global, and an extracted
  operand is read by a `let glob` before the node that uses it. Their variables are persistent,
  so their owned uses need no `dup`: the pass removes the dups and drops that Perceus gave an
  extracted `let`, and the uniqueness tests of it and of the variables below it (`persist`),
  after expanding each `reuse` of a box below a closed `let` by its definition (`unfoldReuses`).
  The values that an extracted value consumed lose a consumption: a closed `let` whose
  occurrences were all in replaced values is removed, any other that is not persistent gets a
  `drop` in place of the consumption.

  Closed values cannot have effects or diverge. The pass also extracts closed calls: calls with
  closed arguments of functions that the client declares extractable (pure; an action takes
  the world token, which is never closed). The globals that closed values may read are also
  those the client declares extractable. A global is initialised on demand, at its first use,
  if it calls a function that is not constant-evaluated or reads (outside closures) a global other than one
  of the values extracted before that are initialised when the program is loaded; its body
  reads an extracted argument by a `let glob`, for an owned parameter as for a borrowed one. A
  call that refers to the recursive group of its function, directly or through its arguments,
  is not extracted, as its initialisation could need itself, and a value never reads a global
  of the group. The extracted values come first in the program; those initialised when it is
  loaded read no global but each other, so a client that cannot write one statically can
  initialise it before any other value.
-}
module Lidar.Passes.ExtractClosed( extractClosedProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad( foldM, zipWithM )
import Control.Monad.State( State, gets, runState, state )
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.List( sortOn )
import Data.Monoid( All(..), Any(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Types( Types(ftv), inst, isPtr )
import Lidar.Traversal( varPath, Visit(..), descendA, descendV, descendAll, descendE, fvA, fvE, fvV, globalsE, globalsV
                      , sameBlock, stepsFrom, within, visitV, descendS, descendR, owning, root, bindPaths, bindAt, valAt
                      , scanBind, bindVar, hasRaw )
import Lidar.Ground( GroundBind(..), bindVals )
import Lidar.Env( Env(..), envOf, M, ask, evalM, liftE )
import Lidar.Query( Gamma, reuseDef, sortedTy )
import Lidar.Passes.Common( recGroups, paramModes, trivialTy, defGamma, typedChildren, NameSupply, dropValue, freshFor, freshPathFrom, mapAll, renameE, renameV, scopeOf, tvarsV )

-- | Extract the closed ground values and calls of the functions of a program that do not opt
-- out of it, given the functions whose calls the client evaluates and those whose calls it can
-- initialise on demand.
extractClosedProgram :: (Name -> Bool) -> (Name -> Bool) -> Program -> (Program,[String])
extractClosedProgram constEval extractable prog
  = ( prog{ progSigs = M.union (progSigs prog) (M.fromList [(x,SigVal [] t) | DefVal x _ _ t _ <- new])
          , progDefs = new ++ map fst results }
    , concatMap snd results )
  where
    (results,st) = runState (mapM closedDef (progDefs prog)) (St M.empty [] 0 S.empty)
    new = reverse (stDefs st)
    groups = recGroups globalsE prog
    closedDef def = case def of
                      DefFun{} | passExtract (defPasses def)
                        -> do let group = M.findWithDefault S.empty (defName def) groups
                                  lets = fst (closedLets (envSigs (envOf prog)) constEval extractable group (defBody def))
                              r <- either (return . Left) (closedBody (envOf prog) constEval extractable group)
                                          (unfoldReuses (envOf prog) (M.keysSet lets) def)
                              return (either (\err -> (def,[show (defName def) ++ ": " ++ err]))
                                             (\body -> (def{ defBody = body },[])) r)
                      _ -> return (def,[])

-- the globals made so far by their bodies, the new definitions (last first), the next number,
-- and the new globals initialised when the program is loaded
data St = St{ stKeys :: M.Map String Name, stDefs :: [Def], stNext :: Int, stAtLoad :: S.Set Name }

-- the closed `let`s (and `let glob`s) of a function: their types, values, and index in the
-- order of binding
type Grounds = M.Map Path (VType,GroundBind,Int)

-- the variables that the closed `let`s of constant-evaluated calls drop after the call
type Dropped = M.Map Path [Path]

closedBody :: Env -> (Name -> Bool) -> (Name -> Bool) -> S.Set Name -> Def -> State St (Either String VExpr)
closedBody env constEval extractable group def
  = do -- the globals that lets stand for: those they read, then the extracted lets, in the
       -- order of binding, so that each finds its dependencies
       letNames <- foldM (\m x -> case letBody env gs m x of
                                    Just b -> do g <- global constEval (globalTypes gs m) f b (fst3 (gs M.! x))
                                                 return (M.insert x g m)
                                    Nothing -> return m)
                         (M.mapMaybe readOf gs) (sortOn index (filter (candidate gs) (M.keys gs)))
       let (body',operands) = extractOperands gs letNames (defBody def)
       opNames <- mapM (\(_,v,t) -> global constEval (globalTypes gs letNames) f (Ret v) t) operands
       let ops = M.fromList (zip (map placeholder [0 ..]) (zip opNames [v | (v,_,_) <- operands]))
           kept = keptLets gs letNames body'
       -- the rewritten body reads the new globals
       sigs <- gets (\st -> M.fromList [(x,SigVal [] t) | DefVal x _ _ t _ <- stDefs st])
       let env' = env{ envSigs = M.union (envSigs env) sigs }
       return (evalM (rewrite env' gs dropped kept letNames ops body') (env',defGamma def) (freshFor def))
  where
    f = defName def
    (gs,dropped) = closedLets (envSigs env) constEval extractable group (defBody def)
    index x = let (_,_,i) = gs M.! x in i
    readOf (_,b,_) = case b of
                       GGlob g [] -> Just g
                       _ -> Nothing

fst3 :: (a,b,c) -> a
fst3 (a,_,_) = a

rootOf :: Path -> Path
rootOf (Path x _) = root x

-- The closed lets of a body, in the order of binding (with lambdas): a let is closed if its
-- value is, or if it calls a constant-evaluated function with closed arguments (then drops the arguments
-- that it passes to borrowed parameters), given those bound before; a `let glob` is closed if
-- it reads a global that closed values may read, without type arguments. A closed call (of an
-- extractable function, given its type arguments) counts as a constant-evaluated call unless its arguments
-- refer to the recursive group, also through the values of the closed lets they use.
closedLets :: Sigs -> (Name -> Bool) -> (Name -> Bool) -> S.Set Name -> VExpr -> (Grounds,Dropped)
closedLets sigs constEval extractable group body = (grounds,drops)
  where
    (grounds,drops,_) = foldl add (M.empty,M.empty,S.empty) (zip [0..] (lets body))
    -- the closed lets so far, their drops, and those that refer to the recursive group
    add (gs,ds,recs) (i,(x,t,e1))
      = let ground v = closedV (M.keysSet gs) v
            refers v = not (S.disjoint group (globalsV v)) || any (`S.member` recs) (S.toList (fvV v))
            mark vs = if any refers vs then S.insert x recs else recs
        in case e1 of
             Left (g,[]) | readable extractable group g -> (M.insert x (t,GGlob g [],i) gs,ds,recs)
             Left _ -> (gs,ds,recs)
             Right (Ret v) | ground v -> (M.insert x (t,GValue v,i) gs,ds,mark [v])
             Right e | Just (g,tys,vs,zs) <- callThenDrops e, all ground vs && all (`M.member` gs) zs
                     , all (null . ftv) tys
                     , constEval g || (readable extractable group g && not (any refers vs))
                 -> (M.insert x (t,GCall g tys vs,i) gs, M.insert x zs ds, mark vs)
             Right _ -> (gs,ds,recs)
    lets e = case e of
               Let x t e1 e2 | Just y <- bindVar x t, Just _ <- callThenDrops e1 -> (y,t,Right e1) : lets e2
               Let x t e1 _ | Just y <- bindVar x t -> (y,t,Right e1) : descend e
               LetGlob x g tys e2 | Just (SigVal tvs t) <- M.lookup g sigs, let t' = inst tvs tys t
                                  , Just y <- bindVar x t' -> (y,t',Left (g,tys)) : lets e2
               _ -> descend e
    descend e = concat (getConst (descendAll (\_ e' -> Const [lets e']) e))

-- A call, or a call bound to a variable, then drops of variables (as Perceus drops arguments at
-- borrowed parameters after the call), then the variable: the call and the dropped variables.
callThenDrops :: VExpr -> Maybe (Name,[AType],[VVal],[Path])
callThenDrops e
  = case e of
      Call g tys vs -> Just (g,tys,vs,[])
      Let r t (Call g tys vs) rest -> do y <- bindVar r t
                                         zs <- drops y rest
                                         Just (g,tys,vs,zs)
      _ -> Nothing
  where
    drops r rest = case rest of
                     Ret v | varPath v == Just r -> Just []
                     Drop z e' -> (z:) <$> drops r e'
                     Deref (SVar z) y (Drop y' e') | y == y' -> (z:) <$> drops r e'
                     _ -> Nothing

-- the globals that closed values may read: the extractable ones outside the recursive group
readable :: (Name -> Bool) -> S.Set Name -> Name -> Bool
readable extractable group g = extractable g && not (S.member g group)

-- | Whether a value is closed, given the closed lets in scope: it is ground
-- (`Lidar.Ground.groundV`), except that it may build closures whose captures are closed lets.
-- Its annotations and witnesses must also be closed in the scope of the new global.
closedV :: S.Set Path -> VVal -> Bool
closedV bound v = cv v && null (tvarsV S.empty v)
  where
    cv val = case val of
               _ | Just x <- varPath val -> S.member x bound
               VVal SUnit (RLit (LitFloat _)) -> False
               VVal SUnit (RLit (LitFloat32 _)) -> False
               VVal Hole RUnit -> False
               VVal (Context _ _) RUnit -> False
               VVal (NoReuse _ _) RUnit -> False
               VVal (Null _) RUnit -> False
               _ -> getAll (getConst (descendV (Const . All . ca) (Inspect (All . cv)) val))
    ca a = case a of
             Lam{} -> fvA a `S.isSubsetOf` bound
             Scalar _ -> False
             OpenCon{} -> False
             BoxAt{} -> False
             _ -> getAll (getConst (descendA (const (Const (All False))) (Const . All . ca) (Inspect (All . cv)) a))

-- the closed variables of a closed let's value
depsOf :: Grounds -> Path -> [Path]
depsOf gs x = let (_,b,_) = gs M.! x in S.toList (S.unions (map fvV (bindVals b)))

-- A closed let is a candidate for extraction if it allocates and has a pointer type without
-- type variables, as have the lets it is built from.
candidate :: Grounds -> Path -> Bool
candidate gs x = isPtr (fst3 (gs M.! x)) && closedTypes gs [x] && allocates gs (VVal (SVar x) RUnit)

closedTypes :: Grounds -> [Path] -> Bool
closedTypes gs xs = all (\y -> null (ftv (fst3 (gs M.! y)))) (S.toList (reach gs xs))

-- the closed lets that the given ones are built from, including themselves
reach :: Grounds -> [Path] -> S.Set Path
reach gs = go S.empty
  where
    go seen [] = seen
    go seen (x:xs)
      | S.member x seen = go seen xs
      | otherwise = go (S.insert x seen) (depsOf gs x ++ xs)

-- whether building a closed value allocates (a closure allocates if it has captures)
allocates :: Grounds -> VVal -> Bool
allocates gs val
  = case val of
      _ | Just x <- varPath val -> case M.lookup x gs of
                 Just (_,GValue v,_) -> allocates gs v
                 Just (_,GCall{},_) -> True
                 Just (_,GGlob{},_) -> False
                 Nothing -> False
      VVal (Ptr _ a) RUnit -> allocatesA a
      _ -> getAny (getConst (descendV (Const . Any . allocatesA) (Inspect (Any . allocates gs)) val))
  where
    allocatesA a = case a of
                     Box _ -> True
                     Constant _ -> True
                     Lam{} -> not (S.null (fvA a))
                     _ -> getAny (getConst (descendA (const (Const (Any False))) (Const . Any . allocatesA) (Inspect (Any . allocates gs)) a))

-- The value of a closed value in the body of a global: the lets it is built from that stand
-- for globals as variables named after those globals (`readGlobals` reads them), the other
-- closed lets as their values. A closure binds its captures so at the start of its body, which
-- owns them (a persistent one needs no `drop`, see `persist`), and reads the globals there.
-- Nothing if it needs a constant-evaluated call that is not extracted.
expand :: Grounds -> M.Map Path Name -> VVal -> Maybe VVal
expand gs names = visitV go
  where
    go = Visit goS goR
    goS (SVar x)
      | Just g <- M.lookup x names = Just (SVar (root g))
      | Just (_,GValue (VVal v RUnit),_) <- M.lookup x gs = goS v
      | otherwise = Nothing
    goS v = descendS goA go v
    goR (RVar x)
      | Just g <- M.lookup x names = Just (RVar (root g))
      | Just (_,GValue (VVal SUnit v),_) <- M.lookup x gs = goR v
      | otherwise = Nothing
    goR v = descendR go v
    goA a = case a of
              Lam ps r e -> do e' <- foldM capture e (S.toList (fvA a))
                               Just (Lam ps r (readGlobals "c" (globalTypes gs names) e'))
              _ -> descendA pure goA go a
    capture e x = let t = fst3 (gs M.! x)
                  in case M.lookup x names of
                       Just g -> Just (LetGlob (bindAt t x) g [] (persist x e))
                       Nothing -> do v <- visitV go (valAt t x)
                                     Just (Let (bindAt t x) t (Ret v) e)

-- the types of the globals that closed lets stand for
globalTypes :: Grounds -> M.Map Path Name -> M.Map Name VType
globalTypes gs names = M.fromList [(g,fst3 (gs M.! x)) | (x,g) <- M.toList names]

-- The body of the global of a closed let, given the globals that the lets before stand for (see
-- `expand`). A closed call passes a let that stands for a global to a borrowed parameter,
-- another value only without a `ptr` (which is owned, as a nullary constructor is), and to a
-- unique one nothing that allocates or reads a global; Nothing if it cannot.
letBody :: Env -> Grounds -> M.Map Path Name -> Path -> Maybe VExpr
letBody env gs names x
  = case gs M.! x of
      (_,GValue v,_) -> Ret <$> expand gs names v
      (_,GCall g tys vs,_) -> Call g tys <$> zipWithM arg (paramModes env g (length vs)) vs
      (_,GGlob{},_) -> Nothing
  where
    arg m v = case (m,v) of
                (Owned,_) -> expand gs names v
                (Borrowed,_) | Just y <- varPath v, Just g <- M.lookup y names ->
                  Just (if hasRaw v then VVal SUnit (RVar (root g)) else VVal (SVar (root g)) RUnit)
                (Borrowed,_) | not (allocates gs v), Just v' <- expand gs names v, noPtr v' -> Just v'
                (Unique,_) | not (allocates gs v), Just v' <- expand gs names v, S.null (fvV v') -> Just v'
                _ -> Nothing

-- whether a value has no `ptr`
noPtr :: VVal -> Bool
noPtr val
  = case val of
      VVal (Ptr _ _) RUnit -> False
      _ -> getAll (getConst (descendV (const (Const (All True))) (Inspect (All . noPtr)) val))

-- The global of an extracted value with a body (from `expand`) and a type: an existing one with
-- the same body, or a new one, initialised on demand if its body calls a function that is not
-- constant-evaluated or reads (outside closures) a global other than those made before that are
-- initialised when the program is loaded.
global :: (Name -> Bool) -> M.Map Name VType -> Name -> VExpr -> VType -> State St Name
global constEval tys f marked t
  = state $ \st ->
      case M.lookup key (stKeys st) of
        Just g -> (g,st)
        Nothing -> let g = makeHiddenName ("closed" ++ show (stNext st)) f
                       reads = not (all (\(Path h _) -> S.member h (stAtLoad st)) (S.toList (fvE marked)))
                       onDemand = reads || case marked of
                                             Call h _ _ -> not (constEval h)
                                             _ -> False
                   in (g, st{ stKeys = M.insert key g (stKeys st)
                            , stDefs = DefVal g [] (if onDemand then OnDemand else AtLoad) t body : stDefs st
                            , stNext = stNext st + 1
                            , stAtLoad = (if onDemand then id else S.insert g) (stAtLoad st) })
  where
    body = readGlobals "g" tys marked
    key = show body ++ show t

-- An expression in which `expand` named the globals it reads after them (its free variables
-- with the given types), with `let glob`s that read them into variables with the given prefix
-- (a closure in the body of a global has its own, so that it shadows none).
readGlobals :: String -> M.Map Name VType -> VExpr -> VExpr
readGlobals prefix tys e = foldr (\(y,g,t) -> LetGlob (bindAt t y) g []) (renameE (M.fromList [(root g,y) | (y,g,_) <- reads]) e) reads
  where
    reads = [(root (newHiddenName (prefix ++ show i)),g,t) | (i,(g,t)) <- zip [0 :: Int ..] [(g,t) | Path g [] <- S.toList (fvE e), Just t <- [M.lookup g tys]]]

-- A placeholder for the global of the i-th extracted operand.
placeholder :: Int -> Name
placeholder i = newHiddenName ("closed-operand" ++ show i)

-- The maximal closed operands of non-closed code that allocate and have a closed pointer type
-- (a string, or a pointer to a block), replaced by placeholders, in order, with their values
-- in the body of their global and their types.
extractOperands :: Grounds -> M.Map Path Name -> VExpr -> (VExpr,[(VVal,VVal,VType)])
extractOperands gs names body = (body',reverse ops)
  where
    (body',ops) = runState (goE body) []
    goE :: VExpr -> State [(VVal,VVal,VType)] VExpr
    goE e = case e of
              Let x t e1 e2 | Just y <- bindVar x t, M.member y gs -> Let x t e1 <$> goE e2
              _ -> descendE pure goV (\_ e' -> goE e') e
    goV :: Visit (State [(VVal,VVal,VType)])
    goV = Visit goS pure
    goS s = case operandType v of
              Just t | closedV (M.keysSet gs) v
                       && allocates gs v && closed v t
                     , Just v' <- expand gs names v
                -> state (\os -> (SVar (root (placeholder (length os))), (v,v',t) : os))
              _ -> descendS goA goV s
      where v = VVal s RUnit
    goA :: AVal -> State [(VVal,VVal,VType)] AVal
    goA a = case a of
              Lam ps r e -> Lam ps r <$> goE e
              _ -> descendA pure goA goV a
    closed v t = null (ftv t) && closedTypes gs (S.toList (fvV v))

operandType :: VVal -> Maybe VType
operandType v = case v of
                  VVal (Ptr t _) RUnit -> Just (VType (SPtr t) (RProd []))
                  _ -> Nothing

-- The closed lets that stay: those that non-closed code still uses after the extraction of its
-- operands, and the values that those that stand for no global are built from.
keptLets :: Grounds -> M.Map Path Name -> VExpr -> S.Set Path
keptLets gs names body = go S.empty (S.toList used)
  where
    (parts,rest) = strip body
    owners = M.fromList parts
    used = S.filter (`M.member` gs) (S.map (owner . rootOf) (fvE rest))
    owner x = M.findWithDefault x x owners
    go seen [] = seen
    go seen (x:xs)
      | S.member x seen = go seen xs
      | M.member x names = go (S.insert x seen) xs
      | otherwise = go (S.insert x seen) (depsOf gs x ++ xs)
    -- Strip closed lets, remembering that even a use of the unit part keeps the let.
    strip e = case e of
                Let x t _ e2 | Just y <- bindVar x t, M.member y gs ->
                  let (ps,e') = strip e2 in ([(p,y) | p <- bindPaths x, p /= y] ++ ps,e')
                _ -> descendAll (\_ e' -> strip e') e

-- The body of a `let glob` that binds `x` in place of an owned variable: without the dups and
-- drops of `x` and of the variables below it with its blocks, which are persistent, and with each
-- uniqueness test of a variable below `x` replaced by its shared branch: those variables are
-- borrowed, and their blocks are never unique, as the global keeps a reference to them. The dups
-- of the contents of its boxes stay, as these are still counted.
persist :: Path -> VExpr -> VExpr
persist x = go
  where
    mine p = p `within` x && all sameBlock (stepsFrom x p)
    go e = case e of
             Dup _ p e' | mine p -> go e'
             Drop p e' | mine p -> go e'
             IfUnique p _ e2 | p `within` x -> go e2
             _ -> mapAll (const go) e

-- A definition with each `reuse` of a box below one of the variables `xs` replaced by its
-- definition (`reuseDef`): the closed lets among them may be extracted, which makes the box
-- borrowed, and `persist` then leaves the shared branch of the definition.
unfoldReuses :: Env -> S.Set Path -> Def -> Either String Def
unfoldReuses env xs def
  | S.null xs = Right def
  | otherwise = (\b -> def{ defBody = b }) <$> evalM (go (defBody def)) (env,defGamma def) ()
  where
    go e = case e of
             ReuseBox t r e' | any (t `within`) xs
               -> do (_,g) <- ask
                     liftE (reuseDef g t r e') >>= go
             _ -> typedChildren go e

-- the variables that a value consumes, with the captures of its closures
consumed :: VVal -> [Path]
consumed val
  | Just x <- varPath val = [x]
  | otherwise = getConst (descendV (Const . consumedA) (Inspect consumed) val)
  where
    consumedA a = case a of
                    Lam{} -> S.toList (fvA a)
                    _ -> getConst (descendA (const (Const [])) (Const . consumedA) (Inspect consumed) a)

-- the placeholders in a value, outside lambdas
placeholdersIn :: M.Map Name a -> VVal -> [Name]
placeholdersIn ops = go
  where
    go val
      | Just (Path p []) <- varPath val, M.member p ops = [p]
      | otherwise = getConst (descendV (Const . inA) (Inspect go) val)
    inA a = getConst (descendA (const (Const [])) (Const . inA) (Inspect go) a)

type R = M (Env,Gamma) NameSupply

-- The body with the extracted lets reading their globals (`[let-glob]`), the lets that are not
-- kept removed, and each node with extracted operands reading their globals before it, with a
-- drop of each kept let that lost a consumption before the node that lost it.
rewrite :: Env -> Grounds -> Dropped -> S.Set Path -> M.Map Path Name -> M.Map Name (Name,VVal) -> VExpr -> R VExpr
rewrite env gs dropped kept letNames ops = go
  where
    go e = case e of
             Let x t _ e2 | Just y <- bindVar x t, Just (_,b,_) <- M.lookup y gs ->
               case M.lookup y letNames of
                 _ | not (S.member y kept) -> lose (consumedBy y b) =<< go e2
                 Just g -> lose (consumedBy y b) =<< typedChildren go (LetGlob x g [] (persist y e2))
                 Nothing -> typedChildren go e
             _ -> do let vals = getConst (descendE (const (Const [])) (Inspect (:[])) (\_ _ -> Const []) e)
                         ps = concatMap (placeholdersIn ops) vals
                         lost = [v | p <- ps, Just (_,v) <- [M.lookup p ops]]
                     ys <- mapM (const (state (freshPathFrom "cg"))) ps
                     let ren = M.fromList (zip (map root ps) ys)
                         e' = runIdentity (descendE pure (renameV ren) (\_ e1 -> Identity e1) e)
                         reads = [(y,fst (ops M.! p)) | (y,p) <- zip ys ps]
                     lose lost =<< typedChildren go (foldr (\(y,g) -> LetGlob (scanBind y) g []) e' reads)
    -- the values that a closed let consumes: a constant-evaluated call's arguments at owned parameters and
    -- the variables it drops after the call
    consumedBy x b = case b of
                       GValue v -> [v]
                       GCall g _ vs -> [v | (m,v) <- zip (paramModes env g (length vs)) vs, owning m]
                                       ++ [VVal (SVar y) RUnit | y <- M.findWithDefault [] x dropped]
                       GGlob{} -> []
    -- drop the kept lets that the removed values consumed, except the extracted ones, which
    -- are persistent
    lose :: [VVal] -> VExpr -> R VExpr
    lose vals e = foldM dropLet e [z | z <- concatMap consumed vals, S.member z kept, M.notMember z letNames]
    -- Drop a let through a fresh variable, as a let can lose several consumptions in one scope.
    dropLet e z
      = do ty <- liftE (sortedTy t)
           if trivialTy env ty then return e
           else do (_,g) <- ask
                   y <- fresh
                   Let (bindAt t y) t (Ret (VVal (SVar z) RUnit)) <$> dropValue (trivialTy env) fresh (scopeOf (M.keys g)) y ty e
      where t = fst3 (gs M.! z)
    fresh = state (freshPathFrom "cd")
