-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Construction and rewriting helpers used only by typed IR passes.
module Lidar.Passes.Common where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Functor.Identity( Identity(..) )
import Data.List( sortOn )
import Data.Graph( flattenSCC, stronglyConnComp )
import Data.Maybe( listToMaybe, fromMaybe )
import Control.Monad( foldM, guard )
import Control.Monad.State( runState, state )
import Lidar.Syntax
import Lidar.Types( scanPart, Sub, Types(..), inst, allTVars, mapReuseContents, traverseReuseContents, withToken
                  , unToken, viewOrNull )
import Lidar.Traversal
import Lidar.Env( Env(..), M, dataBody, ask, local )
import Lidar.Query( Gamma, bindAll, bindParams, sortedTy, inferVar, inferV, globType, altTypes, lamGamma, tokenTy, uniqueGamma, destructGamma, copyCreditGamma, reuseBoxGamma, allocCreditGamma, lockGamma )
import Lidar.Pretty( ppr )
import Lidar.Name( Name, newHiddenName )

-- the recursive group of each definition: its strongly connected component in the graph of
-- the globals that the bodies of definitions refer to (`globalsE`, or fewer)
recGroups :: (VExpr -> S.Set Name) -> Program -> M.Map Name (S.Set Name)
recGroups globals prog
  = M.fromList [ (f,group) | scc <- stronglyConnComp [(d,defName d,S.toList (globals (defBody d))) | d <- progDefs prog]
                           , let group = S.fromList (map defName (flattenSCC scc)), f <- S.toList group ]

-- the borrowed parameters (their scan parts: a raw variable has no mode)
borrowedOf :: [(Bind,Mode,VType)] -> S.Set Path
borrowedOf ps = S.fromList [x | (Bind x _,Borrowed,_) <- ps]

-- the modes of the parameters of a call with n arguments
paramModes :: Env -> Name -> Int -> [Mode]
paramModes env f n
  = case M.lookup f (envSigs env) of
      Just (SigFun _ ps _ _ _) -> map fst ps ++ replicate (n - length ps) Owned
      _ -> replicate n Owned

-- the mode of the result of a call
resultMode :: Env -> Name -> Mode
resultMode env f
  = case M.lookup f (envSigs env) of
      Just (SigFun _ _ q _ _) -> q
      _ -> Owned

-- values of these types need no references, also through named types
-- whether a value of a type holds no references (its raw part never does)
trivialV :: Env -> VType -> Bool
trivialV env t = trivialTy env (S (scanPart t))

trivialTy :: Env -> Ty -> Bool
trivialTy env = isTrivialWith (either (const Nothing) Just . dataBody env)

-- A value of trivial type holds no references in any of its children. An unchecked
-- cast can hide this from the types of both the cast pointer and its descendants.
trivialVarIn :: Env -> Gamma -> Path -> Bool
trivialVarIn env g x
  = any (maybe False (trivialTy env) . (`M.lookup` g)) (x : prefixes x)

-- the steps that keep the pointer of a boxed value (the binder is an alias)
keepsPtr :: Step -> Bool
keepsPtr s
  = case s of
      SDeref -> True
      SCast -> True
      SFold -> True
      SInjA _ _ -> True
      SRest{} -> True
      SLo{} -> True
      SHi{} -> True
      SWhnf -> True
      SDelay -> True
      _ -> False

-- values of these types need no reference counting, where `unfold` gives the body of a
-- named type if it is known (a type with a single constructor without fields, for example)
isTrivialWith :: (AType -> Maybe AType) -> Ty -> Bool
isTrivialWith unfold t
  = case t of
      S s -> trivialS s
      R _ -> True
      A a -> trivialA a
  where
    trivialS s = case s of
                   SProd fs     -> all (trivialS . snd) fs
                   SSum ts      -> all (trivialS . snd) ts
                   SExists _ b  -> trivialS b
                   SPtr a       -> trivialA a
                   SReuse{}     -> False
                   SContext{}   -> False
                   SCell{}      -> False
                   SOrNull b    -> trivialS b
                   SWorld       -> False
    trivialA a = case a of
                   AUnit     -> True
                   ASum ts   -> all (trivialA . snd) ts
                   ACon _ _  -> maybe False trivialA (unfold a)
                   AAny      -> False
                   APrim _   -> False
                   ALazy l b -> trivialA l && trivialA b
                   ABox _    -> False
                   AScalar _ -> False
                   AFun _ _  -> False
                   AForall _ _ -> False
                   AVar _    -> False
                   AApp _ _  -> False
                   ALam _ _  -> False

-- Run a pass on each definition; a definition that fails is kept, with its error.
perDef :: (Def -> Either String Def) -> Program -> (Program,[String])
perDef f prog = (prog{ progDefs = map fst results },concatMap snd results)
  where
    results = [either (\err -> (d,[show (defName d) ++ ": " ++ err])) (\d' -> (d',[])) (f d) | d <- progDefs prog]

perBody :: (Def -> Either String VExpr) -> Program -> (Program,[String])
perBody f = perDef (\d -> (\e -> d{ defBody = e }) <$> f d)

-- A fresh-name supply belongs to one definition, shared by all of a pass's
-- nested scopes. Reserve description names too: they can outlive their binders.
data NameSupply = NameSupply Int (S.Set Name)

freshFor :: Def -> NameSupply
freshFor d = NameSupply 0 (S.fromList [n | Path n _ <- args ++ mentionedE body ++ types])
  where
    body = defBody d
    args = case d of DefFun{ defArgs = ps } -> paramPaths ps; DefVal{} -> []
    types = case d of
      DefFun{ defArgs = ps, defRes = r } -> concatMap (mentionedT . (\(_,_,t) -> t)) ps ++ mentionedT r
      DefVal{ defType = t } -> mentionedT t

freshNameFrom :: String -> NameSupply -> (Name,NameSupply)
freshNameFrom prefix (NameSupply i used)
  | S.member n used = freshNameFrom prefix (NameSupply (i+1) used)
  | otherwise = (n,NameSupply (i+1) (S.insert n used))
  where n = newHiddenName (prefix ++ show i)

freshPathFrom :: String -> NameSupply -> (Path,NameSupply)
freshPathFrom prefix supply = let (n,supply') = freshNameFrom prefix supply in (root n,supply')

mentionedT :: VType -> [Path]
mentionedT t = getConst (traverseReuseContents (\p -> Const (case p of Nothing -> []; Just (Contents _ v s) -> foldMap mentionedV v ++ mentionedT s)) t)

mentionedE :: VExpr -> [Path]
mentionedE e = annotations ++ getConst (descendE (Const . (:[])) (Inspect mentionedV) (\xs body -> Const (xs ++ mentionedE body)) e)
  where annotations = case e of
          Let _ t _ _ -> mentionedT t
          LetGlob _ _ ts _ -> concatMap (mentionedT . (`VType` RProd []) . SPtr) ts
          CastEv u t _ -> mentionedT u ++ mentionedT t
          Unreachable _ t -> mentionedT t
          Call _ ts _ -> concatMap (mentionedT . (`VType` RProd []) . SPtr) ts
          Jump _ ts _ -> concatMap (mentionedT . (`VType` RProd []) . SPtr) ts
          LetCast _ b _ _ -> mentionedT (VType (SPtr b) (RProd []))
          Join _ _ ps _ _ -> concatMap mentionedT [t | (_,_,t) <- ps]
          JoinRec t ds _ -> concatMap mentionedT (t : [t' | d <- ds, (_,_,t') <- joinParams d])
          Part _ _ _ s _ _ -> mentionedT (VType s (RProd []))
          _ -> []

mentionedV :: VVal -> [Path]
mentionedV (VVal s r) = scan s ++ rawVars r
  where
    scan v = annotations v ++ getConst (descendS (Const . mentionedA) (Visit (Const . scan) (Const . rawVars)) v)
    boxed a = mentionedT (VType (SPtr a) (RProd []))
    annotations v = case v of
      SVar x -> [x]
      SInj _ t _ -> mentionedT (VType t (RProd []))
      Ptr a _ -> boxed a
      Pack t ts _ -> mentionedT (VType t (RProd [])) ++ concatMap boxed ts
      TyApp _ ts -> concatMap boxed ts
      Context a _ -> boxed a
      Null t -> mentionedT (VType t (RProd []))
      NoReuse _ p -> maybe [] (\(Contents _ w t) -> foldMap mentionedV w ++ mentionedT t) p
      _ -> []

mentionedA :: AVal -> [Path]
mentionedA a = case a of
  Lam ps t e -> paramPaths ps ++ concatMap (mentionedT . (\(_,_,s) -> s)) ps ++ mentionedT t ++ mentionedE e
  _ -> annotations ++ getConst (descendA (Const . (:[])) (Const . mentionedA) (Inspect mentionedV) a)
  where annotations = case a of
          InjA _ t _ -> mentionedT (VType (SPtr t) (RProd []))
          Fold t _ -> mentionedT (VType (SPtr t) (RProd []))
          InjLazy _ t _ -> mentionedT (VType (SPtr t) (RProd []))
          OpenCon _ ts _ -> concatMap (mentionedT . (`VType` RProd []) . SPtr) ts
          _ -> []

-- Discard an owned value by destructuring it down to boxed operands and credits.
-- Children use their canonical paths, reusing those already in scope. Sequencing
-- a sum or existential drop needs a fresh root from the caller. Children of a trivial
-- type (`trivialTy`) are not discarded.
dropValue :: Monad m => (Ty -> Bool) -> m Path -> Scope -> Path -> Ty -> VExpr -> m VExpr
dropValue trivial _ _ _ t e
  | trivial t = return e
dropValue trivial fresh scope x t e
  = case t of
      A _ -> return (Drop x e)
      R _ -> return e
      S s -> case s of
        SPtr _ -> do let y = child x SDeref
                     return (reuseChildren scope (Deref (SVar x) y (Drop y e)))
        SProd (_:_)
          -> do let fields = [(y,i,s') | (y,i,VType s' (RProd [])) <- fieldsAt x (VType s (RProd [])), not (trivial (S s'))]
                    inner = bindScope [y | (y,_,_) <- fields] scope
                body <- foldM (\rest (y,_,s') -> dropValue trivial fresh inner y (S s') rest) e (reverse fields)
                return (projectAll scope x [(y,i,VType s' (RProd [])) | (y,i,s') <- fields] body)
        SSum ts
          -> do u <- fresh
                let dropAlt (i,(c,s')) = do let y = child x (SInjV i c)
                                            body <- dropValue trivial fresh (bindScope [y] scope) y (S s') (Ret (VVal SUnit RUnit))
                                            return (i,y,body)
                alts <- mapM dropAlt (zip [0..] ts)
                -- A continuation can bind roots. Keep it outside the case,
                -- rather than copying its binders into every alternative.
                return (Let (scanBind u) (VType (SProd []) (RProd [])) (reuseChildren scope (CaseV (SV (SVar x)) alts)) e)
        SExists tvs s'
          -> do let y = child x SPack
                u <- fresh
                -- Keep the continuation outside the existential's scope.
                -- Use printable IDs and avoid capture by binders in the payload.
                let used = S.fromList (tvs ++ allTVars (VType s' (RProd [])))
                    bs = take (length tvs) (filter (`S.notMember` used) [0..])
                    s'' = inst tvs (map AVar bs) s'
                body <- dropValue trivial fresh (bindPack y bs scope) y (S s'') (Ret (VVal SUnit RUnit))
                return (Let (scanBind u) (VType (SProd []) (RProd [])) (reuseChildren scope (Unpack (SVar x) bs y body)) e)
        -- the null is not dropped: it may have a garbage tag
        SOrNull s'
          -> do let y = child x SSome
                u <- fresh
                body <- dropValue trivial fresh (bindScope [y] scope) y (S s') (Ret (VVal SUnit RUnit))
                return (Let (scanBind u) (VType (SProd []) (RProd [])) (reuseChildren scope (IsNull (SVar x) (Ret (VVal SUnit RUnit)) (y,body))) e)
        SReuse _ _ _ -> return (Free x e)
        SContext _ _ _ -> return (Drop x e)
        -- a cell is linear and never dropped, which `Check` rejects
        SCell _ _ -> return (Drop x e)
        -- a token is left unused only on a path that diverges (`let x = unreachable in …`, after
        -- a test for null); it has no representation, and `CheckLinear` rejects it elsewhere
        SWorld -> return e
        -- units
        SProd [] -> return e

-- project fields of a product variable around an expression, reusing those in scope
projectAll :: Scope -> Path -> [(Path,Int,VType)] -> VExpr -> VExpr
projectAll scope x fields body = foldr (\(y,i,_) e -> reuseChildren scope (Proj (SV (SVar x)) i y e)) body fields

-- the bodies of the alternatives of a `CaseV`, by index
altBodies :: [(Int,Path,VExpr)] -> [VExpr]
altBodies alts = [e | (_,_,e) <- sortOn (\(i,_,_) -> i) alts]

-- A renamed path can cross a dereference and change sort. Only the occurrence
-- tells us which variable constructor to use for the resulting path.
data Replacement = Rename Path | Replace Val
type Subst = Path -> Maybe Replacement

tupleField :: Val -> Int -> Maybe Val
tupleField (SV (STuple ws)) i | i < length ws = Just (SV (ws !! i))
tupleField (RV (RTuple ws)) i | i < length ws = Just (RV (ws !! i))
tupleField _ _ = Nothing

project :: Val -> [Step] -> Maybe Replacement
project v ss | Just x <- varPath (whole v) = Just (Rename (foldl child x ss))
project v [] = Just (Replace v)
project v (s:ss)
  = case (v,s) of
      (_, SField i _) -> tupleField v i >>= (\w -> project w ss)
      (SV (SInj i _ w), SInjV j _) | i == j -> project (SV w) ss
      (RV (RInj i _ w), SInjV j _) | i == j -> project (RV w) ss
      (SV (Pack _ _ w), SPack) -> project (SV w) ss
      (SV (Some w), SSome) -> project (SV w) ss
      _ -> Nothing

-- the known value of a variable: the descendant of the known value of the longest prefix of its path
valueAt :: M.Map Path Val -> Subst
valueAt = lookupPrefix project

renaming :: M.Map Path Path -> Subst
renaming = lookupPrefix (\y ss -> Just (Rename (foldl child y ss)))

lookupPrefix :: (a -> [Step] -> Maybe b) -> M.Map Path a -> Path -> Maybe b
lookupPrefix descend vals (Path x ss)
  = listToMaybe [w | k <- [length ss, length ss - 1 .. 0],
                     Just v <- [M.lookup (Path x (take k ss)) vals],
                     Just w <- [descend v (drop k ss)]]

-- values that are not null

-- `let x : V? = e₁ in is-null x of { null -> e₃; x.some -> e₂ }`, where the results of e₁ are
-- all `some`, as `let x : V = e₁' in e₂[x.some := x]`, and likewise for `x : V? ⊗ World` and
-- the null test of its value field
nonNull :: VExpr -> VExpr
nonNull expr
  = case expr of
      Let x t e1 body
        | Just (t',body') <- withoutNull (bindScan x) t body
        , Just e1' <- unwrap someVal nonNullType e1
        -> Let x t' e1' body'
      _ -> expr

-- For a body that starts with the null test of the scan part `x` of a value of type `V?` (or of its value field, under the projections of
-- `x : V? ⊗ World`): the type of `x` without the `?`, and the body with the value branch in
-- place of the test, where `x` (or its value field) is the value. The value branch must not use the
-- tested variable other than through its binder.
withoutNull :: Path -> VType -> VExpr -> Maybe (VType,VExpr)
withoutNull x t body
  = do t' <- nonNullType t
       (fields,x0,(y,e)) <- case body of
                              IsNull (SVar x') _ alt | x' == x, Just _ <- viewOrNull t -> Just (id,x,alt)
                              Proj (SV (SVar x1)) i x0 (Proj (SV (SVar x2)) j k (IsNull (SVar x0') _ alt))
                                | x1 == x, x2 == x, x0' == x0, Just _ <- unToken t
                                -> Just (Proj (SV (SVar x)) i x0 . Proj (SV (SVar x)) j k, x0, alt)
                              _ -> Nothing
       if all (\z -> z `within` y || not (z `within` x0 || x0 `within` z)) (fvE e)
         then Just (t', fields (renamePath y x0 e))
         else Nothing

-- `V` for `V?`, and `V ⊗ World` for `V? ⊗ World`
nonNullType :: VType -> Maybe VType
nonNullType t
  = case t of
      _ | Just u <- viewOrNull t -> Just u
        | Just u <- unToken t >>= viewOrNull -> Just (withToken u)
      _ -> Nothing

-- `v` for `some v`, and `(v, k)` for `(some v, k)`, also as the scan part of a pair
someVal :: VVal -> Maybe VVal
someVal (VVal s r)
  = case s of
      Some w -> Just (VVal w r)
      STuple [Some SUnit,k] | r /= RUnit -> Just (VVal k r)
      STuple [Some w,k] -> Just (VVal (STuple [w,k]) r)
      _ -> Nothing

-- The results of an expression unwrapped by `val`, and the types of its `unreachable`s by `ty`.
-- Jumps go to join points within the expression (a bound expression has no joins in scope),
-- whose bodies are unwrapped as well.
unwrap :: (VVal -> Maybe VVal) -> (VType -> Maybe VType) -> VExpr -> Maybe VExpr
unwrap val ty expr
  = case expr of
      Ret v -> Ret <$> val v
      Unreachable msg t -> Unreachable msg <$> ty t
      Jump{} -> Just expr
      Let x t e1 e2 -> Let x t e1 <$> go e2
      LetGlob x g ts e -> LetGlob x g ts <$> go e
      Join j tvs ps e1 e2 -> Join j tvs ps <$> go e1 <*> go e2
      CaseLit v alts def -> CaseLit v <$> traverse (traverse go) alts <*> go def
      _ | Just ds <- destructAOf expr -> rebuild ds
        | Just result <- destructVWith rebuild rebuild expr -> result
        | otherwise -> Nothing
  where
    rebuild ds = dsBuild ds (dsScrut ds) <$> traverse (go . snd) (dsAlts ds)
    go = unwrap val ty

-- replace each jump to a join point
substJump :: Name -> ([AType] -> [VVal] -> VExpr) -> VExpr -> VExpr
substJump j f = runIdentity . substJumpM j (\ts vs -> Identity (f ts vs))

substJumpM :: Applicative m => Name -> ([AType] -> [VVal] -> m VExpr) -> VExpr -> m VExpr
substJumpM j f expr
  = case expr of
      Jump k ts vs | k == j -> f ts vs
      Join k tvs ps e1 e2 | k == j -> (\e1' -> Join k tvs ps e1' e2) <$> substJumpM j f e1
      JoinRec _ ds _ | j `elem` map joinName ds -> pure expr
      _ -> descendE pure keep (\_ e -> substJumpM j f e) expr

-- substitute types for type variables, which the expression does not bind again
substTypesE :: Sub -> VExpr -> VExpr
substTypesE sub expr
  = runIdentity (descendE Identity (substTypesParts sub) (\_ e -> Identity (substTypesE sub e)) annotated)
  where
    annotated = case expr of
      Let x t e1 e2         -> Let x (subst sub t) e1 e2
      LetGlob x g ts e      -> LetGlob x g (map (subst sub) ts) e
      CastEv u t e          -> CastEv (subst sub u) (subst sub t) e
      Unreachable msg t     -> Unreachable msg (subst sub t)
      Call f ts vs          -> Call f (map (subst sub) ts) vs
      Join j tvs ps e1 e2   -> Join j tvs [(x,m,subst sub t) | (x,m,t) <- ps] e1 e2
      JoinRec t ds e        -> JoinRec (subst sub t) [d{ joinParams = [(x,m,subst sub t') | (x,m,t') <- joinParams d] } | d <- ds] e
      Jump j ts vs          -> Jump j (map (subst sub) ts) vs
      LetCast v b x e       -> LetCast v (subst sub b) x e
      Part z b i s x e      -> Part z b i (subst sub s) x e
      _                     -> expr

substTypesV :: Sub -> VVal -> VVal
substTypesV = mapV . substTypesParts

substTypesParts :: Sub -> Visit Identity
substTypesParts sub = Visit go pure
  where
    go v = descendS (Identity . substTypesA sub) (substTypesParts sub) (annotate v)
    annotate = mapAnnotations (subst sub) (subst sub) contents
    contents (Contents k p t) = Contents k (substTypesV sub <$> p) (subst sub t)

substTypesA :: Sub -> AVal -> AVal
substTypesA sub val
  = case val of
      Lam ps r e      -> Lam [(x,m,subst sub t) | (x,m,t) <- ps] (subst sub r) (substTypesE sub e)
      InjA i a v      -> InjA i (subst sub a) (substTypesA sub v)
      Fold a v        -> Fold (subst sub a) (substTypesA sub v)
      InjLazy d a v   -> InjLazy d (subst sub a) (substTypesA sub v)
      OpenCon c ts vs -> OpenCon c (map (subst sub) ts) (map (substTypesV sub) vs)
      _               -> mapA id (substTypesA sub) (substTypesParts sub) val

-- Substituted values must be free of variables bound in the scope.
replaceE :: M.Map Path Val -> VExpr -> VExpr
replaceE vals | M.null vals = id
              | otherwise = substE (valueAt vals)

-- the substitution without the binders of a scope
hide :: [Path] -> Subst -> Subst
hide xs sub x = if any (x `within`) xs then Nothing else sub x

-- Substitution's expression callback allows a pass to fuse its own rewrites
-- with the traversal, rather than traversing a continuation again per alias.
type SubstExpr = Scope -> Subst -> VExpr -> VExpr

substA :: Subst -> AVal -> AVal
substA sub val = substAWith id substEIn (scopeFor sub (fvA val)) sub val

substAWith :: (Path -> Path) -> SubstExpr -> Scope -> Subst -> AVal -> AVal
substAWith renameRoot recur scope sub val
  = case val of
      Lam ps r e -> let xs = paramPaths ps
                        ys = map renameRoot xs
                        sub' = bindSub (zip xs ys) sub
                        -- only the captures are in scope in the body (`[lam]`)
                        captures = restrictScope (substFree sub' (fvE e)) scope
                    in Lam [(mapBind renameRoot x,m,substVType sub' t) | (x,m,t) <- ps]
                         (substVType sub' r) (recur (bindScope ys captures) sub' e)
      InjA i a v -> InjA i (substAType sub a) (goA v)
      Fold a v -> Fold (substAType sub a) (goA v)
      InjLazy d a v -> InjLazy d (substAType sub a) (goA v)
      OpenCon c ts vs -> OpenCon c (map (substAType sub) ts) (map (mapV goV) vs)
      _ -> mapA (substName sub) goA goV val
  where
    goA = substAWith renameRoot recur scope sub
    goV = substVWith renameRoot recur scope sub

substV :: Subst -> VVal -> VVal
substV sub val = mapV (substVWith id substEIn (scopeFor sub (fvV val)) sub) val

-- Paths carry no sort, so only at a variable occurrence can we check that
-- the pass supplied a replacement of the right sort.
substVars :: Subst -> Visit Identity -> Visit Identity
substVars sub rest = Visit goS goR
  where
    goS (SVar x) = pure $ case sub x of
      Nothing -> SVar x
      Just (Rename y) -> SVar y
      Just (Replace (SV s)) -> s
      Just (Replace (RV r)) -> fromMaybe (mismatch x "scan" (RV r)) (scanUnits r)
    goS v = visitS rest v
    goR (RVar x) = pure $ case sub x of
      Nothing -> RVar x
      Just (Rename y) -> RVar y
      Just (Replace (RV r)) -> r
      Just (Replace v) -> mismatch x "raw" v
    goR v = visitR rest v
    -- A raw field or payload made entirely of units has a scan binder (rawV).
    scanUnits RUnit = Just SUnit
    scanUnits (RTuple rs) = STuple <$> traverse scanUnits rs
    scanUnits _ = Nothing
    mismatch x sort v =
      error ("Lidar.Passes.Common.substVars: expected " ++ sort ++ " at " ++ show x ++ ", got " ++ show v)

substVWith :: (Path -> Path) -> SubstExpr -> Scope -> Subst -> Visit Identity
substVWith renameRoot recur scope sub = go
  where
    go = substVars sub (Visit goS (descendR go))
    goA = Identity . substAWith renameRoot recur scope sub
    ty = scanPart . substVType sub . (`VType` RProd [])
    goS v = descendS goA go (annotate v)
    annotate = mapAnnotations ty (substAType sub) (substContents sub)

-- Change only the annotations on this node. The traversal handles its children.
mapAnnotations :: (SType -> SType) -> (AType -> AType) -> (Contents -> Contents) -> SVal -> SVal
mapAnnotations ty boxed contents val = case val of
  SInj i t v  -> SInj i (ty t) v
  Ptr a v     -> Ptr (boxed a) v
  Pack t ts v -> Pack (ty t) (map boxed ts) v
  TyApp v ts  -> TyApp v (map boxed ts)
  Context b v -> Context (boxed b) v
  Null t      -> Null (ty t)
  NoReuse n p -> NoReuse n (fmap contents p)
  _           -> val

substVType :: Subst -> VType -> VType
substVType sub = mapReuseContents (fmap (substContents sub))

substContents :: Subst -> Contents -> Contents
substContents sub (Contents k p t) = Contents k (substV sub <$> p) (substVType sub t)

substAType :: Subst -> AType -> AType
substAType sub a = case substVType sub (VType (SPtr a) (RProd [])) of
                     VType (SPtr b) (RProd []) -> b
                     _ -> a

substName :: Subst -> Path -> Path
substName sub x = case sub x of
  Nothing -> x
  Just (Rename y) -> y
  Just (Replace v) -> error ("Lidar.Passes.Common.substName: not a variable: " ++ show v)

-- The variables in scope, the witnesses of unpacked payloads and the raw parts of open fields.
-- A default path includes its excluded tags. A scope built from the variables of a context
-- (`scopeOf`) records only paths.
data Scope = Scope{ scopePaths :: S.Set Path, scopePacks :: M.Map Path [TVar]
                  , scopeRaws :: M.Map Path Path }

scopeOf :: [Path] -> Scope
scopeOf xs = Scope (S.fromList xs) M.empty M.empty

inScope :: Path -> Scope -> Bool
inScope x scope = S.member x (scopePaths scope)

-- only the given variables of a scope (the captures of a lambda)
restrictScope :: S.Set Path -> Scope -> Scope
restrictScope xs (Scope paths packs raws)
  = Scope (S.intersection paths xs) (M.restrictKeys packs xs)
          (M.filter (`S.member` xs) (M.restrictKeys raws xs))

defScope :: Def -> Scope
defScope d = case d of
  DefFun{ defArgs = ps } -> scopeOf (paramPaths ps)
  DefVal{} -> scopeOf []

bindScope :: [Path] -> Scope -> Scope
bindScope xs scope = scope{ scopePaths = S.union (S.fromList xs) (scopePaths scope) }

-- bind an unpacked payload with its witnesses
bindPack :: Path -> [TVar] -> Scope -> Scope
bindPack x tvs scope = (bindScope [x] scope){ scopePacks = M.insert x tvs (scopePacks scope) }

-- the scope of an alternative of a destructuring with the given binders
bindAlt :: VExpr -> [Path] -> Scope -> Scope
bindAlt expr xs scope = case (expr,xs) of
  (Unpack _ tvs _ _, [x]) -> bindPack x tvs scope
  (CaseOpen{},_) -> (bindScope xs scope){ scopeRaws = M.union (openRaws expr xs) (scopeRaws scope) }
  _ -> bindScope xs scope

-- Only open fields pair a scan path with a raw root (`openSteps`).
openRaws :: VExpr -> [Path] -> M.Map Path Path
openRaws CaseOpen{} xs = M.fromList [(x,y) | Bind x y <- toBinds xs]
openRaws _ _ = M.empty

-- Find the alternative already in scope and match its binders to the surviving names.
establishedAlt :: S.Set Path -> M.Map Path Path -> Path -> VExpr -> Maybe ([(Path,Path)],VExpr)
establishedAlt paths raws z expr
  = listToMaybe [(b,e) | (bs@(_:_),e) <- alts, Just b <- [boundAlt bs]]
  where
    alts = getConst (descendB (const (Const [])) keep (\bs e -> Const [(bs,e)]) expr)
    -- each binder of an alternative with the binder in scope that it names
    boundAlt bs = case bs of
      [] -> Just []
      (x,ss@(_:_)) : (y,[]) : rest -> do p <- boundPath (foldl child z ss)
                                         r <- M.lookup p raws
                                         ([(x,p),(y,r)] ++) <$> boundAlt rest
      (x,ss@(_:_)) : rest -> do p <- boundPath (foldl child z ss)
                                ((x,p) :) <$> boundAlt rest
      _ -> Nothing
    -- Steps compare by index or tag. Keep the labels of the surviving binders.
    boundPath x = do y <- S.lookupGE x paths
                     guard (x == y)
                     return y

-- Reuse an already established alternative. The type variables that an unpack binds are
-- replaced by the witnesses of the unpack in scope.
knownAlt :: Scope -> VExpr -> Maybe ([(Path,Path)],VExpr)
knownAlt scope expr = do
  z <- scrutVar expr
  (bs,e) <- establishedAlt (scopePaths scope) (scopeRaws scope) z expr
  return (bs,withWitnesses (witnesses (child z SPack)) e)
  where
    witnesses x = case (expr, M.lookup x (scopePacks scope)) of
      (Unpack _ tvs _ _, Just ws) -> M.fromList [(v,AVar w) | (v,w) <- zip tvs ws, v /= w]
      _ -> M.empty

-- the body of an alternative with the witnesses of `knownAlt`
withWitnesses :: Sub -> VExpr -> VExpr
withWitnesses tys e = if M.null tys then e else substTypesE tys e

-- Reuse children already in scope while constructing a destructuring form.
reuseChildren :: Scope -> VExpr -> VExpr
reuseChildren scope expr = case knownAlt scope expr of
  Just (bs,e) | all (uncurry (==)) bs -> e
              | otherwise -> substEIn scope (bindSub bs (const Nothing)) e
  Nothing -> expr

-- Retarget a newly constructed destructuring and its continuation. Existing root
-- binders (including those of non-variable scrutinees) keep their identity.
nameChildren :: VExpr -> VExpr
nameChildren expr = runIdentity (descendB Identity keep branch expr)
  where
    branch bs e = let xs = [fromMaybe x (pathOf (scrutVar expr) step) | (x,step) <- bs]
                      ren = M.fromList [(x,y) | ((x,_),y) <- zip bs xs, x /= y]
                  in Identity (xs,renameE ren e)

substE :: Subst -> VExpr -> VExpr
substE sub expr = substEIn (scopeFor sub (fvE expr)) sub expr

scopeFor :: Subst -> S.Set Path -> Scope
scopeFor sub xs = Scope (substFree sub xs) M.empty M.empty

-- the free variables after substitution, of an expression with the given ones
substFree :: Subst -> S.Set Path -> S.Set Path
substFree sub = S.unions . map (\x -> maybe (S.singleton x) replacementFree (sub x)) . S.toList

replacementFree :: Replacement -> S.Set Path
replacementFree (Rename y) = S.singleton y
replacementFree (Replace v) = fvV (whole v)

-- Substitution rebuilds destructuring binders along with their scrutinee. This
-- preserves path names while doing the substitution's existing traversal; it is
-- not a subsequent normalization pass. Descriptions use the same substitution.
substEIn :: Scope -> Subst -> VExpr -> VExpr
substEIn = substStep substEIn

-- One expression layer, including value annotations and the scopes of lambdas.
substStep :: SubstExpr -> SubstExpr
substStep = substStepWith id

-- A copy also gives each root binder a new name. Canonical children and all
-- description annotations follow the same substitution as ordinary operands.
substStepWith :: (Path -> Path) -> SubstExpr -> SubstExpr
substStepWith renameRoot recur scope sub expr
  = case knownAlt scope operands of
      Just (bs,e) -> recur scope (under bs) e
      Nothing -> runIdentity (descendB Identity keep branch operands)
  where
    annotated = case expr of
      Let x t e1 e2 -> Let x (substVType sub t) e1 e2
      LetGlob x g ts e -> LetGlob x g (map (substAType sub) ts) e
      CastEv u t e -> CastEv (substVType sub u) (substVType sub t) e
      Unreachable msg t -> Unreachable msg (substVType sub t)
      Call f ts vs -> Call f (map (substAType sub) ts) vs
      Jump j ts vs -> Jump j (map (substAType sub) ts) vs
      LetCast v b x e -> LetCast v (substAType sub b) x e
      Join j tvs ps e1 e2 -> Join j tvs (params ps) e1 e2
      JoinRec t ds e -> JoinRec (substVType sub t) [d{ joinParams = params (joinParams d) } | d <- ds] e
      Part z b i s x e -> Part z b i (scanPart (substVType sub (VType s (RProd [])))) x e
      _ -> expr
    params ps = let sub' = hide (paramPaths ps) sub in [(x,m,substVType sub' t) | (x,m,t) <- ps]
    operands = case substituted of
                 LetCast (SVar z) b x e -> LetCast (SVar (lastCast (scopePaths scope) z)) b x e
                 _ -> substituted
    substituted = runIdentity (descendB (Identity . substName sub) (substVWith renameRoot recur scope sub)
                             (\bs e -> Identity (map fst bs,e)) annotated)
    named bs = [(x,fromMaybe (renameRoot x) (pathOf (scrutVar operands) step)) | (x,step) <- bs]
    under bs = bindSub bs sub
    branch bs e =
      let pairs = named bs
          xs = map snd pairs
      in Identity (xs,recur (bindAlt operands xs scope) (under pairs) e)

-- Extend a substitution with the (possibly renamed) binders of a scope.
bindSub :: [(Path,Path)] -> Subst -> Subst
bindSub bs sub p = case [(x,y) | (x,y) <- bs, p `within` x] of
  ((x,y):_) -> Just (Rename (foldl child y (stepsFrom x p)))
  [] -> sub p

-- Copy an expression without duplicating its root binders. Free variables keep
-- their identities; descriptions of bound variables are renamed even out of scope.
cloneE :: Monad m => m Path -> VExpr -> m VExpr
cloneE fresh expr = do
  let xs = S.toList (S.fromList [x | x@(Path _ []) <- bindersE expr])
  ys <- mapM (const fresh) xs
  let ren = M.fromList (zip xs ys)
      renameRoot x = M.findWithDefault x x ren
      sub = renaming ren
      go = substStepWith renameRoot go
  return (if null xs then expr else go (scopeFor sub (fvE expr)) sub expr)

-- renaming includes boxed operands as well as unboxed variables
renameA :: M.Map Path Path -> AVal -> AVal
renameA = substA . renaming

renameV :: M.Map Path Path -> Visit Identity
renameV ren = Visit (\s -> visitS (go (VVal s RUnit)) s) (\r -> visitR (go (VVal SUnit r)) r)
  where
    sub = renaming ren
    go v = substVWith id substEIn (scopeFor sub (fvV v)) sub

renameE :: M.Map Path Path -> VExpr -> VExpr
renameE ren | M.null ren = id
            | otherwise = substE (renaming ren)

-- rename a variable and its descendants, also where they are bound
renamePath :: Path -> Path -> VExpr -> VExpr
renamePath x y = renameE (M.singleton x y)

mapLams :: ([(Bind,Mode,VType)] -> VType -> VExpr -> VExpr) -> Visit Identity
mapLams f = lamsV (\ps r e -> Identity (f ps r e))

mapAll :: ([Path] -> VExpr -> VExpr) -> VExpr -> VExpr
mapAll fe = runIdentity . descendAll (\xs -> Identity . fe xs)

-- replace the subexpressions of an expression, in the order of `descendE`
withSubexprs :: VExpr -> [VExpr] -> VExpr
withSubexprs expr es = fst (runState (descendE pure keep (\_ _ -> state next) expr) es)
  where
    next (e:rest) = (e,rest)
    next [] = error "Lidar.Passes.Common.withSubexprs: too few subexpressions"

-- The context of each subexpression of an expression (in the order of `descendE`), as in its
-- typing rule.
subGammas :: Env -> Gamma -> VExpr -> Either String [Gamma]
subGammas env g expr
  | Just ds <- destructAOf expr = inferVar g (dsScrut ds) >>= alts (dsAlts ds)
  | Just (v,bs) <- destructVOf expr = inferV env g v >>= sortedTy >>= alts bs
  | otherwise
  = case expr of
      Let x t _ _ -> return [g, bindAll (bindTys x t) g]
      LetGlob x y ts _ -> do t <- globType env y ts
                             return [bindAll (bindTys x t) g]
      Total k _ -> return [M.insert k (S SWorld) g]
      Gen _ _ -> return [M.filter (not . tokenTy) g]
      Join _ _ ps _ _ -> return [bindParams ps g, g]
      JoinRec _ ds _ -> return ([bindParams (joinParams d) g | d <- ds] ++ [g])
      Dup{} -> return [g]
      IfUnique x _ _ -> return [uniqueGamma g x, g]
      IfFull r _ _ -> do t <- inferV env g (VVal (SVar r) RUnit)
                         case t of
                           VType (SReuse _ n p) (RProd []) -> return [M.insert r (S (SReuse Full n p)) g, M.delete r g]
                           _ -> Left ("test of a non-credit: " ++ ppr t)
      Destruct z _ -> pure <$> destructGamma g z
      CopyCredit z r _ -> pure <$> copyCreditGamma g z r
      ReuseBox t r _ -> pure <$> reuseBoxGamma g t r
      AllocCredit z r _ -> pure <$> allocCreditGamma g z r
      Lock z _ -> pure <$> lockGamma g z
      _ -> return (map (const g) (subexprs expr))
  where
    alts as t = do tss <- altTypes env t expr
                   return [bindAll (zip xs ts) g | ((xs,_),ts) <- zip as tss]

-- The type of each subexpression of an expression of type `w` (in the order of `descendE`), as
-- in its typing rule.
subTypes :: VType -> VExpr -> [VType]
subTypes w expr
  = case expr of
      Let _ t _ _ -> [t, w]
      CastEv u _ _ -> [u]
      Total _ _ -> [withToken w]
      Gen tvs _ -> case w of
                     VType (SPtr (AForall tvs' a)) (RProd []) -> [VType (SPtr (inst tvs' (map AVar tvs) a)) (RProd [])]
                     _ -> error ("Lidar.Passes.Common.subTypes: a generalization of type " ++ ppr w)
      _ -> map (const w) (subexprs expr)

-- the result type of a definition
defResult :: Def -> VType
defResult d = case d of
  DefFun{ defRes = t } -> t
  DefVal{ defType = t } -> t

-- the context of the body of a definition
defGamma :: Def -> Gamma
defGamma d = case d of
  DefFun{ defArgs = ps } -> bindParams ps M.empty
  DefVal{} -> M.empty

-- One layer of a traversal that keeps the context: the operands, then each subexpression
-- under its context.
descendTyped :: MonadFail m => Env -> Gamma -> Visit m -> (Gamma -> VExpr -> m VExpr) -> VExpr -> m VExpr
descendTyped env g fv fe expr
  = do gs <- either fail return (subGammas env g expr)
       expr' <- descendE pure fv (\_ e -> pure e) expr
       withSubexprs expr' <$> sequence (zipWith fe gs (subexprs expr'))

-- the lambdas in a value, with their bodies under their contexts
lamsTyped :: Applicative m => Gamma -> (Gamma -> VExpr -> m VExpr) -> Visit m
lamsTyped g fe = lamsV (\ps _ e -> fe (lamGamma ps e g) e)

-- `descendTyped` for a pass that keeps the context in its environment, also into lambdas
typedChildren :: (VExpr -> M (Env,Gamma) s VExpr) -> VExpr -> M (Env,Gamma) s VExpr
typedChildren f expr
  = do (env,g) <- ask
       let under g' = local (const (env,g')) . f
       descendTyped env g (lamsTyped g under) under expr

-- the variables that the `[let-glob]`s of an expression bind, also in its lambdas
letGlobs :: VExpr -> S.Set Path
letGlobs expr = here <> getConst (descendAll (\_ e -> Const (letGlobs e)) expr)
  where
    here = case expr of
             LetGlob x _ _ _ -> S.fromList (bindPaths x)
             _ -> S.empty

-- whether a variable is one of a set or below one
belowAny :: S.Set Path -> Path -> Bool
belowAny xs y = any (`S.member` xs) (y : prefixes y)

-- the variables on the path to a variable, from its root
prefixes :: Path -> [Path]
prefixes (Path x ss) = [Path x (take k ss) | k <- [0 .. length ss - 1]]

-- the type variables that are not bound
outside :: S.Set TVar -> [TVar] -> [TVar]
outside bound = filter (`S.notMember` bound)

-- the type variables that the annotations mention and that are not bound, by the given ones or
-- inside (by `gen`, `unpack` and join points), with repetitions
tvarsE :: S.Set TVar -> VExpr -> [TVar]
tvarsE bound expr
  = case expr of
      Unpack v tvs _ e  -> tvarsV bound (VVal v RUnit) ++ tvarsE (with tvs) e
      Gen tvs e           -> tvarsE (with tvs) e
      Join _ tvs ps e1 e2 -> joinDef tvs ps e1 ++ tvarsE bound e2
      JoinRec t ds e -> outside bound (ftv t) ++ concat [joinDef tvs ps e1 | JoinDef _ tvs ps e1 <- ds] ++ tvarsE bound e
      _ -> outside bound annotations ++ getConst (descendE (const (Const [])) (Inspect (tvarsV bound)) (\_ e -> Const (tvarsE bound e)) expr)
  where
    with tvs = S.union bound (S.fromList tvs)
    joinDef tvs ps e1 = outside (with tvs) (concat [ftv t | (_,_,t) <- ps]) ++ tvarsE (with tvs) e1
    annotations = case expr of
      Let _ t _ _        -> ftv t
      LetGlob _ _ ts _   -> concatMap ftv ts
      CastEv u t _       -> ftv u ++ ftv t
      Unreachable _ t    -> ftv t
      Call _ ts _        -> concatMap ftv ts
      Jump _ ts _        -> concatMap ftv ts
      LetCast _ b _ _    -> ftv b
      Part _ _ _ s _ _   -> ftv s
      _                  -> []

tvarsV :: S.Set TVar -> VVal -> [TVar]
tvarsV bound (VVal s _) = scan s
  where
    -- Raw types contain no type variables.
    scan v = outside bound (annotations v) ++ getConst (descendS (Const . tvarsA bound) (Visit (Const . scan) (const (Const []))) v)
    annotations v = case v of
      SInj _ t _ -> ftv t
      Ptr a _ -> ftv a
      Pack t ts _ -> ftv t ++ concatMap ftv ts
      TyApp _ ts -> concatMap ftv ts
      Context b _ -> ftv b
      Null t -> ftv t
      NoReuse _ c -> maybe [] (\(Contents _ p t) -> foldMap (tvarsV bound) p ++ ftv t) c
      _ -> []

tvarsA :: S.Set TVar -> AVal -> [TVar]
tvarsA bound val
  = case val of
      Lam ps r e -> outside bound (concat [ftv t | (_,_,t) <- ps] ++ ftv r) ++ tvarsE bound e
      _ -> outside bound annotations ++ getConst (descendA (const (Const [])) (Const . tvarsA bound) (Inspect (tvarsV bound)) val)
  where
    annotations = case val of
      InjA _ a _      -> ftv a
      Fold a _        -> ftv a
      OpenCon _ ts _  -> concatMap ftv ts
      _               -> []

