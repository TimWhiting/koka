-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Lidar.Types( Sub, Types(..), inst, allTVars, mapReuseContents, traverseReuseContents, collapse
                          , isPtr, forallA, scanPart, rawPart, mapScan, traverseScan, prodV, prodFields, pairType
                          , Sort(..), sortOf, partType, partFields
                          , checkDupType, isShape, containsLinear, wellNull, eraseEv, castEvTypes, nullable, orNull, unNull, underNull
                          , withToken, unToken, isToken, holdsToken, tokenParam
                          , applyA, atAny, vtInt, vtString, vtChar, vtFloat
                          , rawV, pairV, rawOnly, viewScan, viewRaw, viewProd, viewSum, sortedProd, sortedSum
                          , existsV, viewOrNull, viewExists, prodLabels, varType, tagCon, posField
                          , intRange, rawName, allRaws, widthBits
                          , allPasses, passesOf, fipAlloc, isFipTop, fipSubsumes, fipOf
                          ) where

import Data.Functor.Identity( Identity(..) )
import qualified Data.Map as M
import Lidar.Name( Name, newName )
import Lidar.Syntax

type Sub = M.Map TVar AType

-- substitution, free variables and alpha-equivalence
class Types t where
  subst   :: Sub -> t -> t
  ftv     :: t -> [TVar]
  alphaEq :: t -> t -> Bool

instance Types VType where
  subst     = substV
  ftv       = ftvV
  alphaEq   = eqV

instance Types SType where
  subst   = substS
  ftv     = tvarsS withoutBound
  alphaEq = eqS

instance Types AType where
  subst     = substA
  ftv       = ftvA
  alphaEq   = eqA

instance Types Ty where
  subst sub (A a) = A (substA sub a)
  subst sub (S t) = S (substS sub t)
  subst _ (R r) = R r
  ftv (A a) = ftvA a
  ftv (S t) = ftvV (VType t (RProd []))
  ftv (R _) = []
  alphaEq (A a) (A b) = eqA a b
  alphaEq (S a) (S b) = eqS a b
  alphaEq (R a) (R b) = eqR a b
  alphaEq _ _ = False

-- instantiate type variables
inst :: Types t => [TVar] -> [AType] -> t -> t
inst tvs tys = subst (M.fromList (zip tvs tys))

-- Transform descriptions without changing the runtime type of a credit.
mapReuseContents :: (Maybe Contents -> Maybe Contents) -> VType -> VType
mapReuseContents f = runIdentity . traverseReuseContents (Identity . f)

traverseReuseContents :: Applicative f => (Maybe Contents -> f (Maybe Contents)) -> VType -> f VType
traverseReuseContents f = traverseScan goS
  where
    goS t = case t of
      SPtr a -> SPtr <$> goA a
      SSum ts -> SSum <$> traverse (traverse goS) ts
      SProd fs -> SProd <$> traverse (traverse goS) fs
      SExists vs b -> SExists vs <$> goS b
      SReuse fl n p -> SReuse fl n <$> f p
      SContext fl a b -> SContext fl <$> goA a <*> goA b
      SCell n a -> SCell n <$> goA a
      SOrNull b -> SOrNull <$> goS b
      SWorld -> pure t
    goV = traverseScan goS
    goA a = case a of
      ABox t -> ABox <$> goV t
      AScalar _ -> pure a
      ASum ts -> ASum <$> traverse (\(i,t) -> (,) i <$> goA t) ts
      AFun ps r -> AFun <$> traverse (\(m,t) -> (,) m <$> goV t) ps <*> goV r
      AForall vs b -> AForall vs <$> goA b
      AApp v ts -> AApp v <$> traverse goA ts
      ACon n ts -> ACon n <$> traverse goA ts
      ALam vs b -> ALam vs <$> goA b
      ALazy l b -> ALazy <$> goA l <*> goA b
      AUnit -> pure a
      AAny -> pure a
      APrim _ -> pure a
      AVar _ -> pure a

forallA :: [TVar] -> AType -> AType
forallA [] a  = a
forallA tvs a = AForall tvs a

-- the scan part S of ⟨S | R⟩
scanPart :: VType -> SType
scanPart (VType s _) = s

-- the raw part R of ⟨S | R⟩
rawPart :: VType -> RType
rawPart (VType _ r) = r

-- a function applied to the scan part of a type
mapScan :: (SType -> SType) -> VType -> VType
mapScan f = runIdentity . traverseScan (Identity . f)

traverseScan :: Applicative f => (SType -> f SType) -> VType -> f VType
traverseScan f t@(VType s r)
  | rawOnly t = pure t
  | otherwise = (`pairV` r) <$> f s

-- the product of fields named by their position (`prodFields`)
prodV :: [VType] -> VType
prodV = prodFields . zip (map posField [0..])

-- The product of fields; one field is not wrapped. Fields of different sorts make a pair of the
-- product of the scan parts and that of the raw parts, in source order (`partFields`).
prodFields :: [(Field,VType)] -> VType
prodFields []      = VType (SProd []) (RProd [])
prodFields [(_,t)] = t
prodFields fs
  | Just t <- sortedProd fs = t
  | otherwise = pairV (one SProd [(f,scanPart t) | (f,t) <- partFields Scan fs])
                      (one RProd [(f,rawPart t) | (f,t) <- partFields Raw fs])
  where
    one _ [(_,x)] = x
    one prod xs   = prod xs

-- [pair]. A missing part adds neither a field nor a projection.
pairType :: VType -> VType -> Either String VType
pairType s r
  | Just a <- viewScan s, Just b <- viewRaw r = Right (pairV a b)
  | otherwise = Left "expected a scan part followed by a raw part"

-- The scan part and the raw part of a type, as types. A tree of units goes to the side `units`.
partType :: Sort -> VType -> (VType,VType)
partType units t
  = case sortOf t of
      Unit | units == Raw -> (VType (SProd []) (RProd []),t)
      Raw -> (VType (SProd []) (RProd []),t)
      _ -> (VType (scanPart t) (RProd []),rawV (rawPart t))

-- Fields of one part of a mixed product, in source order. Keep units on the scan side.
partFields :: Sort -> [(a,VType)] -> [(a,VType)]
partFields side = filter (belongs . sortOf . snd)
  where
    belongs Mixed = True
    belongs Unit  = side == Scan
    belongs s     = s == side

-- the top type `any` of `[up]`, which also instantiates unconstrained type variables
atAny :: AType
atAny = AAny

vtInt, vtString, vtChar, vtFloat :: VType
vtInt    = VType (SPtr (APrim PInt)) (RProd [])
vtString = VType (SPtr (APrim PString)) (RProd [])
vtChar   = rawV (RRaw RChar)
vtFloat  = rawV (RRaw RFloat64)

substV :: Sub -> VType -> VType
substV sub = mapScan (substS sub)

substA :: Sub -> AType -> AType
substA sub a
  = case a of
      AVar v        -> M.findWithDefault a v sub
      AApp v ts     -> applyA (M.findWithDefault (AVar v) v sub) (map (substA sub) ts)
      ACon n ts     -> ACon n (map (substA sub) ts)
      AAny          -> a
      APrim _       -> a
      ABox t        -> ABox (substV sub t)
      AScalar _     -> a
      ASum ts       -> ASum [(i,substA sub t) | (i,t) <- ts]
      AFun ps r     -> AFun [(m,substV sub p) | (m,p) <- ps] (substV sub r)
      AForall tvs b -> let (tvs',sub') = underBinders sub tvs (ftvA b) (tvarsA (++) b) in AForall tvs' (substA sub' b)
      ALam tvs b    -> let (tvs',sub') = underBinders sub tvs (ftvA b) (tvarsA (++) b) in ALam tvs' (substA sub' b)
      ALazy l b     -> ALazy (substA sub l) (substA sub b)
      AUnit         -> AUnit

-- The binders `tvs` of a body with the free variables `free` and all variables `used`, and the
-- substitution under them. A binder that a substituted type mentions would capture it: it is
-- renamed to a variable that occurs neither in the body nor in the substitution.
underBinders :: Sub -> [TVar] -> [TVar] -> [TVar] -> ([TVar],Sub)
underBinders sub tvs free used
  | M.null renaming = (tvs, inner)
  | otherwise       = (map rename tvs, M.union (M.map AVar renaming) inner)
  where
    inner    = foldr M.delete sub tvs
    range    = concat [ftvA t | (v,t) <- M.toList inner, v `elem` free]
    clash    = filter (`elem` range) tvs
    taken    = tvs ++ range ++ used ++ M.keys inner
    renaming = M.fromList (zip clash (filter (`notElem` taken) [0..]))
    rename v = M.findWithDefault v v renaming

-- type application, with β-reduction of type lambdas
applyA :: AType -> [AType] -> AType
applyA f []  = f
applyA f ts
  = case f of
      AVar v    -> AApp v ts
      AApp v ss -> AApp v (ss ++ ts)
      ACon n ss -> ACon n (ss ++ ts)
      -- A mutual tail-call wrapper uses any for the other alternatives'
      -- type parameters, including higher-kinded ones.
      AAny      -> AAny
      ALam vs b | length vs == length ts -> inst vs ts b
                | length vs > length ts  -> ALam (drop (length ts) vs) (inst (take (length ts) vs) ts b)
      _         -> AApp (-1) ts

ftvV :: VType -> [TVar]
ftvV = tvarsV withoutBound

ftvA :: AType -> [TVar]
ftvA = tvarsA withoutBound

withoutBound :: [TVar] -> [TVar] -> [TVar]
withoutBound vs = filter (`notElem` vs)

-- All IDs in a type, including nested binders that could capture a substitution.
allTVars :: VType -> [TVar]
allTVars = tvarsV (++)

-- the variables of a type; raw types have none
tvarsV :: ([TVar] -> [TVar] -> [TVar]) -> VType -> [TVar]
tvarsV bind = tvarsS bind . scanPart

tvarsA :: ([TVar] -> [TVar] -> [TVar]) -> AType -> [TVar]
tvarsA bind a
  = case a of
      AVar v        -> [v]
      AApp v ts     -> v : concatMap varsA ts
      ACon _ ts     -> concatMap varsA ts
      AAny          -> []
      APrim _       -> []
      ABox t        -> varsV t
      AScalar _     -> []
      ASum ts       -> concatMap (varsA . snd) ts
      AFun ps r     -> concatMap (varsV . snd) ps ++ varsV r
      AForall vs b  -> bind vs (varsA b)
      ALam vs b     -> bind vs (varsA b)
      ALazy l b     -> varsA l ++ varsA b
      AUnit         -> []
  where
    varsV = tvarsV bind
    varsA = tvarsA bind

isPtr :: VType -> Bool
isPtr t
  = case t of
      VType (SPtr _) (RProd []) -> True
      _ -> False

-- The sort of a value: scanned (pointers and linear resources, which Perceus and CheckLinear
-- track), raw (raw values and enumerations, copied freely), unit (neither), or mixed (both).
data Sort = Unit | Scan | Raw | Mixed
          deriving (Eq,Show)

-- A sum takes the sort of its alternatives, and keeps a boxed tag if it is a scan sum. A sum of
-- units is an enumeration, so it is raw. A tree of units has the sort `Unit`.
sortOf :: VType -> Sort
sortOf t@(VType s r)
  | RProd [] <- r = if units s then Unit else Scan
  | rawOnly t = Raw
  | otherwise = Mixed
  where
    units s = case s of
      SProd fs -> all (units . snd) fs
      SExists _ b -> units b
      SOrNull b -> units b
      _ -> False

eqV :: VType -> VType -> Bool
eqV (VType a b) (VType c d) = eqS a c && eqR b d

-- Contents are descriptions, so only their structural forms need type substitution.
substContents :: Sub -> Contents -> Contents
substContents sub (Contents k p t) = Contents k (fmap go p) (substV sub t)
  where
    go (VVal s r) = VVal (goS s) r
    goS v = case v of
      SInj i s x -> SInj i (substS sub s) (goS x)
      STuple xs -> STuple (map goS xs)
      Pack s ts x -> Pack (substS sub s) (map (substA sub) ts) (goS x)
      TyApp x ts -> TyApp (goS x) (map (substA sub) ts)
      Up x -> Up (goS x)
      _ -> v

tvarsContents :: ([TVar] -> [TVar] -> [TVar]) -> Contents -> [TVar]
tvarsContents bind (Contents _ p t) = foldMap go p ++ varsV t
  where
    varsV = tvarsV bind
    varsA = tvarsA bind
    go (VVal s _) = goS s
    goS v = case v of
      SInj _ s x -> tvarsS bind s ++ goS x
      STuple xs -> concatMap goS xs
      Pack s ts x -> tvarsS bind s ++ concatMap varsA ts ++ goS x
      TyApp x ts -> goS x ++ concatMap varsA ts
      Up x -> goS x
      _ -> []

eqContentsMaybe :: Maybe Contents -> Maybe Contents -> Bool
eqContentsMaybe Nothing Nothing = True
eqContentsMaybe (Just (Contents k p s)) (Just (Contents l q t))
  = k == l && eqV s t && maybe (null q) (\p' -> maybe False (eqContents p') q) p
eqContentsMaybe _ _ = False

-- descriptions are equal up to their normal form (`collapse`)
eqContents :: VVal -> VVal -> Bool
eqContents p0 q0 = go (collapse p0) (collapse q0)
  where
    go (VVal s r) (VVal t u) = goS s t && goR r u
    goS p q = case (p,q) of
      (SInj i t x, SInj j u y) -> i == j && eqS t u && goS x y
      (STuple as, STuple bs) -> eqList goS as bs
      (Pack t ts x, Pack u us y) -> eqS t u && eqAs ts us && goS x y
      (TyApp x ts, TyApp y us) -> goS x y && eqAs ts us
      (Up x, Up y) -> goS x y
      _ -> p == q
    goR p q = case (p,q) of
      (RInj i t x, RInj j u y) -> i == j && eqR t u && goR x y
      (RTuple as, RTuple bs) -> eqList goR as bs
      _ -> p == q

-- The normal form of a description: a value built from the children of a variable is that
-- variable, as in `(z.f₀, ..., z.fₙ₋₁) = z` and `injᵢ z.injᵢ = z`.
collapse :: VVal -> VVal
collapse (VVal s r) = VVal (goS s) (goR r)
  where
    goS v = case v of
      STuple ws -> tuple SVar STuple scanPath (map goS ws)
      SInj i t w -> let w' = goS w in maybe (SInj i t w') SVar (parentAt (SInjV i (tagCon i)) (scanPath w'))
      Pack t ts w -> let w' = goS w in maybe (Pack t ts w') SVar (parentAt SPack (scanPath w'))
      TyApp w ts -> TyApp (goS w) ts
      Up w -> Up (goS w)
      _ -> v
    goR v = case v of
      RTuple ws -> tuple RVar RTuple rawPath (map goR ws)
      RInj i t w -> let w' = goR w in maybe (RInj i t w') RVar (parentAt (SInjV i (tagCon i)) (rawPath w'))
      _ -> v
    tuple var build path ws
      = case sequence [parentAt (SField i (posField i)) (path w) | (i,w) <- zip [0..] ws] of
          Just (x:xs) | all (== x) xs -> var x
          _ -> build ws
    scanPath (SVar x) = Just x
    scanPath _ = Nothing
    rawPath (RVar x) = Just x
    rawPath _ = Nothing
    parentAt step (Just (Path x ss@(_:_))) | last ss == step = Just (Path x (init ss))
    parentAt _ _ = Nothing

eqVs :: [VType] -> [VType] -> Bool
eqVs = eqList eqV

eqAs :: [AType] -> [AType] -> Bool
eqAs = eqList eqA

eqA :: AType -> AType -> Bool
eqA s t
  = case (s,t) of
      (ACon n ss, ACon m ts)  -> n == m && eqAs ss ts
      (AApp v ss, AApp w ts)  -> v == w && eqAs ss ts
      (ABox a, ABox b)        -> eqV a b
      (AScalar a, AScalar b)  -> a == b
      (ASum ss, ASum ts)      -> map fst ss == map fst ts && eqAs (map snd ss) (map snd ts)
      (AFun ps r, AFun qs s') -> eqVs (map snd ps) (map snd qs) && eqV r s'
      (AForall as a, AForall bs b) | length as == length bs
        -> eqA a (inst bs (map AVar as) b)
      (ALam as a, ALam bs b) | length as == length bs
        -> eqA a (inst bs (map AVar as) b)
      (ALazy l a, ALazy k b)  -> eqA l k && eqA a b
      _ -> s == t

-- The duplication rule: a variable of type `t` may be duplicated
checkDupType :: Ty -> Either String ()
checkDupType t
  = case t of
      S SReuse{} -> Left "dup of a reuse credit"
      S SCell{} -> Left "dup of a cell"
      S SWorld -> Left "dup of a token"
      _ -> Right ()

-- Boxed sum alternatives must have a tag determined by their construction: sums are flat and
-- their tags are increasing.
isShape :: AType -> Bool
isShape a = case a of
  ASum ts -> not (null ts) && all (\(i,t) -> i >= 0 && isAlt t) ts
             && and [i < j | ((i,_),(j,_)) <- zip ts (drop 1 ts)]
  _ -> isAlt a
  where
    isAlt t = case t of
                AUnit -> True
                ABox _ -> True
                _ -> False

-- Credits, cells and tokens have ownership but no reference count: duplication cannot create
-- another owner, so they are not stored in a heap block or captured by a closure.
containsLinear :: Ty -> Bool
containsLinear = goT
  where
    goT (S s) = goS s
    goT (R _) = False
    goT (A a) = goA a
    goS s = case s of
       SPtr a -> goA a
       SProd fs -> any (goS . snd) fs
       SSum ts -> any (goS . snd) ts
       SExists _ b -> goS b
       SReuse _ _ _ -> True
       SContext _ _ _ -> False
       SCell _ _ -> True
       SWorld -> True
       SOrNull b -> goS b
    goA a = case a of
       ABox v -> goS (scanPart v)
       AScalar _ -> False
       ASum ts -> any (goA . snd) ts
       AForall _ b -> goA b
       ALam _ b -> goA b
       ALazy l b -> goA l || goA b
       ACon _ ts -> any goA ts
       AApp _ ts -> any goA ts
       AVar _ -> False
       AFun _ _ -> False
       AUnit -> False
       AAny -> False
       APrim _ -> False

-- `V?` contains no credits or cells, and no heap block contains a `V?` (see "Nullable values"
-- in `Syntax`)
wellNull :: Ty -> Bool
wellNull ty
  = case ty of
      S t -> goS t
      R _ -> True
      A a -> goA a
  where
    goV t = goS (scanPart t)
    goS t = case t of
      SOrNull b -> not (containsLinear (S b)) && goS b
      SPtr a -> goA a
      SSum ts -> all (goS . snd) ts
      SProd fs -> all (goS . snd) fs
      SExists _ b -> goS b
      SReuse _ _ p -> maybe True (\(Contents _ _ s) -> goV s) p
      SContext _ a b -> goA a && goA b
      SCell _ a -> goA a
      SWorld -> True
    goA a = case a of
      ABox v -> noNullS (scanPart v) && goV v
      AFun ps r -> all (goV . snd) ps && goV r
      ASum ts -> all (goA . snd) ts
      AForall _ b -> goA b
      ALam _ b -> goA b
      ALazy l b -> goA l && goA b
      ACon _ ts -> all goA ts
      AApp _ ts -> all goA ts
      AScalar _ -> True
      AVar _ -> True
      AUnit -> True
      AAny -> True
      APrim _ -> True
    -- the unboxed parts of the contents of a block
    noNullS s = case s of
      SOrNull _ -> False
      SSum ts -> all (noNullS . snd) ts
      SProd fs -> all (noNullS . snd) fs
      SExists _ b -> noNullS b
      _ -> True

-- `V?` is the type V with `?` on the scan part, also when that part is 𝟙 (see "Nullable
-- values" in `Lidar.Syntax`)
nullable :: VType -> Maybe VType
nullable t
  = case t of
      VType (SOrNull s) r -> Just (pairV s r)
      _ -> Nothing

-- `V?`, where `V??` is `V?`
orNull :: VType -> VType
orNull t
  = case t of
      VType SOrNull{} _ -> t
      VType s r -> VType (SOrNull s) r

-- the type `V` of `V?`, or the type itself
unNull :: VType -> VType
unNull v | Just t <- nullable v = unNull t
unNull t = t

-- a function applied to `V` in `V?`, or to the type itself
underNull :: (VType -> VType) -> VType -> VType
underNull f v | Just t <- nullable v = orNull (f t)
underNull f t = f t

-- the types `A*?` and `A*` of a `[cast-ev]`, also as the results `A*? ⊗ World` and `A* ⊗ World`
-- of a token-threaded function
castEvTypes :: VType -> VType -> Bool
castEvTypes u t
  = case (u,t) of
      (VType (SOrNull p@(SPtr _)) (RProd []), VType (SPtr _) (RProd [])) -> alphaEq (VType p (RProd [])) t
      _ | Just u0 <- unToken u, Just t0 <- unToken t -> castEvTypes u0 t0
      _ -> False

-- `|V|`: the type without any `?` or token (a token is 𝟙, and a token field of a product
-- or a token parameter of a function is left out), also under boxes, type arguments and
-- function types
eraseEv :: VType -> VType
eraseEv t = pairV (eraseS (scanPart t)) (eraseR (rawPart t))
  where
    eraseS s = case s of
      SOrNull v -> eraseS v
      SWorld -> SProd []
      SPtr a -> SPtr (eraseA a)
      SSum ts -> SSum [(c,eraseS x) | (c,x) <- ts]
      SProd fs -> case [(f,eraseS x) | (f,x) <- fs, x /= SWorld] of
                    [(_,x)] -> x
                    gs -> SProd gs
      SExists vs b -> SExists vs (eraseS b)
      SReuse fl n p -> SReuse fl n (fmap (\(Contents k v x) -> Contents k v (eraseEv x)) p)
      SContext fl a b -> SContext fl (eraseA a) (eraseA b)
      SCell n a -> SCell n (eraseA a)
    eraseR r = case r of
      RSum ts -> RSum [(c,eraseR x) | (c,x) <- ts]
      RProd [(_,x)] -> eraseR x
      RProd fs -> RProd [(f,eraseR x) | (f,x) <- fs]
      RRaw _ -> r
    eraseA a = case a of
      ABox v -> ABox (eraseEv v)
      ASum ts -> ASum [(i,eraseA s) | (i,s) <- ts]
      AFun ps r -> AFun [(m,eraseEv p) | (m,p) <- ps, not (isToken p)] (eraseEv r)
      AForall vs b -> AForall vs (eraseA b)
      AApp v ts -> AApp v (map eraseA ts)
      ACon n ts -> ACon n (map eraseA ts)
      ALam vs b -> ALam vs (eraseA b)
      ALazy l b -> ALazy (eraseA l) (eraseA b)
      AScalar _ -> a
      AUnit -> a
      AVar _ -> a
      AAny -> a
      APrim _ -> a

-- the world token
isToken :: VType -> Bool
isToken t
  = case t of
      VType SWorld (RProd []) -> True
      _ -> False

-- whether a value of a type holds a token (not behind a pointer)
holdsToken :: VType -> Bool
holdsToken = go . scanPart
  where
    go s = case s of
      SWorld -> True
      SProd fs -> any (go . snd) fs
      SSum ts -> any (go . snd) ts
      SExists _ b -> go b
      _ -> False

-- the result `V` of a token-threaded function as `V ⊗ World`
withToken :: VType -> VType
withToken t@(VType s r)
  | rawOnly t = VType SWorld r
  | otherwise = pairV (SProd [(posField 0,s),(posField 1,SWorld)]) r

-- the result `V` of `V ⊗ World`, if it is one
unToken :: VType -> Maybe VType
unToken t
  = case t of
      VType SWorld r | r /= RProd [] -> Just (rawV r)
      VType (SProd [(_,s),(_,SWorld)]) r -> Just (pairV s r)
      _ -> Nothing

-- the parameters of a function without its token, and whether it has one
tokenParam :: [(a,VType)] -> ([(a,VType)],Bool)
tokenParam ps
  = case reverse ps of
      (_,t) : rest | isToken t -> (reverse rest,True)
      _ -> (ps,False)


substS :: Sub -> SType -> SType
substS sub t
  = case t of
      SPtr a    -> SPtr (substA sub a)
      SSum ts   -> SSum [(c,substS sub s) | (c,s) <- ts]
      SProd fs  -> SProd [(f,substS sub s) | (f,s) <- fs]
      SExists tvs b -> let (tvs',sub') = underBinders sub tvs (tvarsS withoutBound b) (tvarsS (++) b) in SExists tvs' (substS sub' b)
      SReuse f n p -> SReuse f n (fmap (substContents sub) p)
      SContext f a b -> SContext f (substA sub a) (substA sub b)
      SCell n a -> SCell n (substA sub a)
      SOrNull b -> SOrNull (substS sub b)
      SWorld    -> t

tvarsS :: ([TVar] -> [TVar] -> [TVar]) -> SType -> [TVar]
tvarsS bind t
  = case t of
      SPtr a        -> varsA a
      SSum ts       -> concatMap (varsS . snd) ts
      SProd fs      -> concatMap (varsS . snd) fs
      SExists vs b  -> bind vs (varsS b)
      SReuse _ _ p  -> maybe [] (tvarsContents bind) p
      SContext _ a b -> varsA a ++ varsA b
      SCell _ a     -> varsA a
      SOrNull b     -> varsS b
      SWorld        -> []
  where
    varsS = tvarsS bind
    varsA = tvarsA bind

-- Equality ignores the names of fields and constructors.
eqS :: SType -> SType -> Bool
eqS s t
  = case (s,t) of
      (SPtr a, SPtr b)       -> eqA a b
      (SSum ss, SSum ts)     -> eqList eqS (map snd ss) (map snd ts)
      (SProd fs, SProd gs)   -> eqList eqS (map snd fs) (map snd gs)
      (SExists as a, SExists bs b) | length as == length bs
        -> eqS a (substS (M.fromList (zip bs (map AVar as))) b)
      (SReuse f n p, SReuse g m q) -> f == g && n == m && eqContentsMaybe p q
      (SContext f a b, SContext g c d) -> f == g && eqA a c && eqA b d
      (SCell n a, SCell m b) -> n == m && eqA a b
      (SOrNull a, SOrNull b) -> eqS a b
      _                      -> s == t

eqR :: RType -> RType -> Bool
eqR s t
  = case (s,t) of
      (RSum ss, RSum ts)     -> eqList eqR (map snd ss) (map snd ts)
      (RProd fs, RProd gs)   -> eqList eqR (map snd fs) (map snd gs)
      _                      -> s == t

eqList :: (a -> a -> Bool) -> [a] -> [a] -> Bool
eqList eq xs ys = length xs == length ys && and (zipWith eq xs ys)

-- ⟨𝟙 | R⟩, spelled as a scan type if R is a tree of units
rawV :: RType -> VType
rawV r = maybe (VType (SProd []) r) (`VType` RProd []) (unitTree r)
  where
    unitTree (RProd fs) = SProd <$> traverse (traverse unitTree) fs
    unitTree _ = Nothing

-- ⟨S | R⟩, as `rawV R` if S is 𝟙
pairV :: SType -> RType -> VType
pairV (SProd []) r = rawV r
pairV s r = VType s r

-- whether a type is ⟨𝟙 | R⟩ with R not 𝟙, a type of the raw sort
rawOnly :: VType -> Bool
rawOnly (VType (SProd []) r) = r /= RProd []
rawOnly _ = False

-- the scan part of a type that has no raw part (also a tree of units)
viewScan :: VType -> Maybe SType
viewScan (VType s (RProd [])) = Just s
viewScan _ = Nothing

-- the raw part of a type that has no scan part (also a tree of units)
viewRaw :: VType -> Maybe RType
viewRaw (VType (SProd []) r) = Just r
viewRaw (VType s (RProd [])) = units s
  where
    units (SProd fs) = RProd <$> traverse (traverse units) fs
    units _ = Nothing
viewRaw _ = Nothing

-- The fields of a product of one sort, for `[proj]`.
viewProd :: VType -> Maybe [(Field,VType)]
viewProd (VType (SProd []) (RProd [])) = Nothing
viewProd (VType (SProd fs) (RProd [])) = Just (map (fmap (`VType` RProd [])) fs)
viewProd (VType (SProd []) (RProd fs)) = Just (map (fmap rawV) fs)
viewProd _ = Nothing

-- The alternatives of a sum, for `[inj]` and `[case-v]`.
viewSum :: VType -> Maybe [(Con,VType)]
viewSum (VType (SSum ts) (RProd [])) = Just (map (fmap (`VType` RProd [])) ts)
viewSum (VType (SProd []) (RSum ts)) = Just (map (fmap rawV) ts)
viewSum _ = Nothing

-- the product of fields of one sort (a tree of units is a scan product)
sortedProd :: [(Field,VType)] -> Maybe VType
sortedProd fs
  | Just ss <- traverse (traverse viewScan) fs = Just (VType (SProd ss) (RProd []))
  | Just rs <- traverse (traverse viewRaw) fs = Just (rawV (RProd rs))
  | otherwise = Nothing

-- the sum of alternatives of one sort (a sum of units is a raw enumeration)
sortedSum :: [(Con,VType)] -> Maybe VType
sortedSum ts
  | Just rs <- traverse (traverse viewRaw) ts = Just (rawV (RSum rs))
  | Just ss <- traverse (traverse viewScan) ts = Just (VType (SSum ss) (RProd []))
  | otherwise = Nothing

-- `∃ā. V`, which binds the variables in the scan part
existsV :: [TVar] -> VType -> VType
existsV [] t = t
existsV tvs t@(VType s r)
  | rawOnly t = t
  | otherwise = VType (SExists tvs s) r

-- the type S of `S?`, for `[is-null]` (a pair is tested by its scan part)
viewOrNull :: VType -> Maybe VType
viewOrNull (VType (SOrNull s) (RProd [])) = Just (VType s (RProd []))
viewOrNull _ = Nothing

-- the binders and body of `∃ā. S`, for `[unpack]`
viewExists :: VType -> Maybe ([TVar],VType)
viewExists (VType (SExists vs s) (RProd [])) = Just (vs,VType s (RProd []))
viewExists _ = Nothing

-- the labels of the fields of a product of one sort, also under an existential
prodLabels :: VType -> [Field]
prodLabels v
  | Just (_,b) <- viewExists v = prodLabels b
  | otherwise = maybe [] (map fst) (viewProd v)

-- the literals of a raw integer type (those of a width that depends on the platform fit in
-- 32 bits)
intRange :: IntType -> (Integer,Integer)
intRange (IntType sign w)
  = case sign of
      Signed   -> (-(2^(b-1)), 2^(b-1) - 1)
      Unsigned -> (0, 2^b - 1)
  where
    b :: Int
    b = case w of { W8 -> 8; W16 -> 16; W32 -> 32; W64 -> 64; WSize -> 32; WPtr -> 32 }

-- the name of a raw type in the IR (that of its C type, as in `int32_t`, without `_t`, except
-- for the types of a width that depends on the platform)
rawName :: Raw -> String
rawName r
  = case r of
      RChar    -> "char"
      RFloat64 -> "float64"
      RFloat32 -> "float32"
      RInt (IntType Signed WSize)   -> "ssize_t"
      RInt (IntType Unsigned WSize) -> "size_t"
      RInt (IntType Signed WPtr)    -> "intptr_t"
      RInt (IntType Unsigned WPtr)  -> "uintptr_t"
      RInt (IntType Signed w)       -> "int" ++ show (widthBits w)
      RInt (IntType Unsigned w)     -> "uint" ++ show (widthBits w)

-- the raw types
allRaws :: [Raw]
allRaws = [RChar, RFloat64, RFloat32]
          ++ [RInt (IntType s w) | s <- [Signed,Unsigned], w <- [W8, W16, W32, W64, WSize, WPtr]]

-- the bits of a width on a 64-bit platform
widthBits :: Width -> Int
widthBits w = case w of { W8 -> 8; W16 -> 16; W32 -> 32; W64 -> 64; WSize -> 64; WPtr -> 64 }

-- the type of a variable as a value (`[var]`): ⟨S | 𝟙⟩ or ⟨𝟙 | R⟩
varType :: Ty -> Maybe VType
varType t
  = case t of
      S s -> Just (VType s (RProd []))
      R r -> Just (rawV r)
      A _ -> Nothing

-- an alternative without a constructor of its own, named by its tag
tagCon :: Int -> Con
tagCon i = Con (newName ("inj" ++ show i))

-- a field without a name of its own, named by its position (the fields of a constructor are
-- named as in the source, `TypeInfo.conFieldNames`)
posField :: Int -> Field
posField i = Field (newName ("field" ++ show i))

allPasses :: DefPasses
allPasses = DefPasses True True

-- the optional passes that run on a definition: all of them on a value
passesOf :: Def -> DefPasses
passesOf def = case def of
                 DefFun{ defPasses = pa } -> pa
                 DefVal{} -> allPasses

fipAlloc :: Fip -> FipAlloc
fipAlloc fip
  = case fip of
      Fip n    -> n
      Fbip n _ -> n
      NoFip _  -> AllocUnlimited

-- no annotation
isFipTop :: Fip -> Bool
isFipTop (NoFip False) = True
isFipTop _             = False

-- `fipSubsumes f1 f2`: a function annotated with f2 may stand for one annotated with f1
-- (as `Common.Syntax.fipSubsumes`)
fipSubsumes :: Fip -> Fip -> Bool
fipSubsumes f1 f2
  = case (f1,f2) of
      (NoFip _, Fip _)         -> True
      (NoFip t1, _)            -> not t1 || fipTail f2
      (Fbip a1 t1, Fbip a2 t2) -> a1 >= a2 && (not t1 || t2)
      (Fbip a1 _, Fip a2)      -> a1 >= a2
      (Fip a1, Fip a2)         -> a1 >= a2
      _                        -> False

-- the annotation of the global `f` (none if it is no function)
fipOf :: Sigs -> Name -> Fip
fipOf sigs f
  = case M.lookup f sigs of
      Just (SigFun _ _ _ _ fip) -> fip
      _ -> NoFip False
