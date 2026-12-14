-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE PatternSynonyms, ViewPatterns #-}
module Lidar.Types( Sub, Types(..), inst, allTVars, mapReuseContents, traverseReuseContents, collapse
                          , isPtr, forallA, scanPart, rawPart, mapScan, traverseScan, prodV, prodFields, pairType
                          , Sort(..), sortOf, partType, partFields
                          , checkDupType, isShape, containsLinear, wellNull, yields, eraseEv, castEvTypes, pattern Nullable, orNull, unNull, underNull
                          , withToken, unToken, isToken, holdsToken, tokenParam
                          , applyA, atAny, vtInt, vtString, vtChar, vtFloat
                          ) where

import Data.Functor.Identity( Identity(..) )
import qualified Data.Map as M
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
  subst sub (V t) = V (substV sub t)
  ftv (A a) = ftvA a
  ftv (V t) = ftvV t
  alphaEq (A a) (A b) = eqA a b
  alphaEq (V a) (V b) = eqV a b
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
scanPart t
  = case t of
      VScan s -> s
      VPair s _ -> s
      VRaw _ -> unitS

-- the raw part R of ⟨S | R⟩
rawPart :: VType -> RType
rawPart t
  = case t of
      VRaw r -> r
      VPair _ r -> r
      VScan _ -> RProd []   -- a tree of units is in the scan part, so that `pairV (scanPart t) (rawPart t) == t`

-- a function applied to the scan part of a type
mapScan :: (SType -> SType) -> VType -> VType
mapScan f = runIdentity . traverseScan (Identity . f)

traverseScan :: Applicative f => (SType -> f SType) -> VType -> f VType
traverseScan f t
  = case t of
      VScan s -> VScan <$> f s
      VPair s r -> (`pairV` r) <$> f s
      VRaw _ -> pure t

-- the product of fields named by their position (`prodFields`)
prodV :: [VType] -> VType
prodV = prodFields . zip (map posField [0..])

-- The product of fields; one field is not wrapped. Fields of different sorts make a pair of the
-- product of the scan parts and that of the raw parts, in source order (`partFields`).
prodFields :: [(Field,VType)] -> VType
prodFields []      = unitV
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
      Unit | units == Raw -> (unitV,t)
      Raw -> (unitV,t)
      _ -> (VScan (scanPart t),rawV (rawPart t))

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
vtInt    = VScan (SPtr (APrim PInt))
vtString = VScan (SPtr (APrim PString))
vtChar   = VRaw (RRaw RChar)
vtFloat  = VRaw (RRaw RFloat64)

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
      VScan (SPtr _) -> True
      _ -> False

-- The sort of a value: scanned (pointers and linear resources, which Perceus and CheckLinear
-- track), raw (raw values and enumerations, copied freely), unit (neither), or mixed (both).
data Sort = Unit | Scan | Raw | Mixed
          deriving (Eq,Show)

-- A sum takes the sort of its alternatives, and keeps a boxed tag if it is a scan sum. A sum of
-- units is an enumeration, so it is raw. A tree of units has the sort `Unit`.
sortOf :: VType -> Sort
sortOf t
  = case t of
      VScan s | units s -> Unit
              | otherwise -> Scan
      VRaw _ -> Raw
      VPair _ _ -> Mixed
  where
    units s = case s of
      SProd fs -> all (units . snd) fs
      SExists _ b -> units b
      SOrNull b -> units b
      _ -> False

eqV :: VType -> VType -> Bool
eqV s t
  = case (s,t) of
      (VScan a, VScan b)     -> eqS a b
      (VRaw a, VRaw b)       -> eqR a b
      (VPair a b, VPair c d) -> eqS a c && eqR b d
      _                      -> False

-- Contents are descriptions, so only their structural forms need type substitution.
substContents :: Sub -> Contents -> Contents
substContents sub (Contents k p t) = Contents k (fmap go p) (substV sub t)
  where
    go v = case v of
      Inj i s x -> Inj i (substV sub s) (go x)
      Pair s r -> Pair (go s) (go r)
      Tuple xs -> Tuple (map go xs)
      Pack s ts x -> Pack (substV sub s) (map (substA sub) ts) (go x)
      TyApp x ts -> TyApp (go x) (map (substA sub) ts)
      Up x -> Up (go x)
      _ -> v

tvarsContents :: ([TVar] -> [TVar] -> [TVar]) -> Contents -> [TVar]
tvarsContents bind (Contents _ p t) = foldMap go p ++ varsV t
  where
    varsV = tvarsV bind
    varsA = tvarsA bind
    go v = case v of
      Inj _ s x -> varsV s ++ go x
      Pair s r -> go s ++ go r
      Tuple xs -> concatMap go xs
      Pack s ts x -> varsV s ++ concatMap varsA ts ++ go x
      TyApp x ts -> go x ++ concatMap varsA ts
      Up x -> go x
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
    go p q = case (p,q) of
      (Inj i t x, Inj j u y) -> i == j && eqV t u && go x y
      (Pair s r, Pair t u) -> go s t && go r u
      (Tuple as, Tuple bs) -> length as == length bs && and (zipWith go as bs)
      (Pack t ts x, Pack u us y) -> eqV t u && eqAs ts us && go x y
      (TyApp x ts, TyApp y us) -> go x y && eqAs ts us
      (Up x, Up y) -> go x y
      _ -> p == q

-- The normal form of a description: a value built from the children of a variable is that
-- variable, as in `(z.f₀, ..., z.fₙ₋₁) = z` and `injᵢ z.injᵢ = z`.
collapse :: VVal -> VVal
collapse v
  = case v of
      Pair s r -> case (collapse s,collapse r) of
                    (a,b) | Just x <- parentAt (SField 0 scanField) a
                          , Just y <- parentAt (SField 1 rawField) b, x == y -> Var x
                          | otherwise -> Pair a b
      Tuple ws -> let ws' = map collapse ws
                  in case sequence [parentAt (SField i (posField i)) w | (i,w) <- zip [0..] ws'] of
                       Just (x:xs) | all (== x) xs -> Var x
                       _ -> Tuple ws'
      Inj i t w -> let w' = collapse w in maybe (Inj i t w') Var (parentAt (SInjV i (tagCon i)) w')
      Pack t ts w -> let w' = collapse w in maybe (Pack t ts w') Var (parentAt SPack w')
      TyApp w ts -> TyApp (collapse w) ts
      Up w -> Up (collapse w)
      _ -> v
  where
    parentAt s (Var (Path x ss@(_:_))) | last ss == s = Just (Path x (init ss))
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
      V (VScan SReuse{}) -> Left "dup of a reuse credit"
      V (VScan SCell{}) -> Left "dup of a cell"
      V (VScan SWorld) -> Left "dup of a token"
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
    goT (V v) = goS (scanPart v)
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
       ABox v -> goT (V v)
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
      V t -> goV t
      A a -> goA a
  where
    goV t = goS (scanPart t)
    goS t = case t of
      SOrNull b -> not (containsLinear (V (VScan b))) && goS b
      SPtr a -> goA a
      SSum ts -> all (goS . snd) ts
      SProd fs -> all (goS . snd) fs
      SExists _ b -> goS b
      SReuse _ _ p -> maybe True (\(Contents _ _ s) -> goV s) p
      SContext _ a b -> goA a && goA b
      SCell _ a -> goA a
      SWorld -> True
    goA a = case a of
      ABox v -> noNullS (scanPart v) && noNullR (rawPart v) && goV v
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
    noNullR r = case r of
      ROrNull _ -> False
      RSum ts -> all (noNullR . snd) ts
      RProd fs -> all (noNullR . snd) fs
      RRaw _ -> True

-- `V?` is the type V with `?` on the scan part, or on the raw part of a raw type. Some and
-- Null introduce the whole value, and IsNull tests just the marked part.
pattern Nullable :: VType -> VType
pattern Nullable t <- (nullable -> Just t)

nullable :: VType -> Maybe VType
nullable t
  = case t of
      VScan (SOrNull s) -> Just (VScan s)
      VRaw (ROrNull r) -> Just (rawV r)
      VPair (SOrNull s) r -> Just (VPair s r)
      _ -> Nothing

-- `V?`, where `V??` is `V?`
orNull :: VType -> VType
orNull t
  = case t of
      Nullable _ -> t
      VScan s -> VScan (SOrNull s)
      VRaw r -> VRaw (ROrNull r)
      VPair s r -> VPair (SOrNull s) r

-- the type `V` of `V?`, or the type itself
unNull :: VType -> VType
unNull (Nullable t) = unNull t
unNull t = t

-- a function applied to `V` in `V?`, or to the type itself
underNull :: (VType -> VType) -> VType -> VType
underNull f (Nullable t) = orNull (f t)
underNull f t = f t

-- Whether a result may be the dummy of a yield: `V?`, or `V? ⊗ World` (see "Effect yields" in
-- `Syntax`).
yields :: VType -> Bool
yields t
  = case maybe t id (unToken t) of
      Nullable _ -> True
      _ -> False

-- the types `A*?` and `A*` of a `[cast-ev]`, also as the results `A*? ⊗ World` and `A* ⊗ World`
-- of a token-threaded function
castEvTypes :: VType -> VType -> Bool
castEvTypes u t
  = case (u,t) of
      (VScan (SOrNull p@(SPtr _)), VScan (SPtr _)) -> alphaEq (VScan p) t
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
      SWorld -> unitS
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
      ROrNull v -> eraseR v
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
      VScan SWorld -> True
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
withToken (VRaw r) = VPair SWorld r
withToken t = pairV (SProd [(posField 0,scanPart t),(posField 1,SWorld)]) (rawPart t)

-- the result `V` of `V ⊗ World`, if it is one
unToken :: VType -> Maybe VType
unToken t
  = case t of
      VPair SWorld r -> Just (rawV r)
      VPair (SProd [(_,s),(_,SWorld)]) r -> Just (pairV s r)
      VScan (SProd [(_,s),(_,SWorld)]) -> Just (VScan s)
      _ -> Nothing

-- the parameters of a function without its token, and whether it has one
tokenParam :: [(a,VType)] -> ([(a,VType)],Bool)
tokenParam ps
  = case reverse ps of
      (_,VScan SWorld) : rest -> (reverse rest,True)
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
      (ROrNull a, ROrNull b) -> eqR a b
      _                      -> s == t

eqList :: (a -> a -> Bool) -> [a] -> [a] -> Bool
eqList eq xs ys = length xs == length ys && and (zipWith eq xs ys)