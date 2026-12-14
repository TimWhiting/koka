-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Builders for typed IR expressions and values.
module Lidar.Build where

import Lidar.Syntax
import Lidar.Traversal( varPath, whole, child, bindAt )
import Lidar.Types( Sort(..), Types(alphaEq), partFields, rawPart, scanPart, sortOf, withToken, rawOnly, viewRaw
                  , sortedProd )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- Introduce and eliminate the result type Types.withToken. The token is
-- the last scan field, or the entire scan part for a raw-only result.
retToken :: VType -> VVal -> SVal -> VExpr
retToken t (VVal s r) k = Ret (VVal token r)
  where token | rawOnly t = k
              | otherwise = STuple [s,k]

-- Bind the result of `e : t ⊗ World` as y : t (`bindAt t y`) and k : World, with r for its
-- scan part where that is a product.
bindToken :: VType -> Path -> Path -> Path -> VExpr -> K
bindToken t r y k e
  | rawOnly t = Let (Bind k y) (withToken t) e
  | otherwise = let Bind ys yr = bindAt t y
                in Let (Bind r yr) (withToken t) e . Proj (SV (SVar r)) 0 ys . Proj (SV (SVar r)) 1 k

-- `some v : V?` for `v : V`: `[some]` of the scan part (see "Nullable values" in `Syntax`)
someValue :: VVal -> VVal
someValue (VVal s r) = VVal (Some s) r

nullValue :: VType -> VVal
nullValue (VType s r) = VVal (Null s) (rawDummy r)

-- a valid raw value, the raw part of a null: zero, or the first alternative of a sum
rawDummy :: RType -> RVal
rawDummy r
  = case r of
      RRaw (RInt t) -> RLit (LitInt t 0)
      RRaw RChar -> RLit (LitChar '\0')
      RRaw RFloat64 -> RLit (LitFloat 0)
      RRaw RFloat32 -> RLit (LitFloat32 0)
      RProd [] -> RUnit
      RProd fs -> RTuple (map (rawDummy . snd) fs)
      RSum ts@((_,x):_) -> RInj 0 (RSum ts) (rawDummy x)
      RSum [] -> RUnit

-- `v : U` at a type `W` that differs from U only in the types of pointers, which are cast by an
-- unchecked `[let-cast]`, and in `?`s that it adds (`[some]`) or keeps (`[is-null]`, which maps
-- the value), given to `k` (once in each branch of an `[is-null]`). Only the scan part can
-- differ, and products are cast field by field. `Nothing` if `W` removes a `?` or differs
-- otherwise, or if a part to cast is not a variable.
castTo :: VType -> VType -> VVal -> (VVal -> Maybe VExpr) -> Maybe VExpr
castTo u w v k
  | alphaEq u w = k v
  | alphaEq (R (rawPart u)) (R (rawPart w))
  = let VVal s r = v
    in castScan (scanPart u) (scanPart w) s (\s' -> k (VVal s' r))
  | otherwise = Nothing

castScan :: SType -> SType -> SVal -> (SVal -> Maybe VExpr) -> Maybe VExpr
castScan u w v k
  | alphaEq (S u) (S w) = k v
  | otherwise
  = case (u,w,v) of
      (SPtr _, SPtr b, SVar z) -> let zc = child z SCast in LetCast v b zc <$> k (SVar zc)
      (SOrNull s, SOrNull t, SVar z) -> let zs = child z SSome
                                       in IsNull v <$> k (Null t) <*> ((,) zs <$> castScan s t (SVar zs) (k . Some))
      (_, SOrNull t, _) | not (isNullable u) -> castScan u t v (k . Some)
      (SProd fs, SProd gs, SVar z) | length fs == length gs, not (null fs)
        -> let xs = [child z (SField i f) | (i,(f,_)) <- zip [0..] fs]
               go acc [] = k (STuple (reverse acc))
               go acc ((x,s,t):rest) = castScan s t (SVar x) (\y -> go (y:acc) rest)
           in compose [Proj (SV v) i x | (i,x) <- zip [0..] xs] <$> go [] (zip3 xs (map snd fs) (map snd gs))
      _ -> Nothing
  where
    isNullable t = case t of
                     SOrNull _ -> True
                     _ -> False

-- As in Types.prodV, a singleton product is its field.
prodScan :: [SVal] -> SVal
prodScan []  = SUnit
prodScan [s] = s
prodScan ss  = STuple ss

prodRaw :: [RVal] -> RVal
prodRaw []  = RUnit
prodRaw [r] = r
prodRaw rs  = RTuple rs

-- The sum `⊕ᵢ ⟨Sᵢ | Rᵢ⟩` of alternatives with a scan part Sᵢ and a raw part Rᵢ (`Types.sortOf`)
-- as the pair of a scan sum `⊕ᵢ Sᵢ` and a raw sum `⊕ᵢ Rᵢ` with the same constructors. Where
-- the parts of one sort are all units, it is only the sum of the other sort; a sum of units is
-- an enumeration, so a raw sum. `Representation.viewMixedSum` recognises it.
mixedSum :: [(Con,VType,VType)] -> VType
mixedSum alts = VType s r
  where
    s | scan = SSum [(c,scanPart x) | (c,x,_) <- alts]
      | otherwise = SProd []
    r | not scan || fields [y | (_,_,y) <- alts] = RSum [(c,raw y) | (c,_,y) <- alts]
      | otherwise = RProd []
    raw y = maybe (rawPart y) id (viewRaw y)
    fields = any ((/= Unit) . sortOf)
    scan = fields [x | (_,x,_) <- alts]

-- The tags of both sums agree. An enum has only the raw tag.
mixedInj :: [(Con,VType,VType)] -> Int -> VVal -> VVal
mixedInj alts i (VVal s r) = VVal scan raw
  where
    VType st rt = mixedSum alts
    scan = if st == SProd [] then SUnit else SInj i st s
    raw = if rt == RProd [] then RUnit else RInj i rt r

-- The product of fields in source order, split as in Types.prodFields.
packFields :: [(Field,VType)] -> [VVal] -> VVal
packFields _ [] = VVal SUnit RUnit
packFields _ [v] = v
packFields fs vs
  = case sortedProd fs of
      Just t | rawOnly t -> VVal SUnit (RTuple (map rawField fields))
      Just _ -> VVal (STuple [s | VVal s _ <- vs]) RUnit
      Nothing -> VVal (prodScan [s | (VVal s _,_) <- partFields Scan fields])
                      (prodRaw [r | (VVal _ r,_) <- partFields Raw fields])
  where
    fields = zip vs (map snd fs)
    -- A scan tree of units in a raw product needs the corresponding raw units.
    rawField (VVal _ r,t)
      | rawPart t == RProd [], Just u <- viewRaw t = rawDummy u
      | otherwise = r

-- Project the fields of a product that is not already a tuple.
projectFields :: Monad m => (String -> m Path) -> [Field] -> Val -> m (K,[Path])
projectFields fresh fs v
  = do let field (i,f) = case varPath (whole v) of
                           Just z -> return (child z (SField i f))
                           _ -> fresh "field"
       xs <- mapM field (zip [0..] fs)
       return (compose (zipWith (Proj v) [0..] xs), xs)

-- the values of the fields of a constructor `fields`, followed by those of its padding
padFields :: [VType] -> [VVal] -> [VVal]
padFields fields vs = vs ++ map zero (drop (length vs) fields)
  where
    zero (VType (SProd []) (RRaw RFloat64)) = VVal SUnit (RLit (LitFloat 0))
    zero _ = VVal SUnit (RLit (LitChar '\0'))

-- Integers that every runtime holds in an `int*` without an allocation (on 32-bit platforms
-- too).
isSmallInt :: Integer -> Bool
isSmallInt n = -(2^(29::Int)) <= n && n < 2^(29::Int)

-- an `int*` literal: an immediate if it is small, otherwise a constant
intLit :: Integer -> VVal
intLit n = if isSmallInt n then VVal (SLit (LitSmallInt n)) RUnit else constVal (ConstInt n)

-- a `string*` literal
stringLit :: String -> VVal
stringLit s = constVal (ConstString s)

-- a pointer to a constant
constVal :: Constant -> VVal
constVal c = VVal (Ptr (APrim (constPrim c)) (Constant c)) RUnit

constPrim :: Constant -> Prim
constPrim c
  = case c of
      ConstInt _ -> PInt
      ConstString _ -> PString

-- the integer of an integer literal value: an immediate, or a pointer to a constant
intValue :: VVal -> Maybe Integer
intValue val
  = case val of
      VVal (SLit (LitSmallInt n)) RUnit -> Just n
      VVal SUnit (RLit (LitInt _ n)) -> Just n
      VVal (Ptr _ (Constant (ConstInt n))) RUnit -> Just n
      _ -> Nothing
