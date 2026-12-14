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
import Lidar.Traversal( child )
import Lidar.Types( Sort(..), Types(alphaEq), partFields, rawPart, scanPart, sortOf, withToken )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- Introduce and eliminate the result type Types.withToken. The token is
-- the last scan field, or the entire scan part for a raw-only result.
retToken :: VType -> VVal -> VVal -> VExpr
retToken t (VVal s r) k = Ret (VVal token r)
  where token = case t of
                  VRaw _ -> scanValue k
                  _ -> STuple [s,scanValue k]

-- Bind the result of `e : t ⊗ World` as y : t (`bindAt t y`) and k : World, with r for its
-- scan part where that is a product.
bindToken :: VType -> Path -> Path -> Path -> VExpr -> K
bindToken t r y k e
  = case t of
      VRaw _ -> Let (Bind k y) (withToken t) e
      _ -> let Bind ys yr = bindAt t y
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

-- the product of values (`Types.prodV`)
prodVal :: [VVal] -> VVal
prodVal []  = UnitV
prodVal [v] = v
prodVal vs  = Tuple vs

-- The sum `⊕ᵢ ⟨Sᵢ | Rᵢ⟩` of alternatives with a scan part Sᵢ and a raw part Rᵢ (`Types.sortOf`)
-- as the pair of a scan sum `⊕ᵢ Sᵢ` and a raw sum `⊕ᵢ Rᵢ` with the same constructors. Where
-- the parts of one sort are all units, it is only the sum of the other sort; a sum of units is
-- an enumeration, so a raw sum. `Representation.viewMixedSum` recognises it.
mixedSum :: [(Con,VType,VType)] -> VType
mixedSum alts = VType s r
  where
    s | scan = SSum [(c,scanPart x) | (c,x,_) <- alts]
      | otherwise = unitS
    r | not scan || fields [y | (_,_,y) <- alts] = RSum [(c,raw y) | (c,_,y) <- alts]
      | otherwise = unitR
    raw y = maybe (rawPart y) id (viewRaw y)
    fields = any ((/= Unit) . sortOf)
    scan = fields [x | (_,x,_) <- alts]

-- The tags of both sums agree. An enum has only the raw tag.
mixedInj :: [(Con,VType,VType)] -> Int -> VVal -> VVal
mixedInj alts i (VVal s r) = VVal scan raw
  where
    VType st rt = mixedSum alts
    scan = if st == unitS then SUnit else SInj i st s
    raw = if rt == unitR then RUnit else RInj i rt r

-- The product of fields in source order, split as in Types.prodFields.
packFields :: [(Field,VType)] -> [VVal] -> VVal
packFields fs vs
  | length fs <= 1 = prodVal vs
  | otherwise
  = case sortedProd fs of
      Just (VRaw _) -> prodVal (zipWith rawUnits vs (map snd fs))
      Just _ -> prodVal vs
      Nothing -> VVal (productOf STuple [s | (VVal s _,_) <- partFields Scan fields])
                      (productOf RTuple [r | (VVal _ r,_) <- partFields Raw fields])
  where
    fields = zip vs (map snd fs)
    productOf _ [v] = v
    productOf tuple ws = tuple ws

-- A tree of units is a field of either sort (`viewRaw`); in a raw product, its value is raw.
rawUnits :: VVal -> VType -> VVal
rawUnits v t
  | VScan _ <- t, Just r <- viewRaw t = rawVal (units r)
  | otherwise = v
  where
    units (RProd []) = RUnit
    units (RProd gs) = RTuple (map (units . snd) gs)
    units _ = RUnit

-- Undo prodVal, projecting only when the product is not already a tuple.
fieldsOf :: Monad m => (String -> m Path) -> [Field] -> VVal -> m (K,[VVal])
fieldsOf _ [_] v = return (id,[v])
fieldsOf _ _ (Tuple vs) = return (id,vs)
fieldsOf fresh fs v
  = do let field (i,f) = case v of
                           Var z -> return (child z (SField i f))
                           _ -> fresh "field"
       xs <- mapM field (zip [0..] fs)
       return (compose (zipWith (Proj (singleVal v)) [0..] xs), map (if hasRaw v then rawVar else scanVar) xs)

-- the values of the fields of a constructor `fields`, followed by those of its padding
padFields :: [VType] -> [VVal] -> [VVal]
padFields fields vs = vs ++ map zero (drop (length vs) fields)
  where
    zero (VRaw (RRaw RFloat64)) = Lit (LitFloat 0)
    zero _ = Lit (LitChar '\0')
