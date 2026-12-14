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
import Lidar.Types( Sort(..), Types(alphaEq), partFields, prodFields, prodV, rawPart, scanPart, sortOf, withToken )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- Introduce and eliminate the result type Types.withToken. The token is
-- the last scan field, or the entire scan part for a raw-only result.
retToken :: VType -> VVal -> VVal -> VExpr
retToken t v k
  = let (s,r) = valParts t v
    in Ret (case t of
              VRaw _ -> Pair k r
              VPair{} -> Pair (Tuple [s,k]) r
              _ -> Tuple [s,k])

-- Bind the result of `e : t ⊗ World` as y : t (`bindAt t y`) and k : World, with r for its
-- scan part where that is a product.
bindToken :: VType -> Path -> Path -> Path -> VExpr -> K
bindToken t r y k e
  = case t of
      VRaw _ -> Let (Bind k y) (withToken t) e
      _ -> let Bind ys yr = bindAt t y
           in Let (Bind r yr) (withToken t) e . Proj (Var r) 0 ys . Proj (Var r) 1 k

-- `some v : V?` for `v : V`: `[some]` of the scan part (see "Nullable values" in `Syntax`)
someValue :: VType -> VVal -> VVal
someValue t v = let (s,r) = valParts t v in someParts t s r

-- the `some` of a value of type `t` with the parts `s` and `r`
someParts :: VType -> VVal -> VVal -> VVal
someParts t s r = case t of
                    VScan _ -> Some s
                    _ -> Pair (Some s) r

-- `null[V] : V?`: the null of the scan part, and the raw dummy as the raw part
nullValue :: VType -> VVal
nullValue t
  = case t of
      VScan _ -> Null t
      _ -> Pair (Null (VScan (scanPart t))) (rawDummy (rawPart t))

-- a valid raw value, the raw part of a null: zero, or the first alternative of a sum
rawDummy :: RType -> VVal
rawDummy r
  = case r of
      RRaw (RInt t) -> Lit (LitInt t 0)
      RRaw RChar -> Lit (LitChar '\0')
      RRaw RFloat64 -> Lit (LitFloat 0)
      RRaw RFloat32 -> Lit (LitFloat32 0)
      RProd fs -> prodVal (map (rawDummy . snd) fs)
      RSum ts@((_,x):_) -> Inj 0 (VRaw (RSum ts)) (rawDummy x)
      RSum [] -> UnitV

-- `v : U` at a type `W` that differs from U only in the types of pointers, which are cast by an
-- unchecked `[let-cast]`, and in `?`s that it adds (`[some]`) or keeps (`[is-null]`, which maps
-- the value), given to `k` (once in each branch of an `[is-null]`). Only the scan part can
-- differ, and products are cast field by field. `Nothing` if `W` removes a `?` or differs
-- otherwise, or if a part to cast is not a variable.
castTo :: VType -> VType -> VVal -> (VVal -> Maybe VExpr) -> Maybe VExpr
castTo u w v k
  | alphaEq u w = k v
  | alphaEq (R (rawPart u)) (R (rawPart w))
  = let (s,r) = valParts u v
    in castScan (scanPart u) (scanPart w) s (\s' -> k (pairVal w s' r))
  | otherwise = Nothing

castScan :: SType -> SType -> VVal -> (VVal -> Maybe VExpr) -> Maybe VExpr
castScan u w v k
  | alphaEq (S u) (S w) = k v
  | otherwise
  = case (u,w,v) of
      (SPtr _, SPtr b, Var z) -> let zc = child z SCast in LetCast v b zc <$> k (Var zc)
      (SOrNull s, SOrNull t, Var z) -> let zs = child z SSome
                                       in IsNull v <$> k (Null (VScan t)) <*> ((,) zs <$> castScan s t (Var zs) (k . Some))
      (_, SOrNull t, _) | not (isNullable u) -> castScan u t v (k . Some)
      (SProd fs, SProd gs, Var z) | length fs == length gs, not (null fs)
        -> let xs = [child z (SField i f) | (i,(f,_)) <- zip [0..] fs]
               go acc [] = k (Tuple (reverse acc))
               go acc ((x,s,t):rest) = castScan s t (Var x) (\y -> go (y:acc) rest)
           in compose [Proj v i x | (i,x) <- zip [0..] xs] <$> go [] (zip3 xs (map snd fs) (map snd gs))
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
mixedSum alts = prodV (map fst (sumParts alts UnitV UnitV))

-- the alternative i of a `mixedSum`, given its scan part and its raw part
mixedInj :: [(Con,VType,VType)] -> Int -> VVal -> VVal -> VVal
mixedInj alts i s r = case [Inj i t v | (t,v) <- sumParts alts s r] of
                        [x,y] -> Pair x y
                        vs -> prodVal vs

-- the sums of a `mixedSum`, each with the value of its part
sumParts :: [(Con,VType,VType)] -> VVal -> VVal -> [(VType,VVal)]
sumParts alts s r = [(VScan (SSum [(c,scanPart x) | (c,x,_) <- alts]), s) | scan]
                    ++ [(VRaw (RSum [(c,raw y) | (c,_,y) <- alts]), r) | not scan || fields rs]
  where
    raw y = maybe (rawPart y) id (viewRaw y)   -- the units of an enumeration are raw
    rs = [y | (_,_,y) <- alts]
    fields = any ((/= Unit) . sortOf)
    scan = fields [x | (_,x,_) <- alts]

-- The value of the product `Types.prodFields fs` of fields with the values vs. Fields of
-- different sorts are split into a pair, and so are the parts of a mixed field.
packFields :: [(Field,VType)] -> [VVal] -> VVal
packFields fs vs
  | VPair{} <- prodFields fs, length fs > 1
  = let (ss,rs) = unzip (zipWith valParts ts vs)
        side s ws = prodVal (map fst (partFields s (zip ws ts)))
    in Pair (side Scan ss) (side Raw rs)
  | otherwise = prodVal vs
  where
    ts = map snd fs

-- Undo prodVal, projecting only when the product is not already a tuple.
fieldsOf :: Monad m => (String -> m Path) -> [Field] -> VVal -> m (K,[VVal])
fieldsOf _ [_] v = return (id,[v])
fieldsOf _ _ (Tuple vs) = return (id,vs)
fieldsOf fresh fs v
  = do let field (i,f) = case v of
                           Var z -> return (child z (SField i f))
                           _ -> fresh "field"
       xs <- mapM field (zip [0..] fs)
       return (compose (zipWith (Proj v) [0..] xs), map Var xs)

-- the values of the fields of a constructor `fields`, followed by those of its padding
padFields :: [VType] -> [VVal] -> [VVal]
padFields fields vs = vs ++ map zero (drop (length vs) fields)
  where
    zero (VRaw (RRaw RFloat64)) = Lit (LitFloat 0)
    zero _ = Lit (LitChar '\0')
