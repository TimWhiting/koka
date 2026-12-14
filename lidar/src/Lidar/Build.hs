-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{-# LANGUAGE PatternSynonyms #-}

-- Builders for typed IR expressions and values.
module Lidar.Build where

import Lidar.Syntax
import Lidar.Traversal( child )
import Lidar.Types( Sort(..), pattern Nullable, alphaEq, partFields, prodFields, prodV, rawPart, scanPart, sortOf )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- Introduce and eliminate the result type Types.withToken. The token is
-- the last scan field, or the entire scan part for a raw-only result.
retToken :: Monad m => (String -> m Path) -> VType -> VVal -> VVal -> m VExpr
retToken fresh t v k
  = case t of
      VRaw _ -> return (Ret (Pair k v))
      VPair{} -> do (p,s,r) <- pairParts fresh t v
                    return (p (Ret (Pair (Tuple [s,k]) r)))
      _ -> return (Ret (Tuple [v,k]))

-- Evaluate a pair once, even if its parts need separate projections. A type with one part
-- has the unit as its other part.
pairParts :: Monad m => (String -> m Path) -> VType -> VVal -> m (K,VVal,VVal)
pairParts _ _ (Pair s r) = return (id,s,r)
pairParts _ (VScan _) v = return (id,v,UnitV)
pairParts _ (VRaw _) v = return (id,UnitV,v)
pairParts fresh t v
  = do (p,x) <- case v of
                  Var z -> return (id,z)
                  _ -> do z <- fresh "pair"
                          return (Let z t (Ret v),z)
       let s = child x (SField 0 scanField)
           r = child x (SField 1 rawField)
       return (p . Proj (Var x) 0 s . Proj (Var x) 1 r, Var s, Var r)

-- Given x : t ⊗ World, bind y : t and k : World.
bindToken :: VType -> Path -> Path -> Path -> K
bindToken t x y k
  = case t of
      VRaw _ -> Proj (Var x) 1 y . Proj (Var x) 0 k
      VPair{} -> let a = child x (SField 0 scanField)
                     b = child x (SField 1 rawField)
                     s = child a (SField 0 (posField 0))
                 in Proj (Var x) 0 a . Proj (Var x) 1 b . Proj (Var a) 0 s . Proj (Var a) 1 k
                    . Let y t (Ret (Pair (Var s) (Var b)))
      _ -> Proj (Var x) 0 y . Proj (Var x) 1 k

-- `some v : V?` for `v : V`: `[some]` of the scan part (see "Nullable values" in `Syntax`)
someValue :: Monad m => (String -> m Path) -> VType -> VVal -> m (K,VVal)
someValue fresh t v
  = do (p,s,r) <- pairParts fresh t v
       return (p, someParts t s r)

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

-- `z : U` at a type `W` that differs from U only in the types of pointers, which are cast by an
-- unchecked `[let-cast]`, and in `?`s that it adds (`[some]`) or keeps (`[is-null]`, which maps
-- the value), given to `k` (once in each branch of an `[is-null]`). Products are cast field by
-- field. `Nothing` if `W` removes a `?` or differs otherwise.
castTo :: VType -> VType -> Path -> (VVal -> Maybe VExpr) -> Maybe VExpr
castTo u w z k
  | alphaEq u w = k (Var z)
  | otherwise
  = case (u,w) of
      (VScan (SPtr _), VScan (SPtr b)) -> let zc = child z SCast in LetCast (Var z) b zc <$> k (Var zc)
      (VScan (SOrNull s), VScan (SOrNull t)) -> let zs = child z SSome
                                                in IsNull (Var z) <$> k (Null (VScan t)) <*> ((,) zs <$> castTo (VScan s) (VScan t) zs (k . Some))
      (_, Nullable t) | not (isNullable u) -> castTo u t z (\v -> k =<< some t v)
      _ | Just fs <- viewProd u, Just gs <- viewProd w, length fs == length gs
        -> let xs = [child z (SField i f) | (i,(f,_)) <- zip [0..] fs]
               go acc [] = case (w,reverse acc) of
                             (VPair{},[s,r]) -> k (Pair s r)
                             (_,vs) -> k (Tuple vs)
               go acc ((x,s,t):rest) = castTo s t x (\v -> go (v:acc) rest)
           in compose [Proj (Var z) i x | (i,x) <- zip [0..] xs] <$> go [] (zip3 xs (map snd fs) (map snd gs))
      _ -> Nothing
  where
    isNullable t = case t of
                     Nullable _ -> True
                     _ -> False
    some t v = case (t,v) of
                 (VPair{}, Pair s r) -> Just (someParts t s r)
                 (VPair{}, _) -> Nothing
                 (VRaw _, _) -> Just (someParts t UnitV v)
                 _ -> Just (someParts t v UnitV)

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
-- different sorts are split into a pair, and the parts of a mixed field are projected.
packFields :: Monad m => (String -> m Path) -> [(Field,VType)] -> [VVal] -> m (K,VVal)
packFields fresh fs vs
  | VPair{} <- prodFields fs, length fs > 1
  = do (ks,ss,rs) <- unzip3 <$> sequence (zipWith part ts vs)
       let side s ws = prodVal (map fst (partFields s (zip ws ts)))
       return (compose ks, Pair (side Scan ss) (side Raw rs))
  | otherwise = return (id,prodVal vs)
  where
    ts = map snd fs
    part t v = case sortOf t of
                 Mixed -> pairParts fresh t v
                 Raw -> return (id,UnitV,v)
                 _ -> return (id,v,UnitV)

-- Undo prodVal, projecting only when the product is not already a tuple.
fieldsOf :: Monad m => (String -> m Path) -> [Field] -> VVal -> m (K,[VVal])
fieldsOf _ [_] v = return (id,[v])
fieldsOf _ [_,_] (Pair s r) = return (id,[s,r])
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
