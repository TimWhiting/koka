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
import Lidar.Types( Sort(..), alphaEq, boxPayload, partType, partFields, prodV, sortOf, unNull, unToken, yields )

-- A continuation that wraps an expression.
type K = VExpr -> VExpr

compose :: [K] -> K
compose = foldr (.) id

-- The dummy of a yield with the token `k` at the type `W`, the result of a token-threaded
-- function: `ret (null, k) : V? ⊗ World`. Where `W` is `V ⊗ World`, the function cannot yield
-- by its type, so a yield there is `unreachable`.
yieldedWith :: VType -> VVal -> VExpr
yieldedWith w k
  | yields w = Ret (Tuple [Null (unNull (maybe w id (unToken w))), k])
  | otherwise = Unreachable Nothing w

-- `z : U` at a type `W` that differs from U only in the types of pointers, which are cast by an
-- unchecked `[let-cast]`, and in `?`s that it adds (`[some]`) or keeps (`[is-null]`, which maps
-- the value), given to `k` (once in each branch of an `[is-null]`). Products are cast field by
-- field. `Nothing` if `W` removes a `?` or differs otherwise.
castTo :: VType -> VType -> Path -> (VVal -> Maybe VExpr) -> Maybe VExpr
castTo u w z k
  | alphaEq u w = k (Var z)
  | otherwise
  = case (u,w) of
      (VPtr _, VPtr b) -> let zc = child z SCast in LetCast (Var z) b zc <$> k (Var zc)
      (VOrNull s, VOrNull t) -> let zs = child z SSome
                                in IsNull (Var z) <$> k (Null t) <*> ((,) zs <$> castTo s t zs (k . Some))
      (_, VOrNull t) -> castTo u t z (k . Some)
      (VProd fs, VProd gs) | length fs == length gs
        -> let xs = [child z (SField i f) | (i,(f,_)) <- zip [0..] fs]
               go acc [] = k (Tuple (reverse acc))
               go acc ((x,s,t):rest) = castTo s t x (\v -> go (v:acc) rest)
           in compose [Proj (Var z) i x | (i,x) <- zip [0..] xs] <$> go [] (zip3 xs (map snd fs) (map snd gs))
      _ -> Nothing

-- the product of values (`Types.prodV`)
prodVal :: [VVal] -> VVal
prodVal []  = UnitV
prodVal [v] = v
prodVal vs  = Tuple vs

-- The sum `⊕ᵢ ⟨Sᵢ | Rᵢ⟩` of alternatives with a scan part Sᵢ and a raw part Rᵢ (`Types.sortOf`)
-- as a scan sum `⊕ᵢ Sᵢ` and a raw sum `⊕ᵢ Rᵢ` with the same constructors, in a product. Where
-- the parts of one sort are all units, it is only the sum of the other sort; a sum of units is
-- an enumeration, so a raw sum. `Representation.viewMixedSum` recognises it.
mixedSum :: [(Con,VType,VType)] -> VType
mixedSum alts = prodV [t | (t,_) <- sumParts alts UnitV UnitV]

-- the alternative i of a `mixedSum`, given its scan part and its raw part
mixedInj :: [(Con,VType,VType)] -> Int -> VVal -> VVal -> VVal
mixedInj alts i s r = prodVal [Inj i t v | (t,v) <- sumParts alts s r]

-- the sums of a `mixedSum`, each with the value of its part
sumParts :: [(Con,VType,VType)] -> VVal -> VVal -> [(VType,VVal)]
sumParts alts s r = [(VSum ss, s) | scan] ++ [(VSum rs, r) | not scan || fields rs]
  where
    ss = [(c,x) | (c,x,_) <- alts]
    rs = [(c,y) | (c,_,y) <- alts]
    fields = any ((/= Unit) . sortOf . snd)
    scan = fields ss

-- The value of a box payload, in the order of Types.boxPayload.
packPayload :: MonadFail m => (String -> m Path) -> VType -> VVal -> m (K,VVal)
packPayload fresh t v
  | VPair{} <- boxPayload t
  = do (k,s,r) <- splitProduct fresh t v
       return (k,Pair s r)
  | otherwise = return (id,v)

-- Separate the fields of a mixed constructor, also splitting nested products.
splitProduct :: MonadFail m => (String -> m Path) -> VType -> VVal -> m (K,VVal,VVal)
splitProduct fresh t v
  | sortOf t == Raw = return (id,UnitV,v)
  | sortOf t /= Mixed = return (id,v,UnitV)
  | VExists tvs b <- t
  = do y <- fresh "e"
       let p = Unpack v tvs y
       (q,s,r) <- splitProduct fresh b (Var y)
       (st,_) <- either fail return (partType Scan t)
       return (p . q, Pack st (map AVar tvs) s,r)
  | VProd fs <- t
  = do (p,vs) <- fieldsOf fresh (map fst fs) v
       let ts = map snd fs
       (ks,ss,rs) <- unzip3 <$> sequence (zipWith (splitProduct fresh) ts vs)
       let part side ws = prodVal (map fst (partFields side (zip ws ts)))
       return (p . compose ks, part Scan ss, part Raw rs)
  | otherwise = fail "expected a mixed product"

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
    zero (VRaw RFloat64) = Lit (LitFloat 0)
    zero _ = Lit (LitChar '\0')
