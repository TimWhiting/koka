-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Backend.Typed.Elab.Coerce( caseValue, unpackK, joinFields, coerce, coerceInst, coerceExpr, coerceYielded, coerceResult, coerceTested, Test(..), yields, yieldingCase, genVal, genPtr, applyFun, wrapped ) where

import qualified Data.Map as M
import Data.List( sortOn )
import Data.Maybe( isJust )
import Lidar.Syntax
import Lidar.Build( K, compose, someValue, nullValue, projectFields, mixedInj, castTo, retToken, bindToken )
import Lidar.Traversal( varPath, child, hasRegion, bindAt, valAt, scanBind, whole, onePart )
import Lidar.Types
import Lidar.Elab.TypeMatch( match )
import Lidar.Elab.Representation
import Backend.Typed.Elab.Monad
import Control.Monad.Reader( asks )
import Lidar.Pretty( ppr )
import Common.NamePrim( nameYielding, nameTrue, nameFalse )
import Type.Type( typeBool )
import Backend.Typed.LidarName( toLidar )

-- a pointer to a value `w : A`, generalized at `(∀ā. A)*`
genVal :: VType -> AVal -> E (K,VVal)
genVal t@(VType (SPtr (AForall _ a)) (RProd [])) w = genPtr t (VVal (Ptr a w) RUnit)
genVal t@(VType (SPtr a) (RProd [])) w = genPtr t (VVal (Ptr a w) RUnit)
genVal t _ = failE ("not a pointer type: " ++ ppr t)

-- a pointer `v : A*`, generalized at `(∀ā. A)*`
genPtr :: VType -> VVal -> E (K,VVal)
genPtr t@(VType (SPtr (AForall tvs _)) (RProd [])) v
  = do (x,w) <- freshAt "l" t
       return (Let x t (Gen tvs (Ret v)), w)
genPtr _ v = return (id, v)

-- A value is injected into `W?` by `[some]`. A value `V?` (a result that Koka does not test)
-- is used as a `V` after a test for null (`extractNull`), and as a `W?` by a test that maps
-- its V. A function used where its results may yield (`addsNull`) is cast (`[let-cast]`), not
-- eta-expanded: it does not yield, so the tests of its callers take the non-yielding branch.
coerce :: VType -> VType -> VVal -> E (K,VVal)
coerce from to v
  | alphaEq from to = return (id,v)
  | Just w <- nullable to, not (isNull from)
  = do (k,v') <- coerce from w v
       return (k, someValue v')
  | Just f <- nullable from, not (isNull to)
  = do (k1,w) <- extractNull f v
       (k2,u) <- coerce f to w
       return (k1 . k2, u)
  | Just f <- nullable from, Just t <- nullable to, not (addsNull from to)
  = mapNull f t v
  | addsNull from to = castV from to v
  | not (isPtr from) && alphaEq to (boxrep from) = boxV from v
  | not (isPtr to) && alphaEq from (boxrep to), VVal s RUnit <- v = unboxV to s
  | otherwise
  = case (from,to) of
      (VType (SPtr a) (RProd []), VType (SPtr b) (RProd [])) | VVal w RUnit <- v, Just (tvs,itvs,ps,r,qs,s) <- funPair a b -> wrapFun tvs itvs ps r qs s w
      (VType (SPtr (AForall tvs a)) (RProd []), _) | VVal w RUnit <- v, Just sub <- match tvs a (ptrA to) -> instPoly tvs a sub w to
      _ -> failE ("cannot coerce " ++ ppr from ++ " to " ++ ppr to)

-- a sum is boxed by a case on it (and on its nested sums), and each alternative builds the whole
-- boxed value at once, so that no variable is bound at a boxed type
boxV :: VType -> VVal -> E (K,VVal)
boxV t v
  | isMultiSum t = do (r,w) <- freshAt "b" (VType (SPtr (boxA t)) (RProd []))
                      body <- leafAV (VType (SPtr (boxA t)) (RProd [])) t v (\i a -> return (Ret (VVal (Ptr (boxA t) (injA (shapeLeaves t) i a)) RUnit)))
                      return (Let r (VType (SPtr (boxA t)) (RProd [])) body, w)
  | VType (SProd []) (RRaw r) <- t
  = case v of
      VVal SUnit w -> return (id, VVal (Ptr (AScalar r) (Scalar w)) RUnit)
      _ -> failE "expected a raw scalar for boxing"
  | Just s <- scalarField t
  = do p <- maybe (failE "expected a single-sort scalar product") return (onePart v)
       (k1,w) <- fieldOf t p
       (k2,b) <- boxV s w
       return (k1 . k2, b)
  | otherwise = return (id, VVal (Ptr (boxA t) (boxLeaf t v)) RUnit)

-- the only field `w` of `v : t` (`scalarField`)
fieldOf :: VType -> Val -> E (K,VVal)
fieldOf t v
  | Just fs <- viewProd t
  = do x <- fresh "f"
       let i = leafField fs
           field = case v of
                     SV _ -> SV (SVar x)
                     RV _ -> RV (RVar x)
       (k,w) <- fieldOf (snd (fs !! i)) field
       return (Proj v i x . k, w)
  | VType (SExists tvs b) (RProd []) <- t, SV s <- v
  = do x <- fresh "f"
       (k,w) <- fieldOf (VType b (RProd [])) (SV (SVar x))
       return (Unpack s tvs x . k, w)
  | otherwise = return (id,whole v)

-- the boxed leaf of `v : t` and its position in `shapeLeaves(t)`, given to the continuation in
-- every alternative
leafAV :: VType -> VType -> VVal -> (Int -> AVal -> E VExpr) -> E VExpr
leafAV res t v k
  | Just ts <- valueAlts t, isMultiSum t
  = caseValue res t v id $ \i w ->
      leafAV res (snd (ts !! i)) w (k . (+ (leafStarts ts !! i)))
  | otherwise = k 0 (boxLeaf t v)

-- Match in the requested order. The two tags of a mixed sum always agree.
caseValue :: VType -> VType -> VVal -> (Int -> Int) -> (Int -> VVal -> E VExpr) -> E VExpr
caseValue res t (VVal s r) order branch
  = case t of
      VType (SSum ts) (RProd []) -> cases (SV s) ts order (\i x -> branch i (VVal (SVar x) RUnit))
      VType (SProd []) (RSum ts) -> cases (RV r) ts order (\i x -> branch i (VVal SUnit (RVar x)))
      VType (SSum ss) (RSum rs) | Just ts <- viewMixedSum t ->
        cases (SV s) ss order $ \i x ->
          cases (RV r) rs id $ \j y ->
            if i /= j then return (Unreachable Nothing res)
            else let (_,a,b) = ts !! i
                     payload | a == VType (SProd []) (RProd []) = VVal SUnit (RVar y)
                             | b == VType (SProd []) (RProd []) = VVal (SVar x) RUnit
                             | otherwise = VVal (SVar x) (RVar y)
                 in branch i payload
      _ -> failE "expected a value sum"
  where
    -- Elaborate in constructor order to keep fresh names stable, then order the tests.
    cases w ts priority body = CaseV w . sortOn (\(i,_,_) -> priority i) <$> mapM alt (zip [0..] ts)
      where
        alt (i,(c,_)) = do y <- case varPath (whole w) of
                                  Just z -> return (child z (SInjV i c))
                                  _     -> fresh "y"
                           b <- body i y
                           return (i,y,b)

unboxV :: VType -> SVal -> E (K,VVal)
unboxV t v
  = do a <- fresh "u"
       (k,w) <- unboxAV t a
       return (Deref v a . k, w)

unboxAV :: VType -> Path -> E (K,VVal)
unboxAV t a
  | Just s <- scalarField t
  = do (k,w) <- unboxAV s a
       return (k, withField t w)
  | otherwise
  = case t of
      VType (SProd []) (RProd []) -> return (id, VVal SUnit RUnit)
      _ | Just ts <- valueAlts t, isMultiSum t ->
        do (r,v) <- freshAt "s" t
           body <- caseSum (leafCons ts) (shapeLeaves t) a (\j y -> (\(k,w) -> k (Ret w)) <$> unboxLeaf t j y)
           return (Let r t body, v)
      VType (SProd []) (RRaw _) -> do x <- fresh "x"
                                      return (Unscalar a x, VVal SUnit (RVar x))
      _ -> do (x,v) <- freshAt "x" t
              return (Unbox a x, v)

-- the value of type `t` whose leaf at position `j` is `y`
unboxLeaf :: VType -> Int -> Path -> E (K,VVal)
unboxLeaf t j y
  | Just ts <- valueAlts t, isMultiSum t, Just parts <- viewMixedSum t
  = do let (i,start) = last [(i,s) | (i,s) <- zip [0..] (leafStarts ts), s <= j]
       (k,w) <- unboxLeaf (snd (ts !! i)) (j - start) y
       return (k, mixedInj parts i w)
  -- Non-unit leaves are always boxed by boxLeaf, even raw scalars.
  | VType (SProd []) (RProd []) <- t = return (id, VVal SUnit RUnit)
  | otherwise = do (x,v) <- freshAt "x" t
                   return (Unbox y x, v)

unpackK :: SVal -> [TVar] -> E (K,SVal)
unpackK v ids = do u <- fresh "e"
                   return (Unpack v ids u, SVar u)

-- The fields `fs` of a constructor from the scan part `s` and the raw part `r` of its payload,
-- in source order, before binding a constructor pattern: their product if they have one sort.
joinFields :: [(Field,VType)] -> SVal -> RVal -> E (K,Either VVal [VVal])
joinFields fs s r
  | length fs > 1, sortOf (prodFields fs) == Mixed
  = do let ts = zip [0::Int ..] (map snd fs)
           part side fields = do let indices = map fst (partFields side ts)
                                 (k,vs) <- fields (map fst (partFields side fs))
                                 return (k, M.fromList (zip indices vs))
       (p,ss) <- part Scan scanFields
       (q,rs) <- part Raw rawFields
       let value i = VVal (M.findWithDefault SUnit i ss) (M.findWithDefault RUnit i rs)
       return (p . q, Right (map (value . fst) ts))
  | otherwise = return (id, Left (VVal s r))
  where
    scanFields [_] = return (id,[s])
    scanFields _ | STuple vs <- s = return (id,vs)
    scanFields names = fmap (map SVar) <$> projectFields fresh names (SV s)
    rawFields [_] = return (id,[r])
    rawFields _ | RTuple vs <- r = return (id,vs)
    rawFields names = fmap (map RVar) <$> projectFields fresh names (RV r)

-- whether two types differ only in their `?`s and tokens, but not in a token at the top, so
-- that a cast (`castV`, `castE`) or a trusted removal of a `?` (`checked`) relates them
castable :: VType -> VType -> Bool
castable from to = alphaEq (eraseEv from) (eraseEv to) && holdsToken from == holdsToken to

-- `to` is `from` with `?`s and tokens added to the results of functions (`V` to `V? ⊗ World`),
-- where function parameters are contravariant and all other types are compared as they are
addsNull :: VType -> VType -> Bool
addsNull from to
  | alphaEq from to = True
  | Just t <- unToken to, Nothing <- unToken from = addsNull from t
  | Just f <- unToken from, Just t <- unToken to = addsNull f t
  | Just t <- nullable to, not (isNull from) = addsNull from t
  | Just f <- nullable from, Just t <- nullable to = addsNull f t
  | VType (SPtr a) (RProd []) <- from, VType (SPtr b) (RProd []) <- to = addsA a b
  | otherwise = False
  where
    addsA (AFun ps r) (AFun qs s)
      = let (ps0,pk) = tokenParam ps
            (qs0,qk) = tokenParam qs
        in (qk || not pk) && length ps0 == length qs0 && and [m == n && addsNull q p | ((m,p),(n,q)) <- zip ps0 qs0] && addsNull r s
    addsA (AForall as a) (AForall bs b)
      = length as == length bs && addsA a (inst bs (map AVar as) b)
    addsA _ _ = False

-- The V of `v : V?`, which is not null as Koka does not test it: `let x : V = is-null v of
-- { null -> unreachable; y -> ret y }`. Where Koka passes on a dummy as a value (`envTrusted`),
-- the `?` is removed without a test (`[cast-ev]`).
extractNull :: VType -> VVal -> E (K,VVal)
extractNull f v
  = do trusted <- asks envTrusted
       (x,xv) <- freshAt "x" f
       body <- if trusted then return (CastEv (orNull f) f (Ret v))
               else (\(test,y) -> test (Ret y)) <$> testNull f v (Unreachable Nothing f)
       return (Let x f body, xv)

-- `v : V?` at `W?`: the null is the null of W, and the V is coerced to W
mapNull :: VType -> VType -> VVal -> E (K,VVal)
mapNull f t v
  = do (x,xv) <- freshAt "x" (orNull t)
       (test,y) <- testNull f v (Ret (nullValue t))
       (k,w) <- coerce f t y
       return (Let x (orNull t) (test (k (Ret (someValue w)))), xv)

-- The test of `v : t?` for null, with the value `t` in the other branch. A pair is tested
-- by its scan part, and its value is rebuilt with the untouched raw part. A raw type is not
-- tested: its scan part `𝟙?` is full.
testNull :: VType -> VVal -> VExpr -> E (K,VVal)
testNull t (VVal s r) n
  | rawOnly t = return (id, VVal SUnit r)
  | otherwise = do y <- fresh "some"
                   return (IsNull s n . (,) y, VVal (SVar y) r)

-- `v : from` at the type `to`, which differs from `from` in the types under pointers and in
-- `?`s that it adds or keeps (`Build.castTo`): a pointer by `[let-cast]`
castV :: VType -> VType -> VVal -> E (K,VVal)
castV from to v
  | VType (SPtr _) (RProd []) <- from, VType (SPtr b) (RProd []) <- to
  = case v of
      VVal s RUnit -> do y <- case s of
                                SVar z -> return (child z SCast)
                                _ -> fresh "c"
                         return (LetCast s b y, VVal (SVar y) RUnit)
      _ -> failE ("expected a pointer for a cast to " ++ ppr to)
  | otherwise
  = do (x,xv) <- freshAt "c" to
       e <- castE from to (Ret v)
       return (Let x to e, xv)

-- `e : from` at the type `to` (`castV`)
castE :: VType -> VType -> VExpr -> E VExpr
castE from to e
  = do (r,rv) <- freshAt "c" from
       case castTo from to rv (Just . Ret) of
         Just body -> return (Let r from e body)
         Nothing -> failE ("cannot cast " ++ ppr from ++ " to " ++ ppr to)

-- The value `v` of a generic type instantiated at `from`, at its Koka instance `to`. The IR
-- has no effects, so the `?`s and tokens of `from` follow the effect variables of the generic type, while
-- `to` follows their instances. Where these differ only in `?`s and tokens (an effect variable
-- instantiated at a total effect), a function value is wrapped (`wrapped`), whose results are
-- tested for null, and a value that holds functions under a type constructor, as in
-- `list<(int, World) -> int? ⊗ World>` at `list<(int) -> int>`, is cast (`castV`): this
-- trusts Koka's typing. A `V?` at a `V` is tested for null (`extractNull`).
coerceInst :: VType -> VType -> VVal -> E (K,VVal)
coerceInst from to v
  | Just f <- nullable from, not (isNull to)
  = do (k1,w) <- extractNull f v
       (k2,u) <- coerceInst f to w
       return (k1 . k2, u)
  | not (alphaEq from to) && castable from to && not (wrapped from to) = castV from to v
  | otherwise = coerce from to v

-- A function value whose type differs only in `?`s and tokens, but not as `addsNull`, is
-- wrapped (`wrapFun`), so that its results are tested for null rather than cast
wrapped :: VType -> VType -> Bool
wrapped from to
  = case (from,to) of
      (VType (SPtr a) (RProd []), VType (SPtr b) (RProd [])) -> isJust (funPair a b) && not (addsNull from to)
      _ -> False

isNull :: VType -> Bool
isNull t = case t of
             VType SOrNull{} _ -> True
             _ -> False

-- The expression `e : from` at the type `to`. Where both may be the dummy of a yield, a
-- result `U? ⊗ World` is tested for a yield (`yieldingCase` on its token), its U is
-- extracted (`[is-null]`), and the yielding branch is the dummy (`yieldedWith`).
-- Otherwise, Koka does not test the result: it knows that it cannot yield (such as the
-- result of an effect-polymorphic function at a total effect, of a `deref`, or of a call
-- through `unsafe-total-cast`, which makes it look total), or the code tests the flag itself
-- (`std/core/hnd`, and its `local-var` and `finally` where they are inlined: there the result
-- may be a dummy, which elaboration passes on at `V?` to `prompt-local-var` or
-- `finally-prompt`). A result that differs from `to` only in `?`s and tokens is then cast
-- (`castE`), except that its `?` at the top is removed by a test for null (`checked`),
-- added by `[some]`, and a function value is wrapped (`wrapped`). A coercion (such as an unboxing) would inspect a dummy, so it is tested,
-- and the yielding branch passes on a dummy of the type `to` (cast from `to?`), as Koka does.
--
-- The token of a token-threaded `to` is that of `from`, or the current token (`takeToken`)
-- if `from` has none. A `from` with a token is coerced only to a `to` with one: code without
-- a token calls a function that takes one in a `[total]` region (`region`), whose result
-- has a token.
coerceExpr :: VType -> VType -> VExpr -> E VExpr
coerceExpr = coerceResult False

-- `coerceExpr` of a call that always yields (a yield primitive of `std/core/hnd`, which
-- returns the dummy with the flag set): where its result would be tested for a yield, only
-- the yielding branch is emitted (`yielded`), as Koka emits no test there.
coerceYielded :: VType -> VType -> VExpr -> E VExpr
coerceYielded = coerceResult True

coerceResult :: Bool -> VType -> VType -> VExpr -> E VExpr
coerceResult always from to e
  | Just (from0,to0) <- testedAt from to
  = if always && yields from0 then yielded from0 e (return . yieldedWith to . SVar) else tested from0 to0 to e
  | alphaEq from to = return e
  | Just to0 <- unToken to, Nothing <- unToken from
  = do (kt,k) <- takeToken
       kt <$> coerceTo from to0 e (\v -> return (retToken to0 v k))
  | castable from to && yields from && not (yields to)
  = checked from to e
  | castable from to && (yields from || not (yields to)) && not (wrapped from to)
  = castE from to e
  | otherwise
  = coerceTo from to e (return . Ret)

-- The types without tokens of a result `from` and of its type `to` where `coerceResult` coerces
-- it by `tested`: both have a token, and the result is not cast.
testedAt :: VType -> VType -> Maybe (VType,VType)
testedAt from to
  | Just from0 <- unToken from, Just to0 <- unToken to
  , not (alphaEq from to)
  , not (castable from to && (yields from && not (yields to) || (yields from || not (yields to)) && not (wrapped from to)))
  = Just (from0,to0)
  | otherwise = Nothing

-- A test for a yield of a result, in an expression of the type `testType`: its yielding branch
-- and the branch that does not yield, which binds the value to `testVar`, each given its new token.
data Test = Test{ testVar :: Bind, testType :: VType, testYielding :: Path -> E VExpr, testValue :: Path -> E VExpr }

-- `e : from` at `to` (`t? ⊗ World`), followed by the test `test` of its result, whose value is
-- bound at `t`. Where the coercion tests the result itself (`tested`), the coercion moves into
-- the branch of that test that does not yield, which continues with `test`: one test remains,
-- as in Koka's C backend. If `e` always yields (`coerceYielded`), only the yielding branch of
-- `test` remains (`yielded`).
coerceTested :: Bool -> VType -> VType -> VExpr -> Test -> E VExpr
coerceTested always from to e test
  | always, Just from0 <- unToken from, yields from0
  = yielded from0 e (testYielding test)
  | Just (from0,to0) <- testedAt from to, yields from0
  = testOn from0 e test (\r0 k ->
                           do (k1,w) <- extract from0 r0 (testType test)
                              (k2,v) <- coerce (unNull from0) (unNull to0) w
                              k1 . k2 . Let (testVar test) (unNull to0) (Ret v) <$> testValue test k)
  | Just to0 <- unToken to
  = do e' <- coerceExpr from to e
       testOn to0 e' test $ \r0 k ->
         do (t,w) <- testNull (unNull to0) r0 (Unreachable Nothing (testType test))
            t . Let (testVar test) (unNull to0) (Ret w) <$> testValue test k
  | otherwise = failE ("a test for a yield of a result without a token: " ++ ppr to)

-- `e : u ⊗ World` tested for a yield, whose branch that does not yield is `value`, given the
-- value and the new token
testOn :: VType -> VExpr -> Test -> (VVal -> Path -> E VExpr) -> E VExpr
testOn u e test value
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       bindToken u r r0 k e <$> yieldingCase (SVar k) (testYielding test) (value (valAt u r0))

-- `e : u ⊗ World`, which always yields, continued by the yielding branch `m` of a test for a
-- yield (`exceptional`, as in `yieldingCase`), given its token; its value, the dummy, is unused
yielded :: VType -> VExpr -> (Path -> E VExpr) -> E VExpr
yielded u e m
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       bindToken u r r0 k e . Exceptional <$> m k

-- Whether a result may be the dummy of a yield: `V?`, or `V? ⊗ World` (see "Effect yields" in
-- `Lidar.Syntax`).
yields :: VType -> Bool
yields t
  = case maybe t id (unToken t) of
      VType SOrNull{} _ -> True
      _ -> False

-- The dummy of a yield with the token `k` at the type `W`, the result of a token-threaded
-- function: `ret (null, k) : V? ⊗ World`. Where `W` is `V ⊗ World`, the function cannot yield
-- by its type, so a yield there is `unreachable`.
yieldedWith :: VType -> SVal -> VExpr
yieldedWith w k
  | Just u <- unToken w, yields u = retToken u (nullValue (unNull u)) k
  | otherwise = Unreachable Nothing w

-- Koka's test for a yield on the token `k`: the external `yielding`, whose result selects the
-- yielding branch `m3` (`exceptional`, as fip functions are only fip if no effect yields) or the
-- other branch `m2`, each given the new token
yieldingCase :: SVal -> (Path -> E VExpr) -> (Path -> E VExpr) -> E VExpr
yieldingCase k m3 m2
  = do sig <- env >>= maybe (failE "no signature for yielding") return . M.lookup nameYielding . envSigs
       recordSig nameYielding sig
       tbool <- vt typeBool
       p <- fresh "p"
       b <- fresh "b"
       k' <- fresh "k"
       e3 <- m3 k'
       e2 <- m2 k'
       let alt i c e = (i, child b (SInjV i (Con (toLidar c))), e)
       return (bindToken tbool p b k' (Call (toLidar nameYielding) [] [VVal k RUnit])
                 (CaseV (RV (RVar b)) [alt 0 nameFalse e2, alt 1 nameTrue (Exceptional e3)]))

-- `e : U?` or `U? ⊗ World`, which Koka does not test, at `to`: its U is extracted by a test for
-- null, which fails only if Koka's typing is wrong. Where Koka passes on a dummy as a value
-- (`envTrusted`), the `?` is removed without a test (`[cast-ev]`).
checked :: VType -> VType -> VExpr -> E VExpr
checked from to e
  = do trusted <- asks envTrusted
       if trusted then coerceExpr from' to (CastEv from from' e) else checkedNull from to e
  where
    from' = notNull from

-- the type `U` or `U ⊗ World` of a result `U?` or `U? ⊗ World`
notNull :: VType -> VType
notNull from = maybe (unNull from) (withToken . unNull) (unToken from)

checkedNull :: VType -> VType -> VExpr -> E VExpr
checkedNull from to e
  = do r <- fresh "r"
       let from' = notNull from
       body <- case unToken from of
                 Just u -> do r0 <- fresh "r"
                              k <- fresh "k"
                              (test,y) <- testNull (unNull u) (valAt u r0) (Unreachable Nothing from')
                              return (bindToken u r r0 k e (test (retToken (unNull u) y (SVar k))))
                 Nothing -> do (test,y) <- testNull from' (valAt from r) (Unreachable Nothing from')
                               return (Let (bindAt from r) from e (test (Ret y)))
       coerceExpr from' to body

-- `e : from`, which is not the dummy, at `to`, given the tail `ret` of a value
coerceTo :: VType -> VType -> VExpr -> (VVal -> E VExpr) -> E VExpr
coerceTo from to e ret
  = do (r,rv) <- freshAt "r" from
       (k,v) <- coerce from to rv
       Let r from e . k <$> ret v

-- `e : from₀ ⊗ World` at `to₀ ⊗ World` (`to`), tested for a yield if `from₀` may be the dummy
tested :: VType -> VType -> VType -> VExpr -> E VExpr
tested from0 to0 to e
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       (k1,w) <- extract from0 (valAt from0 r0) to
       (k2,v) <- coerce (unNull from0) to0 w
       let value t = return (k1 . k2 $ retToken to0 v (SVar t))
       test <- if yields from0
                 then yieldingCase (SVar k) (return . yieldedWith to . SVar) value
                 else value k
       return (bindToken from0 r r0 k e test)

-- the value of `r : u` after a test for a yield, extracted if `u` is `V?` (in an expression of
-- type `full`)
extract :: VType -> VVal -> VType -> E (K,VVal)
extract u r full
  = case nullable u of
      Just t -> testNull t r (Unreachable Nothing full)
      _ -> return (id, r)

instPoly :: [TVar] -> AType -> Sub -> SVal -> VType -> E (K,VVal)
instPoly tvs a sub v to
  = coerce (VType (SPtr (subst sub a)) (RProd [])) to (VVal (TyApp v [M.findWithDefault atAny tv sub | tv <- tvs]) RUnit)

-- A function `v` with the parameters `ps` as one with the parameters `qs`. The token of the
-- wrapper is that of `v`; without one, the result of `v` gets the token of the wrapper, or
-- the call of `v` is a `[total]` region (`region`).
wrapFun :: [TVar] -> [TVar] -> [(Mode,VType)] -> VType -> [(Mode,VType)] -> VType -> SVal -> E (K,VVal)
wrapFun tvs itvs ps r qs s v
  = do ys <- mapM (\(_,q) -> freshAt "w" q) qs
       let (qs0,qk) = tokenParam qs
           (ps0,pk) = tokenParam ps
           token = if qk then Just (bindScan (fst (last ys))) else Nothing
       (ks,args) <- unzip <$> mapM (\((_,q),(_,p),(_,y)) -> coerceInst q p y) (zip3 qs0 ps0 ys)
       body <- funBody token $ withResult s $ (if pk then region else id) $
               do (kt,targs) <- takeTokenIf pk
                  call <- applyFun (AFun ps r) (tapp v (map AVar itvs)) (args ++ targs)
                  expect <- result
                  compose ks . kt <$> coerceExpr r expect call
       let lam  = Lam [(y,m,q) | ((y,_),(m,q)) <- zip ys qs] s body
       genVal (VType (SPtr (forallA tvs (AFun qs s))) (RProd [])) lam

-- Immediately applied coercion adapters need no closure, unless the adapter is a `[total]`
-- region where a token is in scope (`regionAllowed`). Bind arguments outside
-- the lambda's scope first, so its parameters cannot capture names in later arguments.
-- A top-level function is called directly rather than through its static closure. Any
-- other function value of type `a` is bound first, so that the closure that `[app]`
-- consumes is a child of a variable, which can be duplicated (`[dup]` is on pointers).
applyFun :: AType -> VVal -> [VVal] -> E VExpr
applyFun a f@(VVal (Ptr _ (Lam ps _ body)) RUnit) args
  = do free <- regionAllowed
       if not free && hasRegion body then applyClosure a f args else inlineFun ps body args
applyFun a fv args
  | Just (f,tys) <- knownFun fv []
  = return (Call f tys args)
  | otherwise
  = applyClosure a fv args

inlineFun :: [(Bind,Mode,VType)] -> VExpr -> [VVal] -> E VExpr
inlineFun ps body args
  = do xs <- mapM (\((_,_,t),_) -> freshAt "arg" t) (zip ps args)
       let actuals = [Let x t (Ret v) | ((x,_),(_,_,t),v) <- zip3 xs ps args]
           formals = [Let p t (Ret xv) | ((p,_,t),(_,xv)) <- zip ps xs]
       return (compose (actuals ++ formals) body)

applyClosure :: AType -> VVal -> [VVal] -> E VExpr
applyClosure a fv args
  = do s <- fresh "f"
       let g = child s SDeref
       return (Let (scanBind s) (VType (SPtr a) (RProd [])) (Ret fv) (Deref (SVar s) g (App g args)))
