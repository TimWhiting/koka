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
import Lidar.Build( K, compose, pairParts, someValue, nullValue, fieldsOf, mixedInj, prodVal, castTo, retToken, bindToken )
import Lidar.Traversal( child, hasRegion )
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
genVal t@(VScan (SPtr (AForall _ a))) w = genPtr t (Ptr a w)
genVal t@(VScan (SPtr a)) w = genPtr t (Ptr a w)
genVal t _ = failE ("not a pointer type: " ++ ppr t)

-- a pointer `v : A*`, generalized at `(∀ā. A)*`
genPtr :: VType -> VVal -> E (K,VVal)
genPtr t@(VScan (SPtr (AForall tvs _))) v
  = do x <- fresh "l"
       return (Let x t (Gen tvs (Ret v)), Var x)
genPtr _ v = return (id, v)

-- A value is injected into `W?` by `[some]`. A value `V?` (a result that Koka does not test)
-- is used as a `V` after a test for null (`extractNull`), and as a `W?` by a test that maps
-- its V. A function used where its results may yield (`addsNull`) is cast (`[let-cast]`), not
-- eta-expanded: it does not yield, so the tests of its callers take the non-yielding branch.
coerce :: VType -> VType -> VVal -> E (K,VVal)
coerce from to v
  | alphaEq from to = return (id,v)
  | Nullable w <- to, not (isNull from)
  = do (k,v') <- coerce from w v
       (p,u) <- someValue fresh w v'
       return (k . p, u)
  | Nullable f <- from, not (isNull to)
  = do (k1,w) <- extractNull f v
       (k2,u) <- coerce f to w
       return (k1 . k2, u)
  | Nullable f <- from, Nullable t <- to, not (addsNull from to)
  = mapNull f t v
  | addsNull from to = castV from to v
  | not (isPtr from) && alphaEq to (boxrep from) = boxV from v
  | not (isPtr to) && alphaEq from (boxrep to) = unboxV to v
  | otherwise
  = case (from,to) of
      (VScan (SPtr a), VScan (SPtr b)) | Just (tvs,itvs,ps,r,qs,s) <- funPair a b -> wrapFun tvs itvs ps r qs s v
      (VScan (SPtr (AForall tvs a)), _) | Just sub <- match tvs a (ptrA to) -> instPoly tvs a sub v to
      _ -> failE ("cannot coerce " ++ ppr from ++ " to " ++ ppr to)

-- a sum is boxed by a case on it (and on its nested sums), and each alternative builds the whole
-- boxed value at once, so that no variable is bound at a boxed type
boxV :: VType -> VVal -> E (K,VVal)
boxV t v
  | isMultiSum t = do r <- fresh "b"
                      body <- leafAV (VScan (SPtr (boxA t))) t v (\i a -> return (Ret (Ptr (boxA t) (injA (shapeLeaves t) i a))))
                      return (Let r (VScan (SPtr (boxA t))) body, Var r)
  | VRaw (RRaw r) <- t  = return (id, Ptr (AScalar r) (Scalar v))
  | Just s <- scalarField t = do (k1,w) <- fieldOf t v
                                 (k2,b) <- boxV s w
                                 return (k1 . k2, b)
  | otherwise    = return (id, Ptr (boxA t) (boxLeaf t v))

-- the only field `w` of `v : t` (`scalarField`)
fieldOf :: VType -> VVal -> E (K,VVal)
fieldOf t v
  | Just fs <- viewProd t
  = do x <- fresh "f"
       let i = leafField fs
       (k,w) <- fieldOf (snd (fs !! i)) (Var x)
       return (Proj v i x . k, w)
  | VScan (SExists tvs b) <- t
  = do x <- fresh "f"
       (k,w) <- fieldOf (VScan b) (Var x)
       return (Unpack v tvs x . k, w)
  | otherwise = return (id,v)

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
caseValue res t v order branch
  = case t of
      VScan (SSum ts) -> cases v ts order branch
      VRaw (RSum ts) -> cases v ts order branch
      VPair (SSum ss) (RSum rs) | Just ts <- viewMixedSum t ->
        do (k,[s,r]) <- fieldsOf fresh [scanField,rawField] v
           fmap k $ cases s ss order $ \i x ->
             cases r rs id $ \j y ->
               if i /= j then return (Unreachable Nothing res)
               else let (_,a,b) = ts !! i
                    in branch i (if a == VScan (SProd []) then y else if b == VScan (SProd []) then x else Pair x y)
      _ -> failE "expected a value sum"
  where
    -- Elaborate in constructor order to keep fresh names stable, then order the tests.
    cases w ts priority body = CaseV w . sortOn (\(i,_,_) -> priority i) <$> mapM alt (zip [0..] ts)
      where
        alt (i,(c,_)) = do y <- case w of
                                  Var z -> return (child z (SInjV i c))
                                  _     -> fresh "y"
                           b <- body i (Var y)
                           return (i,y,b)

unboxV :: VType -> VVal -> E (K,VVal)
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
      VScan (SProd []) -> return (id, UnitV)
      _ | Just ts <- valueAlts t, isMultiSum t ->
        do r <- fresh "s"
           body <- caseSum (leafCons ts) (shapeLeaves t) a (\j y -> (\(k,w) -> k (Ret w)) <$> unboxLeaf t j y)
           return (Let r t body, Var r)
      VRaw (RRaw _) -> unbox Unscalar
      _ -> unbox Unbox
  where
    unbox form = do x <- fresh "x"
                    return (form a x, Var x)

-- the value of type `t` whose leaf at position `j` is `y`
unboxLeaf :: VType -> Int -> Path -> E (K,VVal)
unboxLeaf t j y
  | Just ts <- valueAlts t, isMultiSum t, Just parts <- viewMixedSum t
  = do let (i,start) = last [(i,s) | (i,s) <- zip [0..] (leafStarts ts), s <= j]
       (k,w) <- unboxLeaf (snd (ts !! i)) (j - start) y
       case parts !! i of
         (_,VScan (SProd []),_) -> return (k, mixedInj parts i UnitV w)
         (_,_,VScan (SProd [])) -> return (k, mixedInj parts i w UnitV)
         _ -> do (p,[s,r]) <- fieldsOf fresh [scanField,rawField] w
                 return (k . p, mixedInj parts i s r)
  -- Non-unit leaves are always boxed by boxLeaf, even raw scalars.
  | VScan (SProd []) <- t = return (id, UnitV)
  | otherwise = do x <- fresh "x"
                   return (Unbox y x, Var x)

unpackK :: VVal -> [TVar] -> E (K,VVal)
unpackK v ids = do u <- fresh "e"
                   return (Unpack v ids u, Var u)

-- The fields `fs` of a constructor from the scan part `s` and the raw part `r` of its payload,
-- in source order, before binding a constructor pattern: their product if they have one sort.
joinFields :: [(Field,VType)] -> VVal -> VVal -> E (K,VVal)
joinFields fs s r
  | length fs > 1, sortOf t == Mixed
  = do let ts = zip [0::Int ..] (map snd fs)
           part side w = do let indices = map fst (partFields side ts)
                                names = map fst (partFields side fs)
                            (k,vs) <- fieldsOf fresh names w
                            return (k, M.fromList (zip indices vs))
       (p,ss) <- part Scan s
       (q,rs) <- part Raw r
       (ks,vs) <- unzip <$> sequence [joinFields [f] (M.findWithDefault UnitV i ss) (M.findWithDefault UnitV i rs) | (i,f) <- zip [0..] fs]
       return (p . q . compose ks, prodVal vs)
  | otherwise = return (id, case sortOf t of { Raw -> r; Mixed -> Pair s r; _ -> s })
  where t = prodFields fs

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
  | Nullable t <- to, not (isNull from) = addsNull from t
  | Nullable f <- from, Nullable t <- to = addsNull f t
  | VScan (SPtr a) <- from, VScan (SPtr b) <- to = addsA a b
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
       x <- fresh "x"
       y <- fresh "y"
       body <- if trusted then return (CastEv (orNull f) f (Ret v))
               else testNull f v (Unreachable Nothing f) y <*> pure (Ret (Var y))
       return (Let x f body, Var x)

-- `v : V?` at `W?`: the null is the null of W, and the V is coerced to W
mapNull :: VType -> VType -> VVal -> E (K,VVal)
mapNull f t v
  = do x <- fresh "x"
       y <- fresh "y"
       (k,w) <- coerce f t (Var y)
       (p,u) <- someValue fresh t w
       test <- testNull f v (Ret (nullValue t)) y
       return (Let x (orNull t) (test (k (p (Ret u)))), Var x)

-- The test of `v : t?` for null, with the value `y : t` in the other branch. A pair is tested
-- by its scan part, and the value is rebuilt with the untouched raw part. A raw type is not
-- tested: its scan part `𝟙?` is full.
testNull :: VType -> VVal -> VExpr -> Path -> E K
testNull t v n y
  = case t of
      VScan _ -> return (IsNull v n . (,) y)
      VRaw _ -> do (p,_,r) <- pairParts fresh (orNull t) v
                   return (p . Let y t (Ret r))
      VPair{} -> do (p,s,r) <- pairParts fresh (orNull t) v
                    z <- fresh "some"
                    return (p . IsNull s n . (,) z . Let y t (Ret (Pair (Var z) r)))

-- `v : from` at the type `to`, which differs from `from` in the types under pointers and in
-- `?`s that it adds or keeps (`Build.castTo`): a pointer by `[let-cast]`
castV :: VType -> VType -> VVal -> E (K,VVal)
castV from to v
  | VScan (SPtr _) <- from, VScan (SPtr b) <- to
  = do y <- case v of
              Var z -> return (child z SCast)
              _ -> fresh "c"
       return (LetCast v b y, Var y)
  | otherwise
  = do x <- fresh "c"
       e <- castE from to (Ret v)
       return (Let x to e, Var x)

-- `e : from` at the type `to` (`castV`)
castE :: VType -> VType -> VExpr -> E VExpr
castE from to e
  = do r <- fresh "c"
       case castTo from to r (Just . Ret) of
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
  | Nullable f <- from, not (isNull to)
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
      (VScan (SPtr a), VScan (SPtr b)) -> isJust (funPair a b) && not (addsNull from to)
      _ -> False

isNull :: VType -> Bool
isNull t = case t of
             Nullable _ -> True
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
  = if always && yields from0 then yielded from0 e (yieldedWith fresh to . Var) else tested from0 to0 to e
  | alphaEq from to = return e
  | Just to0 <- unToken to, Nothing <- unToken from
  = do (kt,k) <- takeToken
       kt <$> coerceTo from to0 e (\v -> retToken fresh to0 v k)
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
data Test = Test{ testVar :: Path, testType :: VType, testYielding :: Path -> E VExpr, testValue :: Path -> E VExpr }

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
         testNull (unNull to0) (Var r0) (Unreachable Nothing (testType test)) (testVar test) <*> testValue test k
  | otherwise = failE ("a test for a yield of a result without a token: " ++ ppr to)

-- `e : u ⊗ World` tested for a yield, whose branch that does not yield is `value`, given the
-- value and the new token
testOn :: VType -> VExpr -> Test -> (Path -> Path -> E VExpr) -> E VExpr
testOn u e test value
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       Let r (withToken u) e . bindToken u r r0 k <$> yieldingCase (Var k) (testYielding test) (value r0)

-- `e : u ⊗ World`, which always yields, continued by the yielding branch `m` of a test for a
-- yield (`exceptional`, as in `yieldingCase`), given its token; its value, the dummy, is unused
yielded :: VType -> VExpr -> (Path -> E VExpr) -> E VExpr
yielded u e m
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       Let r (withToken u) e . bindToken u r r0 k . Exceptional <$> m k

-- Whether a result may be the dummy of a yield: `V?`, or `V? ⊗ World` (see "Effect yields" in
-- `Lidar.Syntax`).
yields :: VType -> Bool
yields t
  = case maybe t id (unToken t) of
      Nullable _ -> True
      _ -> False

-- The dummy of a yield with the token `k` at the type `W`, the result of a token-threaded
-- function: `ret (null, k) : V? ⊗ World`. Where `W` is `V ⊗ World`, the function cannot yield
-- by its type, so a yield there is `unreachable`.
yieldedWith :: Monad m => (String -> m Path) -> VType -> VVal -> m VExpr
yieldedWith fresh w k
  | Just u <- unToken w, yields u = retToken fresh u (nullValue (unNull u)) k
  | otherwise = return (Unreachable Nothing w)

-- Koka's test for a yield on the token `k`: the external `yielding`, whose result selects the
-- yielding branch `m3` (`exceptional`, as fip functions are only fip if no effect yields) or the
-- other branch `m2`, each given the new token
yieldingCase :: VVal -> (Path -> E VExpr) -> (Path -> E VExpr) -> E VExpr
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
       return (Let p (withToken tbool) (Call (toLidar nameYielding) [] [k])
                 (bindToken tbool p b k' (CaseV (Var b) [alt 0 nameFalse e2, alt 1 nameTrue (Exceptional e3)])))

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
       y <- fresh "y"
       let from' = notNull from
       body <- case unToken from of
                 Just u -> do r0 <- fresh "r"
                              k <- fresh "k"
                              ret <- retToken fresh (unNull u) (Var y) (Var k)
                              test <- testNull (unNull u) (Var r0) (Unreachable Nothing from') y
                              return (bindToken u r r0 k (test ret))
                 Nothing -> testNull from' (Var r) (Unreachable Nothing from') y <*> pure (Ret (Var y))
       coerceExpr from' to (Let r from e body)

-- `e : from`, which is not the dummy, at `to`, given the tail `ret` of a value
coerceTo :: VType -> VType -> VExpr -> (VVal -> E VExpr) -> E VExpr
coerceTo from to e ret
  = do r <- fresh "r"
       (k,v) <- coerce from to (Var r)
       Let r from e . k <$> ret v

-- `e : from₀ ⊗ World` at `to₀ ⊗ World` (`to`), tested for a yield if `from₀` may be the dummy
tested :: VType -> VType -> VType -> VExpr -> E VExpr
tested from0 to0 to e
  = do r <- fresh "r"
       r0 <- fresh "r"
       k <- fresh "k"
       (k1,w) <- extract from0 r0 to
       (k2,v) <- coerce (unNull from0) to0 w
       let value t = k1 . k2 <$> retToken fresh to0 v (Var t)
       test <- if yields from0
                 then yieldingCase (Var k) (yieldedWith fresh to . Var) value
                 else value k
       return (Let r (withToken from0) e (bindToken from0 r r0 k test))

-- the value of `r : u` after a test for a yield, extracted if `u` is `V?` (in an expression of
-- type `full`)
extract :: VType -> Path -> VType -> E (K,VVal)
extract u r full
  = case u of
      Nullable t -> do y <- fresh "y"
                       test <- testNull t (Var r) (Unreachable Nothing full) y
                       return (test, Var y)
      _ -> return (id, Var r)

instPoly :: [TVar] -> AType -> Sub -> VVal -> VType -> E (K,VVal)
instPoly tvs a sub v to
  = coerce (VScan (SPtr (subst sub a))) to (TyApp v [M.findWithDefault atAny tv sub | tv <- tvs])

-- A function `v` with the parameters `ps` as one with the parameters `qs`. The token of the
-- wrapper is that of `v`; without one, the result of `v` gets the token of the wrapper, or
-- the call of `v` is a `[total]` region (`region`).
wrapFun :: [TVar] -> [TVar] -> [(Mode,VType)] -> VType -> [(Mode,VType)] -> VType -> VVal -> E (K,VVal)
wrapFun tvs itvs ps r qs s v
  = do ys <- mapM (const (fresh "w")) qs
       let (qs0,qk) = tokenParam qs
           (ps0,pk) = tokenParam ps
           token = if qk then Just (last ys) else Nothing
       (ks,args) <- unzip <$> mapM (\((_,q),(_,p),y) -> coerceInst q p (Var y)) (zip3 qs0 ps0 ys)
       body <- funBody token $ withResult s $ (if pk then region else id) $
               do (kt,targs) <- takeTokenIf pk
                  call <- applyFun (AFun ps r) (tapp v (map AVar itvs)) (args ++ targs)
                  expect <- result
                  compose ks . kt <$> coerceExpr r expect call
       let lam  = Lam [(y,m,q) | (y,(m,q)) <- zip ys qs] s body
       genVal (VScan (SPtr (forallA tvs (AFun qs s)))) lam

-- Immediately applied coercion adapters need no closure, unless the adapter is a `[total]`
-- region where a token is in scope (`regionAllowed`). Bind arguments outside
-- the lambda's scope first, so its parameters cannot capture names in later arguments.
-- A top-level function is called directly rather than through its static closure. Any
-- other function value of type `a` is bound first, so that the closure that `[app]`
-- consumes is a child of a variable, which can be duplicated (`[dup]` is on pointers).
applyFun :: AType -> VVal -> [VVal] -> E VExpr
applyFun a f@(Ptr _ (Lam ps _ body)) args
  = do free <- regionAllowed
       if not free && hasRegion body then applyClosure a f args else inlineFun ps body args
applyFun a fv args
  | Just (f,tys) <- knownFun fv []
  = return (Call f tys args)
  | otherwise
  = applyClosure a fv args

inlineFun :: [(Path,Mode,VType)] -> VExpr -> [VVal] -> E VExpr
inlineFun ps body args
  = do xs <- mapM (const (fresh "arg")) args
       let bind (x,t,v) = Let x t (Ret v)
           actuals = [(x,t,v) | (x,(_,_,t),v) <- zip3 xs ps args]
           formals = [(p,t,Var x) | ((p,_,t),x) <- zip ps xs]
       return (compose (map bind actuals ++ map bind formals) body)

applyClosure :: AType -> VVal -> [VVal] -> E VExpr
applyClosure a fv args
  = do s <- fresh "f"
       let g = child s SDeref
       return (Let s (VScan (SPtr a)) (Ret fv) (Deref (Var s) g (App g args)))
