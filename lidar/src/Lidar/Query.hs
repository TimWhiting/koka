-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- Type inference and typing-context queries shared by typed IR consumers.
-- Keep inference in sync with the typing rules in Syntax.
module Lidar.Query( Gamma, noJoins, bindAll, bindParams, borrowedVars, checkE, inferE, inferA, inferV, globType, signature
                          , inferVar, inferAVar, altTypes, altTypesV, sortedTy, checkVType, destructGamma, copyCreditGamma, reuseCredit, reuseBoxGamma, reuseDef, allocCreditGamma, lockGamma, uniqueGamma
                          , lamGamma, tokenTy, litType
                          ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad( zipWithM_, unless, when, forM_ )
import Lidar.Name
import Prettyprinter( Pretty )
import Lidar.Syntax
import Lidar.Build( isSmallInt, constPrim )
import Lidar.Traversal( bindersE, boxTag, child, destructAOf, destructVOf, dsAlts, dsScrut, fvA, fvE, fvV, holes
                      , joinCaptures, joinRecCaptures, within, isSplitStep, root, bindAt, bindTys, paramTys, bindVal
                      , contentsOf, paramPaths, rawVars, nameHole )
import Lidar.Types
import Lidar.Pretty( ppr )
import Lidar.Env( Env(..), Q, funSig, dataBody, lazySides, openFields, boxContents, reuseSize, noHeapCredit )

type Gamma = M.Map Path Ty

-- J: the join points that can be jumped to (the variables they capture, including those of
-- the join points they jump to, their parameter modes and types and their result type)
newtype Joins = Joins{ jsPoints :: M.Map Name (S.Set Path,[TVar],[(Mode,VType)],VType) }

noJoins :: Joins
noJoins = Joins M.empty

-- A jump cannot drop a temporary after lending it to a join point. Only
-- structural values can be borrowed directly (see also CheckLinear).
borrowedVars :: VVal -> Q [Path]
borrowedVars (VVal s r) = (++ rawVars r) <$> scan s
  where
    scan v = case v of
      SVar x -> return [x]
      SLit _ -> return []
      SUnit -> return []
      TyApp w _ -> scan w
      SInj _ _ w -> scan w
      STuple vs -> concat <$> mapM scan vs
      Pack _ _ w -> scan w
      Some w -> scan w
      Null _ -> return []
      Up w -> scan w
      _ -> Left ("borrowed use of a value that is not structural: " ++ show (VVal v RUnit))

bindAll :: [(Path,Ty)] -> Gamma -> Gamma
bindAll bs g = foldr (uncurry M.insert) g bs

-- bind the parameters of a function, closure or join point
bindParams :: [(Bind,Mode,VType)] -> Gamma -> Gamma
bindParams ps = bindAll (paramTys ps)

-- the type of a value of one sort as that of a variable (the inverse of `varType`)
sortedTy :: VType -> Q Ty
sortedTy t@(VType s r)
  | RProd [] <- r = return (S s)
  | rawOnly t = return (R r)
  | otherwise = Left ("a pair where a value of one sort is expected: " ++ ppr t)

expect :: (Types t, Pretty t) => t -> t -> Q ()
expect t1 t2 = unless (alphaEq t1 t2) (Left ("type mismatch:\n  expected: " ++ ppr t1 ++ "\n  actual  : " ++ ppr t2))

-- jumps are only allowed in tail position: the joins are not visible in a let-bound
-- expression, a lambda or a generalization
checkE :: Env -> Gamma -> Joins -> VExpr -> VType -> Q ()
checkE env g js e t = do mapM_ checkTy (M.elems g)
                         checkVType t
                         case e of
                           Ret v -> checkV env g v t
                           _ -> inferE env g js e >>= expectV env t

inferE :: Env -> Gamma -> Joins -> VExpr -> Q VType
inferE env g js e = do mapM_ checkTy (M.elems g)
                       inferExpr env g js e

-- Forgetting a description, its tag, its contents, or that a credit is full or a context nonempty
-- is allowed; inventing any is not. A cell can be used as a smaller one.
expectV :: Env -> VType -> VType -> Q ()
expectV _ expected actual
  = expect expected (forgetV expected actual)
  where
    forgetV (VType s _) (VType u r) = VType (forget s u) r
    forget (SReuse f _ p) (SReuse g n q) = SReuse (if f == MaybeEmpty then f else g) n (forgetDesc p q)
    forget (SContext f _ _) (SContext g a b) = SContext (if f == MaybeEmpty then f else g) a b
    forget (SCell m _) (SCell n a) | m <= n = SCell m a
    forget (SOrNull a) (SOrNull b) = SOrNull (forget a b)
    forget (SProd fs) (SProd gs) | length fs == length gs = SProd (zipWith (\(f,t) (_,u) -> (f,forget t u)) fs gs)
    forget (SSum ts) (SSum us) | length ts == length us = SSum (zipWith (\(c,t) (_,u) -> (c,forget t u)) ts us)
    forget (SExists as a) (SExists bs b) | length as == length bs
      = SExists as (forget a (inst bs (map AVar as) b))
    forget _ t = t
    forgetDesc p q = case (p,q) of
                       (Just (Contents k v _), Just (Contents l w s)) -> Just (Contents (k >> l) (v >> w) s)
                       (Just _, _) -> q
                       (Nothing, _) -> Nothing

-- Forget only credits and contexts carried by a value, not contracts behind a pointer.
mapCredits :: (Fill -> Fill) -> (Maybe Contents -> Maybe Contents) -> VType -> VType
mapCredits f g = mapScan go
  where
    go t = case t of
      SReuse fl n p -> SReuse (f fl) n (g p)
      SContext fl a b -> SContext (f fl) a b
      SOrNull b -> SOrNull (go b)
      SProd fs -> SProd [(l,go s) | (l,s) <- fs]
      SSum ts -> SSum [(c,go s) | (c,s) <- ts]
      SExists vs b -> SExists vs (go b)
      _ -> t

-- the descriptions of the credits carried by a value
descriptions :: VType -> [Contents]
descriptions = go . scanPart
  where
    go t = case t of
      SReuse _ _ p -> maybe [] pure p
      SProd fs -> concatMap (go . snd) fs
      SSum ts -> concatMap (go . snd) ts
      SExists _ b -> go b
      _ -> []

inferExpr :: Env -> Gamma -> Joins -> VExpr -> Q VType
inferExpr env g js expr
  | Just ds <- destructAOf expr
  = do t <- inferVar g (dsScrut ds)
       inferDestruct env g js expr t (dsAlts ds)
  | Just (v,alts) <- destructVOf expr
  = do t <- inferV env g v >>= sortedTy
       inferDestruct env g js expr t alts
inferExpr env g js expr
  = case expr of
      Ret v -> inferV env g v
      Let x t e1 e2 -> do checkE env g noJoins e1 t
                          inferE env (bindAll (bindTys x t) g) js e2
      LetGlob x y tys e -> do t <- globType env y tys
                              inferE env (bindAll (bindTys x t) g) js e
      Unreachable _ t -> return t
      Call f tys vs -> do (ps,r) <- funSig env f tys
                          checkArgs env g ps vs
                          return r
      App f vs -> do ft <- inferAVar g f
                     case ft of
                       AFun ps r -> do checkArgs env g (map snd ps) vs
                                       return r
                       _ -> Left ("applying a non-function: " ++ ppr ft)
      CaseLit v alts def -> do vt <- inferV env g (VVal SUnit v)
                               case vt of
                                 VType (SProd []) (RRaw _) -> return ()
                                 _ -> Left ("a case on literals of a type that is not raw: " ++ ppr vt)
                               mapM_ (\(l,_) -> checkLit l >> expect vt (litType l)) alts
                               branches env (inferE env g js def : [inferE env g js e | (_,e) <- alts])
      Drop x e -> do t <- inferVar g x
                     case t of
                       S (SContext _ _ _) -> return ()
                       A _ -> return ()
                       _ -> Left ("drop of an unboxed value: " ++ ppr t)
                     inferE env g js e
      Free r e -> do t <- inferV env g (VVal (SVar r) RUnit)
                     case t of
                       VType (SReuse _ _ _) (RProd []) -> inferE env g js e
                       _ -> Left ("free of a non-credit: " ++ ppr t)
      Dup n x e -> do unless (n > 0) (Left "dup count must be positive")
                      inferVar g x >>= checkDupType
                      inferE env g js e
      IfUnique x e1 e2 -> do t <- inferVar g x
                             case t of
                               S (SCell _ _) -> return ()
                               _ -> () <$ (inferAVar g x >>= boxContents >>= reuseSize)
                             branches env [inferE env (uniqueGamma g x) js e1, inferE env g js e2]
      -- the credit is full in the first branch and empty in the second
      IfFull r e1 e2 -> do t <- inferV env g (VVal (SVar r) RUnit)
                           case t of
                             VType (SReuse _ n p) (RProd []) -> branches env [inferE env (M.insert r (S (SReuse Full n p)) g) js e1, inferE env (M.delete r g) js e2]
                             _ -> Left ("test of a non-credit: " ++ ppr t)
      Destruct v e -> do g' <- destructGamma g v
                         inferE env g' js e
      CopyCredit z r e -> do g' <- copyCreditGamma g z r
                             inferE env g' js e
      ReuseBox t r e -> do g' <- reuseBoxGamma g t r
                           inferE env g' js e
      AllocCredit z r e -> do g' <- allocCreditGamma g z r
                              inferE env g' js e
      Lock z e -> do g' <- lockGamma g z
                     inferE env g' js e
      Join j tvs ps e1 e2
                          -> do let xs = paramPaths ps
                                unless (S.disjoint (fvE e1 `S.difference` S.fromList xs) (S.fromList (bindersE e2)))
                                  (Left ("join point " ++ show j ++ " captures a variable that is bound again in its scope"))
                                joinDescriptions j ps
                                t <- inferE env (bindParams ps g) js e1
                                unbound tvs (ftv t ++ ftvCtx g e1)
                                let caps = joinCaptures (\k -> maybe S.empty (\(cs,_,_,_) -> cs) (M.lookup k (jsPoints js))) xs e1
                                    points = M.insert j (caps,tvs,[(m,p) | (_,m,p) <- ps],t) (jsPoints js)
                                checkVType t
                                -- The two exits may forget different refinements of their result.
                                let checkExit = case e2 of
                                                  Ret v -> expectVal env v
                                                  _ -> expectV env
                                    result u | Right () <- checkExit t u = return t
                                             | Right () <- expectV env u t = return u
                                             | otherwise = branches env [return t, return u]
                                inferE env g js{ jsPoints = points } e2 >>= result
      -- only the group is in scope in its bodies (their captures are borrowed, see `CheckLinear`)
      JoinRec t ds e
        -> do let xss = [paramPaths ps | JoinDef _ _ ps _ <- ds]
                  caps = joinRecCaptures ds
              unless (S.disjoint caps (S.fromList (bindersE e)) && not (any (\y -> any (y `within`) (concat xss)) caps))
                (Left ("recursive join points " ++ show (map joinName ds) ++ " capture a variable that is bound again in their scope"))
              forM_ ds $ \(JoinDef j tvs ps e1) -> joinDescriptions j ps >> unbound tvs (ftv t ++ ftvCtx g e1)
              let group = M.fromList [(j,(caps,tvs,[(m,p) | (_,m,p) <- ps],t)) | JoinDef j tvs ps _ <- ds]
              forM_ ds $ \(JoinDef _ _ ps e1) -> checkE env (bindParams ps g) js{ jsPoints = group } e1 t
              t <$ checkE env g js{ jsPoints = M.union group (jsPoints js) } e t
      -- the captured variables must still be in scope (`[destruct]` and `[lock]` split a box into its children)
      Jump j ts vs -> case M.lookup j (jsPoints js) of
                     Just (caps,tvs,ps,t) -> do forM_ (S.toList caps) $ \x ->
                                                  unless (M.member x g) (Left ("jump to " ++ show j ++ ", which captures " ++ show x ++ ", out of its scope"))
                                                unless (length ts == length tvs) (Left ("jump to " ++ show j ++ " with " ++ show (length ts) ++ " type arguments"))
                                                checkArgs env g (map (inst tvs ts . snd) ps) vs
                                                mapM_ borrowedVars [v | ((Borrowed,_),v) <- zip ps vs]
                                                return t
                     Nothing -> Left ("jump to " ++ show j ++ " outside of its scope or not in tail position")
      Plug c v -> do t <- inferV env g (VVal c RUnit)
                     case t of
                       VType (SContext _ a b) (RProd []) -> checkV env g (VVal v RUnit) (VType (SPtr b) (RProd [])) >> return (VType (SPtr a) (RProd []))
                       _ -> Left ("plugging a non-context: " ++ ppr t)
      Append c d -> do tc <- inferV env g (VVal c RUnit)
                       td <- inferV env g (VVal d RUnit)
                       case (tc,td) of
                         (VType (SContext f a b) (RProd []), VType (SContext f' b' c') (RProd [])) | alphaEq b b' -> return (VType (SContext (if f == Full then f else f') a c') (RProd []))
                         _ -> Left ("appending " ++ ppr td ++ " to " ++ ppr tc)
      CastEv u t e -> do checkVType u
                         checkVType t
                         checkE env g noJoins e u
                         unless (castEvTypes u t) (Left ("cast-ev of an expression of type " ++ ppr u ++ " to " ++ ppr t))
                         return t
      Total k e -> do case [x | (x,t) <- M.toList g, tokenTy t] of
                        x : _ -> Left ("total region where the token " ++ show x ++ " is in scope")
                        [] -> return ()
                      t <- inferE env (M.insert k (S SWorld) g) noJoins e
                      maybe (Left ("total region whose body has the type " ++ ppr t ++ " without a token")) return (unToken t)
      Exceptional e -> inferE env g noJoins e
      CtxCopy c -> do t <- inferV env g (VVal c RUnit)
                      case t of
                        VType (SContext _ _ _) (RProd []) -> return t
                        _ -> Left ("unsharing a non-context: " ++ ppr t)
      Memoize c d k v -> do tc <- inferV env g (VVal c RUnit)
                            (a,size) <- case tc of
                                          VType (SCell n a) (RProd []) -> return (a,Just n)
                                          VType (SPtr a) (RProd []) -> return (a,Nothing)   -- `[memoize-ptr]`
                                          _ -> Left ("memoizing into a non-cell: " ++ ppr tc)
                            (l,ss) <- lazySides env a
                            s <- case lookup k (case d of Whnf -> ss; Delay -> l) of
                                   Just (ABox s) -> return s
                                   _ -> Left ("memoizing alternative " ++ show k ++ " of " ++ ppr (A a) ++ ", which is not a box on its side")
                            checkV env g v s
                            noHeapCredit s
                            m <- reuseSize s
                            forM_ size (\n -> unless (m <= n) (Left ("memoizing " ++ show m ++ " bytes in a cell of " ++ show n ++ " bytes")))
                            return (VType (SPtr a) (RProd []))
      Gen tvs e -> do unbound tvs (ftvCtx g e)
                      t <- inferE env (M.filter (not . tokenTy) g) noJoins e
                      case t of
                        VType (SPtr a) (RProd []) -> return (VType (SPtr (AForall tvs a)) (RProd []))
                        _ -> Left ("generalization of a non-pointer: " ++ ppr t)
      _ -> Left "unexpected destructuring form"

-- the descriptions in the parameters of a join point do not name its parameters
joinDescriptions :: Name -> [(Bind,Mode,VType)] -> Q ()
joinDescriptions j ps
  = unless (S.disjoint (S.fromList (paramPaths ps)) (S.fromList [root n | (_,_,p) <- ps, Contents _ v _ <- descriptions p, Path n _ <- S.toList (foldMap fvV v)]))
      (Left ("a description in the parameters of join point " ++ show j ++ " names a parameter"))

-- Descriptions are local to a definition: the parameters and results of functions and
-- closures carry none, as their names would denote values of another scope.
signature :: [VType] -> VType -> Q ()
signature ps r
  = unless (null (concatMap descriptions (r : ps))) (Left "a description in the signature of a function or closure")

-- The two scrutinee categories share branch checking and existential escape checks.
inferDestruct :: Env -> Gamma -> Joins -> VExpr -> Ty -> [([Path],VExpr)] -> Q VType
inferDestruct env g js expr t alts
  = do tss <- altTypes env t expr
       unless (length alts == length tss) (Left "wrong number of alternatives")
       r <- branches env [inferE env (bindAll (zip xs ts) g) js e | ((xs,e),ts) <- zip alts tss]
       case expr of
         Unpack _ tvs x e -> unbound tvs (ftv r ++ ftvCtx (M.delete x g) e)
         _ -> return ()
       return r

-- type variables bound by `gen` and `unpack` must not occur free in the context (or the result)
unbound :: [TVar] -> [TVar] -> Q ()
unbound tvs free
  = case filter (`elem` free) tvs of
      []    -> return ()
      (v:_) -> Left ("bound type variable escapes: " ++ ppr (AVar v))

-- the free type variables of the types of the free variables of an expression
ftvCtx :: Gamma -> VExpr -> [TVar]
ftvCtx g e = concat [ftv t | x <- S.toList (fvE e), Just t <- [M.lookup x g]]

-- the types of the binders of each alternative of a destructuring form, given the type of its
-- scrutinee: a boxed variable, or a value of one sort (`sortedTy`)
altTypes :: Env -> Ty -> VExpr -> Q [[Ty]]
altTypes env t expr
  = case (expr,t) of
      (Proj _ i _ _, _) | Just fs <- varType t >>= viewProd, 0 <= i, i < length fs -> (\u -> [[u]]) <$> sortedTy (snd (fs !! i))
      (CaseV _ alts, _) | Just ts <- varType t >>= viewSum -> do
        let indices = [i | (i,_,_) <- alts]
        unless (S.fromList indices == S.fromList [0 .. length ts - 1] && length indices == length ts)
          (Left "invalid value case indices")
        mapM (\i -> (:[]) <$> sortedTy (snd (ts !! i))) indices
      (SplitA _ k _ _, A a@(ASum ts)) -> do
        checkShape a
        let (ls,rs) = span ((< k) . fst) ts
        unless (not (null ls) && not (null rs)) (Left "invalid boxed sum partition")
        return [[A (ASum ls)], [A (ASum rs)]]
      (IfWhnf{}, A (ALazy l a)) -> return [[A a], [A l]]
      (CaseA _ alts def, A a@(ASum ts)) -> do
        checkShape a
        let indices = [i | (i,_,_) <- alts]
            rest = [(i,t) | (i,t) <- ts, i `notElem` indices]
        unless (all (`elem` map fst ts) indices && S.size (S.fromList indices) == length indices)
          (Left "invalid boxed case indices")
        unless (maybe (null rest) (const (not (null rest))) def)
          (Left "incomplete boxed case")
        return ([[A t] | i <- indices, Just t <- [lookup i ts]] ++ maybe [] (const [[A (ASum rest)]]) def)
      (Deref{}, S (SPtr a)) -> return [[A a]]
      (Part _ _ _ u _ _, S (SPtr _)) -> checkTy (S u) >> return [[S u]]
      (LetCast _ b _ _, S a) | isPtr (VType a (RProd [])) -> checkTy (S (SPtr b)) >> return [[S (SPtr b)]]
      (Unfold{}, A a) -> do b <- dataBody env a
                            return [[A b]]
      (Unbox{}, A (ABox s)) -> return [parts s]
      (Unscalar{}, A (AScalar r)) -> return [[R (RRaw r)]]
      (IsNull{}, S (SOrNull s)) -> return [[], [S s]]
      (Unpack _ tvs _ _, S (SExists bs s)) | length bs == length tvs -> return [[S (inst bs (map AVar tvs) s)]]
      (CaseOpen _ alts _, A a) -> do fss <- mapM (\(c,_,_) -> openFields env c a) alts
                                     return (map (concatMap parts) fss ++ [[]])
      _ -> Left ("cannot destructure a value of type " ++ ppr t)
  where
    parts u = [S (scanPart u), R (rawPart u)]

-- `altTypes` for a value scrutinee of type t
altTypesV :: Env -> VType -> VExpr -> Q [[Ty]]
altTypesV env t expr = sortedTy t >>= \u -> altTypes env u expr

-- the one-hole values `K` of `[ctx]`: the hole occurs once, in a field of a block that `K`
-- allocates, or `K` is the hole itself (the empty context)
isCtxValue :: VVal -> Bool
isCtxValue k@(VVal s RUnit) = holes k == 1 && (s == Hole || path s)
  where
    path (Ptr _ a) = block a
    path _ = False
    block a = case a of
      Fold _ b -> block b
      InjA _ _ b -> block b
      InjLazy _ _ b -> block b
      Box (VVal w _) -> field w
      BoxAt _ (VVal w _) -> field w
      _ -> False
    field Hole = True
    field (STuple ws) = any field ws
    field w = path w
isCtxValue _ = False

-- the context of the body `e` of a lambda with parameters `ps`: its captures, which hold no
-- token, and its parameters (`[lam]`)
lamGamma :: [(Bind,Mode,VType)] -> VExpr -> Gamma -> Gamma
lamGamma ps e g = bindParams ps (M.filter (not . tokenTy) (M.delete nameHole (M.restrictKeys g (fvE e))))

-- a type that holds a token
tokenTy :: Ty -> Bool
tokenTy t = case t of
              S s -> holdsToken (VType s (RProd []))
              R _ -> False
              A _ -> False

-- The context of the body of `[destruct]`: the contents `z.scan` of the box must have
-- been read, and the box `z` splits into them and the credit `z.credit` of its block, whose
-- tag follows from the path of the box.
destructGamma :: Gamma -> Path -> Q Gamma
destructGamma g z
  = do s <- inferAVar g z >>= boxContents
       n <- reuseSize s
       contentsRead g z s
       return (M.insert (child z SCredit) (S (SReuse Full n (Just (describe z s)))) (M.delete z g))

-- the contents of a box z have been read (`[unbox]`)
contentsRead :: Gamma -> Path -> VType -> Q ()
contentsRead g z s
  = case M.lookup (child z SScan) g of
      Just (S s') | alphaEq (S (scanPart s)) (S s') -> return ()
      _ -> Left ("taking the block of " ++ show z ++ " whose contents are not read")

-- the description of the block of a box z with contents of type s: `tag(z); ⟨z.scan | z.raw⟩ : s`
describe :: Path -> VType -> Contents
describe z s = Contents (Just (boxTag z)) (Just (bindVal (contentsOf z) s)) s

-- The context of the body of `[copy-credit]`: the binder is a credit with the description of the
-- block of `z`, a new root.
copyCreditGamma :: Gamma -> Path -> Path -> Q Gamma
copyCreditGamma g z r
  = do s <- inferAVar g z >>= boxContents
       n <- reuseSize s
       return (M.insert r (S (SReuse Full n (Just (describe z s)))) g)

-- The type of the credit that `reuse x` binds: one that may be empty, with the description of
-- the block of x.
reuseCredit :: Gamma -> Path -> Q VType
reuseCredit g x
  = do s <- inferAVar g x >>= boxContents
       n <- reuseSize s
       return (VType (SReuse MaybeEmpty n (Just (describe x s))) (RProd []))

-- The context of the body of `[reuse]`: that of `[destruct]`, with the credit `r` that may be
-- empty in place of `t.credit`.
reuseBoxGamma :: Gamma -> Path -> Path -> Q Gamma
reuseBoxGamma g t r
  = do g' <- destructGamma g t
       c <- reuseCredit g t
       return (M.insert r (S (scanPart c)) (M.delete (child t SCredit) g'))

-- The definition of `let r = reuse t in e`, with the dup of the contents in the shared branch:
--
--   let r : ◇n[..] = if-unique t then (let @ t.credit = t in ret t.credit)
--                    else (dup t.contents; drop t; ret no-reuse n [..]) in e
reuseDef :: Gamma -> Path -> Path -> VExpr -> Q VExpr
reuseDef g t r e
  = do _ <- reuseBoxGamma g t r
       c <- reuseCredit g t
       case c of
         VType (SReuse _ n desc) (RProd []) -> do let shared = Dup 1 (child t SScan) (Drop t (Ret (VVal (NoReuse n desc) RUnit)))
                                                  return (Let (bindAt c r) c (IfUnique t (Destruct t (Ret (VVal (SVar (child t SCredit)) RUnit))) shared) e)
         _ -> Left ("reuse of a box without a block: " ++ show t)

-- The context of the body of `[alloc-credit]`: the binder is a credit with the tag of `z` and unknown
-- contents, a new root.
allocCreditGamma :: Gamma -> Path -> Path -> Q Gamma
allocCreditGamma g z r
  = do s <- inferAVar g z >>= boxContents
       n <- reuseSize s
       return (M.insert r (S (SReuse Full n (Just (Contents (Just (boxTag z)) Nothing s)))) g)

-- The context of the body of `[lock]`: as for `[destruct]`, the contents `z.scan` of the
-- box must have been read, and the box splits into them and the cell `z.credit` of its
-- block. The box is a thunk of a value `y` of a lazy type, also after `[split-a]`.
lockGamma :: Gamma -> Path -> Q Gamma
lockGamma g z
  = do s <- inferAVar g z >>= boxContents
       t <- case z of
              Path r ss | (SInjA _ _ : splits) <- reverse ss, (SDelay : SFold : rest) <- dropWhile isSplitStep splits
                -> inferAVar g (Path r (reverse rest))
              _ -> Left ("locking " ++ show z ++ ", which is not a thunk of a lazy value")
       n <- reuseSize s
       contentsRead g z s
       return (M.insert (child z SCredit) (S (SCell n t)) (M.delete z g))

-- The context of the first branch of `[if-unique]`: a unique cell is a full credit.
uniqueGamma :: Gamma -> Path -> Gamma
uniqueGamma g x
  = case M.lookup x g of
      Just (S (SCell n _)) -> M.insert x (S (SReuse Full n Nothing)) g
      _ -> g

branches :: Env -> [Q VType] -> Q VType
branches _ cs = do ts <- sequence cs
                   case ts of
                     []     -> Left "case without branches"
                     (t:rest)
                       | all (alphaEq t) rest -> return t
                       | all (alphaEq (uncontent t) . uncontent) rest -> return (uncontent t)
                       | all (alphaEq (undescribe t) . undescribe) rest -> return (undescribe t)
                       | all (alphaEq (weaken t) . weaken) rest -> return (weaken t)
                       | otherwise -> do mapM_ (expect (erase t) . erase) rest
                                         return (erase t)
  where
    -- disagreeing branches forget the contents or the descriptions of credits, or that credits
    -- and contexts are full or nonempty, or both
    uncontent = mapCredits id (fmap (\(Contents k _ s) -> Contents k Nothing s))
    undescribe = mapCredits id (const Nothing)
    weaken = mapCredits (const MaybeEmpty) id
    erase = mapCredits (const MaybeEmpty) (const Nothing)

checkArgs :: Env -> Gamma -> [VType] -> [VVal] -> Q ()
checkArgs env g ps vs
  | length ps == length vs = zipWithM_ (\p v -> checkV env g v p) ps vs
  | otherwise = Left ("expecting " ++ show (length ps) ++ " arguments but got " ++ show (length vs))

litType :: RLit -> VType
litType lit
  = case lit of
      LitInt t _    -> rawV (RRaw (RInt t))
      LitChar _     -> vtChar
      LitFloat _    -> vtFloat
      LitFloat32 _  -> rawV (RRaw RFloat32)

-- an integer literal is in the range of its form (`isSmallInt`, `intRange`)
checkLit :: RLit -> Q ()
checkLit lit
  = case lit of
      LitInt t n -> let (lo,hi) = intRange t in unless (lo <= n && n <= hi) bad
      _ -> return ()
  where
    bad = Left ("literal out of the range of its form: " ++ show lit)

-- `type(c)`; a big integer is not small (`intLit` builds it)
constantType :: Constant -> Q AType
constantType c
  = case c of
      ConstInt n | isSmallInt n -> Left ("a small integer as a constant: " ++ show n)
      _ -> return (APrim (constPrim c))

checkA :: Env -> Gamma -> AVal -> AType -> Q ()
checkA env g val t = inferA env g val >>= expect t

checkV :: Env -> Gamma -> VVal -> VType -> Q ()
checkV env g val t = do checkVType t
                        inferV env g val >>= expectVal env val t

expectVal :: Env -> VVal -> VType -> VType -> Q ()
-- An empty credit satisfies every description.
expectVal _ (VVal (NoReuse n _) RUnit) (VType (SReuse MaybeEmpty m _) (RProd [])) _ | n == m = return ()
expectVal env _ t u = expectV env t u

-- `checkTy` of an unboxed type: of its scan part, as a raw part has no descriptions or `?`
checkVType :: VType -> Q ()
checkVType t = checkTy (S (scanPart t))

-- the checks of a type at the top: its descriptions, and where it has `?`
checkTy :: Ty -> Q ()
checkTy ty
  = do checkReuseTy ty
       unless (wellNull ty) (Left ("ill-formed nullable type: " ++ ppr ty))

-- Descriptions are checked for layout, but never used as owned values. Their names need not be in
-- scope: the type of a description is part of it.
checkReuseTy :: Ty -> Q ()
checkReuseTy ty = case ty of
  -- raw types carry neither credits nor pointers
  S t -> checkS t
  R _ -> return ()
  A a -> case a of
    ABox t -> inner t
    AScalar _ -> return ()
    ASum ts -> mapM_ (checkReuseTy . A . snd) ts
    AFun ps r -> mapM_ (checkReuseTy . S . scanPart) (map snd ps ++ [r])
    AForall _ b -> checkReuseTy (A b)
    ALam _ b -> checkReuseTy (A b)
    ALazy l b -> do checkLazy a
                    checkReuseTy (A l) >> checkReuseTy (A b)
    ACon _ ts -> mapM_ (checkReuseTy . A) ts
    AApp _ ts -> mapM_ (checkReuseTy . A) ts
    AVar _ -> return ()
    AUnit -> return ()
    AAny -> return ()
    APrim _ -> return ()
  where
    checkS t = case t of
      SReuse _ n p -> do when (n < 0) (Left "negative reuse size")
                         case p of
                           Nothing -> return ()
                           Just (Contents k v s) -> do when (maybe False (< 0) k) (Left "reuse contents with an invalid tag")
                                                       mapM_ structural v
                                                       noHeapCredit s
                                                       m <- reuseSize s
                                                       unless (n == m) (Left "reuse contents do not match the block size")
      SPtr a -> checkReuseTy (A a)
      SProd fs -> mapM_ (innerS . snd) fs
      SSum ts -> mapM_ (innerS . snd) ts
      SExists _ b -> innerS b
      SContext _ a b -> checkReuseTy (A a) >> checkReuseTy (A b)
      SCell n a -> do when (n < 0) (Left "negative cell size")
                      checkReuseTy (A a)
      SOrNull b -> innerS b
      SWorld -> return ()
    -- a cell only occurs on its own
    innerS t = case t of
      SCell _ _ -> Left ("a cell inside another type: " ++ ppr ty)
      _ -> checkS t
    inner = innerS . scanPart
    structural (VVal s r) = scan s >> raw r
    scan v = case v of
      SVar _ -> return ()
      SUnit -> return ()
      STuple vs -> mapM_ scan vs
      SInj _ _ x -> scan x
      Pack _ _ x -> scan x
      TyApp x _ -> scan x
      Up x -> scan x
      _ -> invalid
    raw v = case v of
      RVar _ -> return ()
      RUnit -> return ()
      RTuple vs -> mapM_ raw vs
      RInj _ _ x -> raw x
      RLit _ -> invalid
    invalid = Left "reuse contents must be a structural value"

-- Look up a named operand; boxed eliminations and `drop` require A.
inferVar :: Gamma -> Path -> Q Ty
inferVar g x = maybe (Left ("unbound variable " ++ show x)) return (M.lookup x g)

inferAVar :: Gamma -> Path -> Q AType
inferAVar g x
  = do t <- inferVar g x
       case t of
         A a -> return a
         _ -> Left ("boxed operand " ++ show x ++ " at the unboxed type " ++ ppr t)

checkShape :: AType -> Q ()
checkShape a = unless (isShape a) (Left ("sum alternatives must be shapes: " ++ ppr a))

-- A lazy sum `L ~> S` consists of two sums, of thunks and of strict alternatives.
checkLazy :: AType -> Q ()
checkLazy a
  = case a of
      ALazy l@(ASum ls) s@(ASum _)
        -> do checkShape l
              checkShape s
              unless (all (isBox . snd) ls) (Left ("the thunks of a lazy sum must be boxes: " ++ ppr a))
      _ -> Left ("ill-formed lazy sum: " ++ ppr a)
  where
    isBox t = case t of
                ABox _ -> True
                _ -> False

inferA :: Env -> Gamma -> AVal -> Q AType
inferA env g val
  = case val of
      Fun f -> case M.lookup f (envSigs env) of
                 Just (SigFun tvs ps _ r _)
                   | all ((== Owned) . fst) ps -> return (forallA tvs (AFun ps r))
                   | otherwise -> Left ("static closure requires owned parameters: " ++ show f)
                 _ -> Left ("unknown function " ++ show f)
      UnitA -> return AUnit
      InjA i a v -> case a of
                      ASum ts | Just t <- lookup i ts -> checkShape a >> checkA env g v t >> return a
                      _ -> Left ("invalid boxed injection into " ++ ppr a)
      Fold a v -> do b <- dataBody env a
                     checkA env g v b
                     return a
      InjLazy d a v -> case a of
                         ALazy l s -> do checkLazy a
                                         checkA env g v (case d of Whnf -> s; Delay -> l)
                                         return a
                         _ -> Left ("invalid injection into the lazy sum " ++ ppr a)
      Box v -> do t <- inferV env g v
                  noHeapCredit t
                  return (ABox t)
      Constant c -> constantType c
      Scalar v -> do t <- inferV env g (VVal SUnit v)
                     case t of
                       VType (SProd []) (RRaw r) -> return (AScalar r)
                       _ -> Left ("not a raw value: " ++ ppr t)
      OpenCon c tys vs
        -> case M.lookup c (envSigs env) of
             Just (SigCon tvs fs n) | length tvs == length tys && length fs == length vs
               -> do forM_ (zip vs fs) $ \(v,f) ->
                       do noHeapCredit (inst tvs tys f)
                          checkV env g v (inst tvs tys f)
                     return (ACon n tys)
             _ -> Left ("unknown open constructor " ++ show c)
      Lam ps r e -> do when (any containsLinear [t | x <- S.toList (fvA val), Just t <- [M.lookup x g]])
                         (Left "cannot capture reuse credits, cells or tokens in a closure")
                       signature [t | (_,_,t) <- ps] r
                       checkE env (lamGamma ps e g) noJoins e r
                       return (AFun [(m,t) | (_,m,t) <- ps] r)
      BoxAt r v -> do tr <- inferV env g (VVal (SVar r) RUnit)
                      checkVType tr
                      tv <- inferV env g v
                      noHeapCredit tv
                      case tr of
                        VType (SReuse _ n _) (RProd [])
                          -> do m <- reuseSize tv
                                unless (n == m) (Left ("reuse of a block of " ++ show n ++ " bytes for " ++ show m ++ " bytes"))
                                return (ABox tv)
                        _ -> Left ("allocation at " ++ ppr tr ++ " of " ++ ppr tv)

-- the type of a top-level value at type arguments
globType :: Env -> Name -> [AType] -> Q VType
globType env x tys
  = case M.lookup x (envSigs env) of
      Just (SigVal tvs t) | length tvs == length tys -> return (inst tvs tys t)
      _ -> Left ("unknown global value " ++ show x)

inferV :: Env -> Gamma -> VVal -> Q VType
inferV env g (VVal s r) = pairV <$> inferS env g s <*> inferR env g r

inferR :: Env -> Gamma -> RVal -> Q RType
inferR env g val =
  case val of
    RVar x -> do
      t <- inferVar g x
      case t of
        R r -> return r
        _ -> Left ("expected raw variable " ++ show x ++ ", got " ++ ppr t)
    RUnit -> return (RProd [])
    RLit l -> checkLit l >> return (rawPart (litType l))
    RInj i t v -> case t of
      RSum ts | 0 <= i, i < length ts -> checkV env g (VVal SUnit v) (rawV (snd (ts !! i))) >> return t
      _ -> Left ("injection into " ++ ppr (rawV t))
    RTuple [] -> Left "a tuple without fields"
    RTuple vs -> RProd . zip (map posField [0..]) <$> mapM (inferR env g) vs

inferS :: Env -> Gamma -> SVal -> Q SType
inferS env g val =
  case val of
    SVar x -> do
      t <- inferVar g x
      case t of
        S s -> return s
        _ -> Left ("expected scan variable " ++ show x ++ ", got " ++ ppr t)
    SUnit -> return (SProd [])
    SLit (LitSmallInt n)
      | isSmallInt n -> return (SPtr (APrim PInt))
      | otherwise -> Left ("out of range small integer " ++ show n)
    NoReuse n p -> checked (SReuse MaybeEmpty n p)
    SInj i t v -> case t of
      SSum ts | 0 <= i, i < length ts -> checkV env g (VVal v RUnit) (VType (snd (ts !! i)) (RProd [])) >> return t
      _ -> Left ("injection into " ++ ppr (VType t (RProd [])))
    STuple [] -> Left "a tuple without fields"
    STuple vs -> SProd . zip (map posField [0..]) <$> mapM (inferS env g) vs
    Ptr a v -> checkA env g v a >> return (SPtr a)
    Pack t tys v -> case t of
      SExists bs b | length bs == length tys -> checkV env g (VVal v RUnit) (VType (inst bs tys b) (RProd [])) >> return t
      _ -> Left ("pack into " ++ ppr (VType t (RProd [])))
    Hole -> case M.lookup nameHole g of
      Just (S t) -> return t
      _ -> Left "hole outside of a context"
    Context b k -> do
      unless (isCtxValue (VVal k RUnit)) (Left ("ill-formed context: " ++ ppr (VVal val RUnit)))
      t <- inferS env (M.insert nameHole (S (SPtr b)) g) k
      case t of
        SPtr a -> return (SContext (if k == Hole then MaybeEmpty else Full) a b)
        _ -> Left ("context of a non-pointer: " ++ ppr (VType t (RProd [])))
    Some v -> inferS env g v >>= nullable
    Null t -> nullable t
    TyApp v tys -> do
      t <- inferS env g v
      case t of
        SPtr (AForall tvs a) | length tvs == length tys -> return (SPtr (inst tvs tys a))
        _ -> Left ("type application of " ++ ppr (VType t (RProd [])))
    Up v -> do
      t <- inferS env g v
      unless (isPtr (VType t (RProd []))) (Left ("upcast of a value that is not a pointer: " ++ ppr (VType t (RProd []))))
      return (SPtr atAny)
  where
    nullable t = checked (scanPart (orNull (VType t (RProd []))))
    checked t = checkTy (S t) >> return t
