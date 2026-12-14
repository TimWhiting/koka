-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Annotating values and expressions with their types, by bidirectional typing.

  The printer omits the type annotations of injections, folds, pointers, packs, contexts,
  `null` and `unreachable`, as they follow from where they occur. This pass fills them in
  from the signatures and datatypes of the program: an expression is checked against its type,
  a value against the type that its position expects, and the type of a value is synthesized
  where nothing is expected (the scrutinee of a destructuring).

  The pass does not check the program (`CheckTypes` does). An annotation that does not follow
  is left as it is, with a message: for example, without the definition of an imported datatype
  its body is unknown, and so are the types of the binders of an `[unfold]` of its values.
-}
module Lidar.Annotate( annotateProgram ) where

import qualified Data.Map as M
import Control.Monad( zipWithM )
import Control.Monad.Writer( Writer, runWriter, tell )
import Data.Functor.Const( Const(..) )
import Data.Monoid( Any(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Build( constPrim )
import Lidar.Types( vtInt, scanPart, pairType, inst, forallA, orNull, withToken, atAny, traverseReuseContents, rawV
                  , sortedProd, varType, posField )
import Lidar.Traversal( Visit(..), Destructuring(..), descendV, destructAOf, destructVWith, bindTys, nameHole )
import Lidar.Env( Env(..), envOf, funSig, dataBody, lazySides )
import Lidar.Query( Gamma, litType, bindAll, bindParams, sortedTy, globType, altTypes, lamGamma, destructGamma, copyCreditGamma, reuseBoxGamma, allocCreditGamma, lockGamma, uniqueGamma )
import Lidar.Parse( parsedRaw )
import Lidar.Pretty( ppr )

-- the environment, the types of the variables, and the type parameters and parameter types of
-- the join points
data Ctx = Ctx{ ctxEnv :: Env, ctxGamma :: Gamma, ctxJoins :: M.Map Name ([TVar],[VType]) }

-- an annotation, with a message for each annotation that does not follow
type An = Writer [String]

-- the annotated program, and the messages of each definition
annotateProgram :: Program -> (Program,[(Name,[String])])
annotateProgram prog
  = (prog{ progDefs = map fst results }, [(defName d, msgs) | (d,msgs) <- results, not (null msgs)])
  where
    results = map (runWriter . annDef (envOf prog)) (progDefs prog)

annDef :: Env -> Def -> An Def
annDef env def
  = case def of
      DefFun f tvs ps q r e inl pa -> do ps' <- annParams c0 ps
                                         e' <- annE (bindParamVars ps' c0) e r
                                         return (DefFun f tvs ps' q r e' inl pa)
      DefVal x tvs ini t e -> DefVal x tvs ini t <$> annE c0 e t
  where
    c0 = Ctx env M.empty M.empty

bindVars :: [(Path,Ty)] -> Ctx -> Ctx
bindVars bs c = c{ ctxGamma = bindAll bs (ctxGamma c) }

bindParamVars :: [(Bind,Mode,VType)] -> Ctx -> Ctx
bindParamVars ps c = c{ ctxGamma = bindParams ps (ctxGamma c) }

unknown :: String -> a -> An a
unknown msg x = tell [msg] >> return x

annParams :: Ctx -> [(Bind,Mode,VType)] -> An [(Bind,Mode,VType)]
annParams c = mapM (\(x,m,t) -> (,,) x m <$> annTy c t)

-- the values in the descriptions of the credits in a type
annTy :: Ctx -> VType -> An VType
annTy c = traverseReuseContents (traverse (annContents c))

annContents :: Ctx -> Contents -> An Contents
annContents c (Contents k v t) = do v' <- traverse (\w -> checkV c w t) v
                                    return (Contents k v' t)

--------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------

-- an expression checked against its type
annE :: Ctx -> VExpr -> VType -> An VExpr
annE c expr w
  | Just ds <- destructAOf expr
  = dsBuild ds (dsScrut ds) <$> annAlts c expr (M.lookup (dsScrut ds) gamma) (dsAlts ds) w
  | Just result <- destructVWith (annotate (synthVal c)) (annotate (synthS c)) expr
  = result
  | otherwise
  = case expr of
      Ret v -> Ret <$> checkV c v w
      Let x t e1 e2 -> do t' <- annTy c t
                          e1' <- annE c e1 t'
                          Let x t' e1' <$> annE (bindVars (bindTys x t') c) e2 w
      LetGlob x g ts e -> LetGlob x g ts <$> within ((\t -> bindAll (bindTys x t) gamma) <$> globType env g ts) e
      Unreachable msg _ -> return (Unreachable msg w)
      CastEv u t e -> do u' <- annTy c u
                         t' <- annTy c t
                         CastEv u' t' <$> annE c e u'
      Total k e -> Total k <$> annE (bindVars [(k,S SWorld)] c) e (withToken w)
      Exceptional e -> Exceptional <$> annE c e w
      Call f ts vs -> case funSig env f ts of
                        Right (ps,_) | length ps == length vs -> Call f ts <$> zipWithM (checkV c) vs ps
                        _ -> unknown ("unknown function " ++ show f) () >> (Call f ts <$> mapM (synthOrKeep c) vs)
      App f vs -> case M.lookup f gamma of
                    Just (A (AFun ps _)) | length ps == length vs -> App f <$> zipWithM (checkV c) vs (map snd ps)
                    _ -> unknown ("application of " ++ show f ++ " of an unknown type") () >> (App f <$> mapM (synthOrKeep c) vs)
      Jump j ts vs -> case M.lookup j (ctxJoins c) of
                        Just (tvs,ps) | length tvs == length ts && length ps == length vs
                          -> Jump j ts <$> zipWithM (checkV c) vs (map (inst tvs ts) ps)
                        _ -> unknown ("jump to an unknown join point " ++ show j) () >> (Jump j ts <$> mapM (synthOrKeep c) vs)
      CaseLit v alts def -> CaseLit <$> keep (VVal SUnit v) v (synthRaw c v) <*> mapM (\(l,e) -> (,) l <$> annE c e w) alts <*> annE c def w
      Gen tvs e -> case w of
                     VType (SPtr (AForall bs a)) (RProd []) | length bs == length tvs -> Gen tvs <$> annE c e (VType (SPtr (inst bs (map AVar tvs) a)) (RProd []))
                     _ -> unknown ("generalization at " ++ ppr w) expr
      Drop x e -> Drop x <$> annE c e w
      Free r e -> Free r <$> annE c e w
      Dup n x e -> Dup n x <$> annE c e w
      IfUnique x e1 e2 -> IfUnique x <$> annE c{ ctxGamma = uniqueGamma gamma x } e1 w <*> annE c e2 w
      IfFull r e1 e2 -> let full = case M.lookup r gamma of
                                     Just (S (SReuse _ n p)) -> bindVars [(r,S (SReuse Full n p))] c
                                     _ -> c
                        in IfFull r <$> annE full e1 w <*> annE c e2 w
      Destruct z e -> Destruct z <$> within (destructGamma gamma z) e
      CopyCredit z r e -> CopyCredit z r <$> within (copyCreditGamma gamma z r) e
      ReuseBox t r e -> ReuseBox t r <$> within (reuseBoxGamma gamma t r) e
      AllocCredit z r e -> AllocCredit z r <$> within (allocCreditGamma gamma z r) e
      Lock z e -> Lock z <$> within (lockGamma gamma z) e
      Join j tvs ps e1 e2 -> do ps' <- annParams c ps
                                e1' <- annE (bindParamVars ps' c) e1 w
                                Join j tvs ps' e1' <$> annE c{ ctxJoins = M.insert j (tvs,[t | (_,_,t) <- ps']) (ctxJoins c) } e2 w
      JoinRec t ds e -> do t' <- annTy c t
                           pss <- mapM (annParams c . joinParams) ds
                           let points = M.fromList [(j,(tvs,[t1 | (_,_,t1) <- ps])) | (JoinDef j tvs _ _,ps) <- zip ds pss]
                               c' = c{ ctxJoins = M.union points (ctxJoins c) }
                           ds' <- sequence [JoinDef j tvs ps <$> annE (bindParamVars ps c') e1 t'
                                           | (JoinDef j tvs _ e1,ps) <- zip ds pss]
                           JoinRec t' ds' <$> annE c' e w
      Plug k v -> case synthS c k of
                    Just (VType (SContext _ _ b) (RProd []), mk) -> Plug <$> mk <*> checkS c v (SPtr b)
                    _ -> unknown ("plugging " ++ ppr (VVal k RUnit) ++ " of an unknown type") () >> (Plug k <$> synthOrKeepS c v)
      Append k d -> case (synthS c k, synthS c d, w) of
                      (Just (VType (SContext _ _ b) (RProd []), mk), _, VType (SContext f _ t) (RProd [])) -> Append <$> mk <*> checkS c d (SContext f b t)
                      (_, Just (VType (SContext f b _) (RProd []), md), VType (SContext _ a _) (RProd [])) -> Append <$> checkS c k (SContext f a b) <*> md
                      _ -> unknown ("appending contexts of unknown types at " ++ ppr w) expr
      CtxCopy k -> CtxCopy <$> maybe (checkS c k (scanPart w)) snd (synthS c k)
      Memoize k d i v -> case synthS c k of
                           Just (tk, mk) | Just a <- target tk, Right (l,s) <- lazySides env a, Just (ABox t) <- lookup i (case d of { Whnf -> s; Delay -> l })
                             -> Memoize <$> mk <*> pure d <*> pure i <*> checkV c v t
                           _ -> unknown ("memoizing into " ++ ppr (VVal k RUnit) ++ " of an unknown type") expr
      -- destructurings, handled above
      _ -> return expr
  where
    env = ctxEnv c
    gamma = ctxGamma c
    annotate synth ds = case synth (dsScrut ds) of
      Just (t,mv) -> dsBuild ds <$> mv <*> annAlts c expr (either (const Nothing) Just (sortedTy t)) (dsAlts ds) w
      Nothing -> dsBuild ds (dsScrut ds) <$> annAlts c expr Nothing (dsAlts ds) w
    -- a cell, or a pointer (`[memoize-ptr]`)
    target t = case t of
                 VType (SCell _ a) (RProd []) -> Just a
                 VType (SPtr a) (RProd []) -> Just a
                 _ -> Nothing
    within q e = case q of
                   Right g -> annE c{ ctxGamma = g } e w
                   Left err -> unknown err () >> annE c e w

-- the alternatives of a destructuring form, given the type of its scrutinee
annAlts :: Ctx -> VExpr -> Maybe Ty -> [([Path],VExpr)] -> VType -> An [VExpr]
annAlts c expr mt alts w
  = do tss <- case mt of
                Just t | Right tss <- altTypes (ctxEnv c) t expr, length tss == length alts -> return (map Just tss)
                       | Left err <- altTypes (ctxEnv c) t expr -> unknown err (map (const Nothing) alts)
                _ -> unknown ("a destructuring of a value of an unknown type: " ++ ppr expr) (map (const Nothing) alts)
       sequence [annE (maybe c (\ts -> bindVars (zip xs ts) c) mts) e w | ((xs,e),mts) <- zip alts tss]

--------------------------------------------------------------------------
-- Values
--------------------------------------------------------------------------

-- a value checked against the type that its position expects
checkV :: Ctx -> VVal -> VType -> An VVal
-- An injection of units can first acquire its raw sort from the expected type.
checkV _ v (VType (SProd []) t) | t /= RProd [], Just r <- parsedRaw v = VVal SUnit <$> checkR r t
checkV c (VVal s r) (VType a b) = VVal <$> checkS c s a <*> checkR r b

checkS :: Ctx -> SVal -> SType -> An SVal
checkS c val t
  = case (val,t) of
      (SInj i _ v, SSum ts) | 0 <= i, i < length ts -> SInj i t <$> checkS c v (snd (ts !! i))
      (STuple vs, SProd fs) | length vs == length fs -> STuple <$> zipWithM (checkS c) vs (map snd fs)
      (Ptr _ a, SPtr b) -> Ptr b <$> checkA c a b
      (Pack _ ts v, SExists bs b) | length ts == length bs -> Pack t ts <$> checkS c v (inst bs ts b)
      (Context _ k, SContext _ a b) -> Context b <$> checkS (bindVars [(nameHole,S (SPtr b))] c) k (SPtr a)
      (Some v, SOrNull s) -> Some <$> checkS c v s
      (Null _, SOrNull s) -> return (Null s)
      (NoReuse n p, _) -> NoReuse n <$> traverse (annContents c) p
      _ | not (annotated (VVal val RUnit)) -> return val
        | Just (_,mv) <- synthS c val -> mv
        | otherwise -> unknown ("cannot annotate " ++ ppr (VVal val RUnit) ++ " at " ++ ppr (VType t (RProd []))) val

checkR :: RVal -> RType -> An RVal
checkR val t
  = case (val,t) of
      (RInj i _ v, RSum ts) | 0 <= i, i < length ts -> RInj i t <$> checkR v (snd (ts !! i))
      (RTuple vs, RProd fs) | length vs == length fs -> RTuple <$> zipWithM checkR vs (map snd fs)
      _ | not (annotated (VVal SUnit val)) -> return val
        | otherwise -> unknown ("cannot annotate " ++ ppr (VVal SUnit val) ++ " at " ++ ppr (rawV t)) val

-- the type of a value where nothing is expected, if it follows from the value, and the value
-- annotated
synthVal :: Ctx -> Val -> Maybe (VType, An Val)
synthVal c (SV s) = fmap (fmap SV) <$> synthS c s
synthVal c (RV r) = fmap (fmap RV) <$> synthRaw c r

synthRaw :: Ctx -> RVal -> Maybe (VType, An RVal)
synthRaw c r = do t <- synthR c r
                  Just (t, return r)

synthV :: Ctx -> VVal -> Maybe (VType, An VVal)
synthV c (VVal s RUnit) = do (t,ms) <- synthS c s
                             Just (t, (`VVal` RUnit) <$> ms)
synthV c (VVal SUnit r) = do t <- synthR c r
                             Just (t, return (VVal SUnit r))
synthV c (VVal s r) = do (a,ms) <- synthS c s
                         b <- synthR c r
                         t <- either (const Nothing) Just (pairType a b)
                         Just (t, (`VVal` r) <$> ms)

synthR :: Ctx -> RVal -> Maybe VType
synthR c val
  = case val of
      RVar x -> M.lookup x (ctxGamma c) >>= varType
      RUnit -> Just (VType (SProd []) (RProd []))
      RLit l -> Just (litType l)
      RTuple vs -> do ts <- mapM (synthR c) vs
                      sortedProd (zip (map posField [0..]) ts)
      RInj{} -> Nothing

synthS :: Ctx -> SVal -> Maybe (VType, An SVal)
synthS c val
  = case val of
      SVar x -> M.lookup x (ctxGamma c) >>= varType >>= done
      SUnit -> done (VType (SProd []) (RProd []))
      SLit _ -> done vtInt
      Hole -> M.lookup nameHole (ctxGamma c) >>= varType >>= done
      NoReuse n p -> Just (VType (SReuse MaybeEmpty n p) (RProd []), NoReuse n <$> traverse (annContents c) p)
      STuple vs -> do rs <- mapM (synthS c) vs
                      t <- sortedProd (zip (map posField [0..]) (map fst rs))
                      Just (t, STuple <$> mapM snd rs)
      Ptr _ a -> do (t,ma) <- synthA c a
                    Just (VType (SPtr t) (RProd []), Ptr t <$> ma)
      TyApp v ts -> do
                      (VType (SPtr (AForall bs a)) (RProd []),mv) <- synthS c v
                      if length bs == length ts
                        then Just (VType (SPtr (inst bs ts a)) (RProd []), (`TyApp` ts) <$> mv)
                        else Nothing
      Some v -> do (t,mv) <- synthS c v
                   Just (orNull t, Some <$> mv)
      Up v -> Just (VType (SPtr atAny) (RProd []), Up <$> synthOrKeepS c v)
      Null{} -> Nothing
      SInj{} -> Nothing
      Pack{} -> Nothing
      Context{} -> Nothing
  where
    done t = Just (t, return val)

-- a value whose type is not known: annotated if its type follows from it
synthOrKeep :: Ctx -> VVal -> An VVal
synthOrKeep c v = keep v v (synthV c v)

synthOrKeepS :: Ctx -> SVal -> An SVal
synthOrKeepS c v = keep (VVal v RUnit) v (synthS c v)

keep :: VVal -> a -> Maybe (VType, An a) -> An a
keep _ _ (Just (_,mv)) = mv
keep v x Nothing | annotated v = unknown ("cannot annotate " ++ ppr v) x
                 | otherwise = return x

-- whether a value has type annotations
annotated :: VVal -> Bool
annotated val
  = case val of
      VVal SInj{} RUnit -> True
      VVal SUnit RInj{} -> True
      VVal Ptr{} RUnit -> True
      VVal Pack{} RUnit -> True
      VVal Context{} RUnit -> True
      VVal Null{} RUnit -> True
      _ -> getAny (getConst (descendV (const (Const (Any True))) (Inspect (Any . annotated)) val))

checkA :: Ctx -> AVal -> AType -> An AVal
checkA c val t
  = case (val,t) of
      (InjA i _ v, ASum ts) | Just s <- lookup i ts -> InjA i t <$> checkA c v s
      (Fold _ v, _) -> case dataBody (ctxEnv c) t of
                         Right b -> Fold t <$> checkA c v b
                         Left err -> unknown err (Fold t v)
      (InjLazy d _ v, ALazy l s) -> InjLazy d t <$> checkA c v (case d of { Whnf -> s; Delay -> l })
      (Box v, ABox s) -> Box <$> checkV c v s
      (BoxAt r v, ABox s) -> BoxAt r <$> checkV c v s
      (Scalar v, AScalar r) -> Scalar <$> checkR v (RRaw r)
      (Fun _, _) -> return val
      (UnitA, _) -> return val
      _ | Just (_,ma) <- synthA c val -> ma
      (OpenCon k ts vs, _) -> unknown ("unknown open constructor " ++ show k) () >> (OpenCon k ts <$> mapM (synthOrKeep c) vs)
      _ -> unknown ("cannot annotate " ++ ppr val ++ " at " ++ ppr t) val

synthA :: Ctx -> AVal -> Maybe (AType, An AVal)
synthA c val
  = case val of
      Fun f -> case M.lookup f (envSigs (ctxEnv c)) of
                 Just (SigFun tvs ps _ r _) -> done (forallA tvs (AFun ps r))
                 _ -> Nothing
      UnitA -> done AUnit
      Constant k -> done (APrim (constPrim k))
      Box v -> do (t,mv) <- synthV c v
                  Just (ABox t, Box <$> mv)
      BoxAt r v -> do (t,mv) <- synthV c v
                      Just (ABox t, BoxAt r <$> mv)
      Scalar v -> do VType (SProd []) (RRaw r) <- synthR c v
                     done (AScalar r)
      OpenCon k ts vs -> case M.lookup k (envSigs (ctxEnv c)) of
                           Just (SigCon tvs fs n) | length tvs == length ts && length fs == length vs
                             -> Just (ACon n ts, OpenCon k ts <$> zipWithM (checkV c) vs (map (inst tvs ts) fs))
                           _ -> Nothing
      Lam ps r e -> Just (AFun [(m,t) | (_,m,t) <- ps] r, lam)
        where
          lam = do ps' <- annParams c ps
                   Lam ps' r <$> annE c{ ctxGamma = lamGamma ps' e (ctxGamma c), ctxJoins = M.empty } e r
      InjA{} -> Nothing
      Fold{} -> Nothing
      InjLazy{} -> Nothing
  where
    done t = Just (t, return val)
