-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- The annotations that the printer omits (`Pretty`), replaced by those that the parser gives
  (`Parse.unknownA`, `unknownV`), so that a program read back can be compared with the one
  printed. This is the one place that lists them: the annotations of `inj`, `inj-a`, `fold`,
  `whnf`/`delay`, `ptr`, `pack`, `ctx`, `null` and `unreachable`. A pointer to a constant
  prints as the bare literal, which the parser reads with its type (`constVal`).

  The descriptions of credits contain values, so the types are traversed as well.
-}
module Erase( eraseProgram ) where

import Data.Functor.Identity( Identity(..) )
import Lidar.Traversal( Visit(..), mapV, visitVal )
import Lidar.Syntax
import Lidar.Types( mapScan )
import Lidar.Parse( unknownA, unknownV )

eraseProgram :: Program -> Program
eraseProgram prog = prog{ progDefs = map eraseDef (progDefs prog) }

eraseDef :: Def -> Def
eraseDef def
  = case def of
      DefFun f tvs ps q r e inl pa -> DefFun f tvs (params ps) q (vt r) (eraseE e) inl pa
      DefVal x tvs ini t e -> DefVal x tvs ini (vt t) (eraseE e)

params :: [(Bind,Mode,VType)] -> [(Bind,Mode,VType)]
params ps = [(x,m,vt t) | (x,m,t) <- ps]

-- the values in the descriptions of a type
vt :: VType -> VType
vt = mapScan st
  where
    st t = case t of
      SPtr a -> SPtr (at a)
      SSum ts -> SSum [(c,st s) | (c,s) <- ts]
      SProd fs -> SProd [(f,st s) | (f,s) <- fs]
      SExists vs b -> SExists vs (st b)
      SReuse f n p -> SReuse f n (contents <$> p)
      SContext f a b -> SContext f (at a) (at b)
      SCell n a -> SCell n (at a)
      SOrNull b -> SOrNull (st b)
      SWorld -> t
    contents (Contents k v s) = Contents k (eraseV <$> v) (vt s)

at :: AType -> AType
at a
  = case a of
      ABox t -> ABox (vt t)
      ASum ts -> ASum [(i,at b) | (i,b) <- ts]
      ALazy l s -> ALazy (at l) (at s)
      AFun ps r -> AFun [(m,vt p) | (m,p) <- ps] (vt r)
      AForall vs b -> AForall vs (at b)
      AApp v ts -> AApp v (map at ts)
      ACon n ts -> ACon n (map at ts)
      ALam vs b -> ALam vs (at b)
      AScalar _ -> a
      AUnit -> a
      AVar _ -> a
      AAny -> a
      APrim _ -> a

eraseA :: AVal -> AVal
eraseA val
  = case val of
      Fun _ -> val
      UnitA -> val
      InjA i _ v -> InjA i unknownA (eraseA v)
      Fold _ v -> Fold unknownA (eraseA v)
      InjLazy d _ v -> InjLazy d unknownA (eraseA v)
      Box v -> Box (eraseV v)
      Constant _ -> val
      Scalar v -> Scalar (eraseR v)
      OpenCon c ts vs -> OpenCon c (map at ts) (map eraseV vs)
      Lam ps r e -> Lam (params ps) (vt r) (eraseE e)
      BoxAt r v -> BoxAt r (eraseV v)

eraseV :: VVal -> VVal
eraseV = mapV erased

erased :: Visit Identity
erased = Visit (Identity . eraseS) (Identity . eraseR)

eraseR :: RVal -> RVal
eraseR val = case val of
  RInj i _ v -> RInj i (RSum []) (eraseR v)
  RTuple vs -> RTuple (map eraseR vs)
  RVar _ -> val
  RUnit -> val
  RLit _ -> val

eraseS :: SVal -> SVal
eraseS val = case val of
  SVar _ -> val
  SUnit -> val
  SLit _ -> val
  SInj i _ v -> SInj i unknownS (eraseS v)
  STuple vs -> STuple (map eraseS vs)
  Ptr (APrim p) v@(Constant _) -> Ptr (APrim p) v
  Ptr _ v -> Ptr unknownA (eraseA v)
  Pack _ ts v -> Pack unknownS (map at ts) (eraseS v)
  TyApp v ts -> TyApp (eraseS v) (map at ts)
  Up v -> Up (eraseS v)
  NoReuse n p -> case vt (scanV (SReuse MaybeEmpty n p)) of
                   VType (SReuse _ _ p') (RProd []) -> NoReuse n p'
                   _ -> val
  Hole -> val
  Context _ v -> Context unknownA (eraseS v)
  Some v -> Some (eraseS v)
  Null _ -> Null unknownS
  where unknownS = SPtr unknownA

eraseE :: VExpr -> VExpr
eraseE expr
  = case expr of
      Ret v -> Ret (eraseV v)
      Let x t e1 e2 -> Let x (vt t) (eraseE e1) (eraseE e2)
      LetGlob x y ts e -> LetGlob x y (map at ts) (eraseE e)
      Unreachable msg _ -> Unreachable msg unknownV
      CastEv u t e -> CastEv (vt u) (vt t) (eraseE e)
      Total k e -> Total k (eraseE e)
      Call f ts vs -> Call f (map at ts) (map eraseV vs)
      App f vs -> App f (map eraseV vs)
      Proj v i x e -> Proj (runIdentity (visitVal erased v)) i x (eraseE e)
      CaseV v alts -> CaseV (runIdentity (visitVal erased v)) [(i,x,eraseE e) | (i,x,e) <- alts]
      CaseA z alts def -> CaseA z [(i,x,eraseE e) | (i,x,e) <- alts] (fmap eraseE <$> def)
      SplitA z k (x,e1) (y,e2) -> SplitA z k (x,eraseE e1) (y,eraseE e2)
      IfWhnf z (x,e1) (y,e2) -> IfWhnf z (x,eraseE e1) (y,eraseE e2)
      Deref v x e -> Deref (eraseS v) x (eraseE e)
      LetCast v b x e -> LetCast (eraseS v) (at b) x (eraseE e)
      Unfold z x e -> Unfold z x (eraseE e)
      Unbox z x e -> Unbox z x (eraseE e)
      Unscalar z x e -> Unscalar z x (eraseE e)
      Unpack v tvs x e -> Unpack (eraseS v) tvs x (eraseE e)
      IsNull v e1 (x,e2) -> IsNull (eraseS v) (eraseE e1) (x,eraseE e2)
      CaseLit v alts def -> CaseLit (eraseR v) [(l,eraseE e) | (l,e) <- alts] (eraseE def)
      CaseOpen z alts def -> CaseOpen z [(c,xs,eraseE e) | (c,xs,e) <- alts] (eraseE def)
      Gen tvs e -> Gen tvs (eraseE e)
      Exceptional e -> Exceptional (eraseE e)
      Drop x e -> Drop x (eraseE e)
      Free r e -> Free r (eraseE e)
      Dup k x e -> Dup k x (eraseE e)
      IfUnique x e1 e2 -> IfUnique x (eraseE e1) (eraseE e2)
      IfFull r e1 e2 -> IfFull r (eraseE e1) (eraseE e2)
      Destruct z e -> Destruct z (eraseE e)
      CopyCredit z r e -> CopyCredit z r (eraseE e)
      ReuseBox t r e -> ReuseBox t r (eraseE e)
      AllocCredit z r e -> AllocCredit z r (eraseE e)
      Lock z e -> Lock z (eraseE e)
      Join j tvs ps e1 e2 -> Join j tvs (params ps) (eraseE e1) (eraseE e2)
      JoinRec t ds e -> JoinRec (vt t) [JoinDef j tvs (params ps) (eraseE b) | JoinDef j tvs ps b <- ds] (eraseE e)
      Append c d -> Append (eraseS c) (eraseS d)
      Plug c v -> Plug (eraseS c) (eraseS v)
      CtxCopy c -> CtxCopy (eraseS c)
      Memoize c d k v -> Memoize (eraseS c) d k (eraseV v)
      Jump j ts vs -> Jump j (map at ts) (map eraseV vs)
