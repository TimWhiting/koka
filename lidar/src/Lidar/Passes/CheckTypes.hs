-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Whole-program type validation; Query implements the typing rules.
module Lidar.Passes.CheckTypes( checkProgram, checkTypes, checkParts ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( Visit(..), descendA, descendB, descendE, descendS, descendV, fvA, pathOf, scrutVar, paramPaths )
import Lidar.Types( Types(..), Sort(..), sortOf, rawV )
import Lidar.Pretty( ppr )
import Lidar.Env( Env, envOf )
import Lidar.Query( bindParams, checkE, signature, noJoins )
import Lidar.Passes.Common( outside, tvarsE )

checkProgram :: Program -> [String]
checkProgram prog
  = checkParts prog ++ [show (defName d) ++ ": " ++ err | d <- progDefs prog, Left err <- [checkPaths d >> checkTypeVars d >> checkDef (envOf prog) d]]

-- Types are in their canonical form (see `VType`): the raw part has a raw leaf or is 𝟙, as a
-- tree of units is a scan type, and a sum of units is a raw enumeration. This holds in
-- signatures without a definition as well.
checkParts :: Program -> [String]
checkParts prog = S.toList (S.fromList (concatMap check (concatMap subtypes (programTypes prog))))
  where
    check t@(VType s r)
      = ["raw part without raw leaves: " ++ ppr t | r /= RProd [], rawV r /= VType (SProd []) r]
     ++ ["scan sum of units: " ++ ppr t | SSum ts <- [s], all ((== Unit) . sortOf . (`VType` RProd []) . snd) ts]

-- a type and the types in it, also under pointers and in function types
subtypes :: VType -> [VType]
subtypes t
  = t : case t of
          VType s (RProd []) -> inS s
          VType (SProd []) r -> inR r
          VType s r -> subtypes (VType s (RProd [])) ++ subtypes (rawV r)
  where
    inS s = case s of
      SPtr a -> inA a
      SSum ts -> concatMap (subtypes . (`VType` RProd []) . snd) ts
      SProd fs -> concatMap (subtypes . (`VType` RProd []) . snd) fs
      SExists _ b -> subtypes (VType b (RProd []))
      SReuse _ _ p -> maybe [] (\(Contents _ _ x) -> subtypes x) p
      SContext _ a b -> inA a ++ inA b
      SCell _ a -> inA a
      SOrNull b -> subtypes (VType b (RProd []))
      SWorld -> []
    inR r = case r of
      RSum ts -> concatMap (subtypes . rawV . snd) ts
      RProd fs -> concatMap (subtypes . rawV . snd) fs
      RRaw _ -> []
    inA a = case a of
      ABox v -> subtypes v
      ASum ts -> concatMap (inA . snd) ts
      AFun ps r -> concatMap subtypes (r : map snd ps)
      AForall _ b -> inA b
      ALam _ b -> inA b
      ALazy l b -> inA l ++ inA b
      ACon _ ts -> concatMap inA ts
      AApp _ ts -> concatMap inA ts
      _ -> []

-- All the types that a program mentions.
programTypes :: Program -> [VType]
programTypes prog = concatMap sig (M.elems (progSigs prog)) ++ concatMap def (progDefs prog)
                    ++ concatMap (\d -> vars (tdefParams d) ++ body (tdefBody d)) (M.elems (progTypes prog))
  where
    vars = map ((`VType` RProd []) . SPtr . AVar)
    sig s = case s of
      SigFun vs ps _ r _ -> vars vs ++ (r : map snd ps)
      SigVal vs t -> vars vs ++ [t]
      SigCon vs ts _ -> vars vs ++ ts
    body b = case b of
      BodyRef a -> at a
      BodyValue t -> [t]
      BodyOpen -> []
      BodyAbstract -> []
    def d = case d of
      DefFun _ vs ps _ r e _ _ -> vars vs ++ (r : map (\(_,_,t) -> t) ps ++ et e)
      DefVal _ vs _ t e -> vars vs ++ (t : et e)
    at a = case a of
      ABox t -> [t]
      ASum ts -> concatMap (at . snd) ts
      AFun ps r -> r : map snd ps
      AForall _ b -> at b
      ALam _ b -> at b
      ALazy l b -> at l ++ at b
      ACon _ ts -> concatMap at ts
      AApp _ ts -> concatMap at ts
      _ -> []
    et e = here ++ getConst (descendE (const (Const [])) (Inspect vt) (\_ b -> Const (et b)) e)
      where here = case e of
                     Let _ t _ _ -> [t]
                     LetGlob _ _ ts _ -> concatMap at ts
                     CastEv u t _ -> [u,t]
                     Unreachable _ t -> [t]
                     Join _ _ ps _ _ -> map (\(_,_,t) -> t) ps
                     JoinRec t ds _ -> t : [t' | d <- ds, (_,_,t') <- joinParams d]
                     Jump _ ts _ -> concatMap at ts
                     Call _ ts _ -> concatMap at ts
                     LetCast _ b _ _ -> at b
                     Part _ _ _ s _ _ -> [VType s (RProd [])]
                     Gen vs _ -> vars vs
                     Unpack _ vs _ _ -> vars vs
                     _ -> []
    vt (VVal s r) = scan s ++ raw r
    scan v = here ++ getConst (descendS (Const . avTypes) (Visit (Const . scan) (Const . raw)) v)
      where
        here = case v of
          TyApp _ ts -> concatMap at ts
          Context a _ -> at a
          Ptr a _ -> at a
          SInj _ t _ -> [VType t (RProd [])]
          Null t -> [VType t (RProd [])]
          Pack t ts _ -> VType t (RProd []) : concatMap at ts
          NoReuse _ p -> maybe [] (\(Contents _ _ t) -> [t]) p
          _ -> []
    raw v = case v of
      RInj _ t w -> VType (SProd []) t : raw w
      RTuple vs -> concatMap raw vs
      _ -> []
    avTypes a = case a of
      Lam ps r e -> r : map (\(_,_,t) -> t) ps ++ et e
      Fold t w -> at t ++ avTypes w
      InjA _ t w -> at t ++ avTypes w
      InjLazy _ t w -> at t ++ avTypes w
      OpenCon _ ts ws -> concatMap at ts ++ concatMap vt ws
      _ -> getConst (descendA (const (Const [])) (Const . avTypes) (Inspect vt) a)

-- The typing rules and the scoping of type variables hold before the variables are named by
-- their paths, so the elaborated program is checked for these only, not by `checkPaths`.
checkTypes :: Program -> [String]
checkTypes prog
  = checkParts prog ++ [show (defName d) ++ ": " ++ err | d <- progDefs prog, Left err <- [checkTypeVars d >> checkDef (envOf prog) d]]

-- The variables are named by their paths (see `Syntax.Path`): the binder of a destructuring
-- of a variable is the variable followed by the step of the form, every other binder is a
-- root, and a root is bound once in a definition.
checkPaths :: Def -> Either String ()
checkPaths def
  = case [err | Left err <- bs] ++ ["root bound more than once: " ++ show x | (x,n) <- M.toList counts, n > (1::Int)]
         ++ ["path bound again in its scope: " ++ show x | x <- scopeE params (defBody def)] of
      (err:_) -> Left err
      [] -> Right ()
  where
    bs = case def of
           DefFun{ defArgs = ps } -> concatMap rootBinder (paramPaths ps) ++ pathsE (defBody def)
           DefVal{} -> pathsE (defBody def)
    counts = M.fromListWith (+) [(x,1) | Right x <- bs]
    params = case def of
               DefFun{ defArgs = ps } -> S.fromList (paramPaths ps)
               DefVal{} -> S.empty

-- the binders of paths that are already in scope: a path denotes one value, so it is bound
-- at most once in a scope
scopeE :: S.Set Path -> VExpr -> [Path]
scopeE bound expr = getConst (descendB (const (Const [])) (Inspect (scopeV bound)) alt expr)
  where
    alt bs e = let xs = map fst bs
               in Const (filter (`S.member` bound) xs ++ scopeE (S.union bound (S.fromList xs)) e)

scopeV :: S.Set Path -> VVal -> [Path]
scopeV bound = getConst . descendV (Const . scopeA bound) (Inspect (scopeV bound))

scopeA :: S.Set Path -> AVal -> [Path]
scopeA bound val
  = case val of
      -- the body is in the scope of its captures only (`[lam]`)
      Lam ps _ e -> let xs = paramPaths ps
                        caps = S.intersection bound (fvA val)
                    in filter (`S.member` bound) xs ++ scopeE (S.union caps (S.fromList xs)) e
      _ -> getConst (descendA (const (Const [])) (Const . scopeA bound) (Inspect (scopeV bound)) val)

-- each binder: its root name, or an error if it is not named by its path
pathsE :: VExpr -> [Either String Name]
pathsE expr = getConst (descendB (const (Const [])) (Inspect pathsV) (\bs e -> Const (concatMap binder bs ++ pathsE e)) expr)
  where
    binder (x,s) = case pathOf (scrutVar expr) s of
                     Just p | x == p    -> []
                            | otherwise -> [Left ("binder " ++ show x ++ " is not named by its path " ++ show p)]
                     Nothing -> rootBinder x

pathsV :: VVal -> [Either String Name]
pathsV = getConst . descendV (Const . pathsA) (Inspect pathsV)

pathsA :: AVal -> [Either String Name]
pathsA val
  = case val of
      Lam ps _ e -> concatMap rootBinder (paramPaths ps) ++ pathsE e
      _ -> getConst (descendA (const (Const [])) (Const . pathsA) (Inspect pathsV) val)

rootBinder :: Path -> [Either String Name]
rootBinder (Path x []) = [Right x]
rootBinder x = [Left ("binder " ++ show x ++ " is not a root")]

-- Type variables are bound by a definition, `gen`, `unpack` and join points, and the
-- annotations only mention those in scope.
checkTypeVars :: Def -> Either String ()
checkTypeVars def
  = case outside bound sig ++ tvarsE bound (defBody def) of
      (v:_) -> Left ("type variable out of scope: " ++ ppr (AVar v))
      [] -> Right ()
  where
    bound = S.fromList (defParams def)
    sig = case def of
            DefFun{ defArgs = ps, defRes = r } -> concat [ftv t | (_,_,t) <- ps] ++ ftv r
            DefVal{ defType = t } -> ftv t

checkDef :: Env -> Def -> Either String ()
checkDef env def
  = case def of
      DefFun _ _ _ Borrowed _ _ _ _ -> Left "borrowed result"
      DefFun _ _ args _ res body _ _ -> do signature [t | (_,_,t) <- args] res
                                           checkE env (bindParams args M.empty) noJoins body res
      DefVal _ _ _ t body          -> signature [] t >> checkE env M.empty noJoins body t
