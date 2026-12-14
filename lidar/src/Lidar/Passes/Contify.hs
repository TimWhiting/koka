-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Turn nonescaping local closures called only in tail position into closed
-- join points. Captured unboxed variables become explicit owned parameters.
module Lidar.Passes.Contify( contifyProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Data.Monoid( All(..) )
import Data.Functor.Identity( Identity(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Types( varType )
import Lidar.Passes.Common( defGamma, descendTyped, lamsTyped, NameSupply, freshFor, freshNameFrom, perBody, renameE )
import Lidar.Traversal( Visit(..), bindersE, descendE, fvA, fvE, fvV, hasRegion, keep, root, bindPaths, bindAt, valAt
                      , paramPaths )
import Lidar.Env( Env, envOf, M, evalM, liftE, state )
import Lidar.Query( Gamma, bindParams, inferVar, tokenTy )

type P a = M () NameSupply a

fresh :: String -> P Name
fresh s = state (freshNameFrom ("cont" ++ s))

contifyProgram :: Program -> (Program,[String])
contifyProgram prog = perBody (\d -> evalM (contifyE (envOf prog) (defGamma d) (defBody d)) () (freshFor d)) prog

contifyE :: Env -> Gamma -> VExpr -> P VExpr
contifyE env g expr
  = case expr of
      Let f0 _ (Ret (VVal (Ptr _ lam@(Lam ps _ body)) RUnit)) rest
        | let f = bindScan f0
        , tailOnly f rest
        , not (hasRegion body && any tokenTy (M.elems g))   -- no `[total]` region in token-threaded code
        , let captures = S.toList (fvA lam)
        , all (`notElem` bindersE rest) (f:captures)
        -> do ts <- mapM (liftE . inferVar g) captures
              case traverse varType ts of
                Just vs -> do j <- fresh "join"
                              qs <- mapM (const (root <$> fresh "capture")) captures
                              let sub = M.fromList (zip captures qs)
                                  params = ps ++ zipWith (\q v -> (bindAt v q,Owned,v)) qs vs
                                  closed = renameE sub body
                              body' <- contifyE env (bindParams params M.empty) closed
                              rest' <- contifyE env g (redirect f j (zipWith valAt vs captures) rest)
                              return (Join j [] params body' rest')
                Nothing -> descend
      _ -> descend
  where
    descend = descendTyped env g (lamsTyped g (contifyE env)) (contifyE env) expr

-- Elaboration applies a closure by dereferencing it into a boxed operand.
callOf :: Path -> VExpr -> Maybe [VVal]
callOf f (Deref (SVar x) g (App h vs)) | x == f, g == h = Just vs
callOf _ _ = Nothing

-- Ordinary uses, including captures and non-tail calls, prevent contification.
tailOnly :: Path -> VExpr -> Bool
tailOnly f e = occurs e && tails e
  where
    occurs b = f `S.member` fvE b
    bodyOk ps e1 = f `elem` paramPaths ps || not (occurs e1)
    tails b
      | Just vs <- callOf f b = all (S.notMember f . fvV) vs
      | otherwise = case b of
          Let x _ e1 e2 -> not (occurs e1) && (f `elem` bindPaths x || tails e2)
          Gen{} -> not (occurs b)
          CastEv{} -> not (occurs b)
          Exceptional{} -> not (occurs b)
          Total{} -> not (occurs b)
          Join _ _ ps e1 e2 -> bodyOk ps e1 && tails e2
          JoinRec _ ds e2 -> all (\(JoinDef _ _ ps e1) -> bodyOk ps e1) ds && tails e2
          _ -> getAll (getConst (descendE (Const . All . (/= f)) (Inspect (All . S.notMember f . fvV))
                             (\xs body -> Const (All (f `elem` xs || tails body))) b))

redirect :: Path -> Name -> [VVal] -> VExpr -> VExpr
redirect f j captures expr
  | Just vs <- callOf f expr = Jump j [] (vs ++ captures)
  | otherwise = runIdentity (descendE Identity keep
                   (\xs e -> Identity (if f `elem` xs then e else redirect f j captures e)) expr)
