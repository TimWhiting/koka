-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
-- Licensed under the Apache License, Version 2.0.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- Local rewrites for the C code generator, as ordinary typed-IR transformations, checked
-- before any C is emitted: bound C expression nesting (`hoistDeep`), and remove projections
-- whose binder is not used.
module Lidar.Passes.Peephole( peepholeProgram ) where

import Data.Maybe( listToMaybe, mapMaybe )
import qualified Data.Set as S
import Lidar.Syntax
import Lidar.Passes.Common( defGamma, descendTyped, NameSupply, freshFor, freshPathFrom, perBody )
import Lidar.Traversal( varPath, whole, fvA, fvE, lamsV, usedIn, bindAt )
import Lidar.Env( Env, envOf, M, ask, evalM, liftE, state )
import Lidar.Query( Gamma, inferV, lamGamma )

type H a = M Env NameSupply a

peepholeProgram :: Program -> (Program,[String])
peepholeProgram prog = perBody (\d -> evalM (expr S.empty (defGamma d) (defBody d)) (envOf prog) (freshFor d)) prog

expr :: S.Set Path -> Gamma -> VExpr -> H VExpr
expr captures g e
  | Just (v,mk) <- hoistDeep e = do
      env <- ask
      t <- liftE (inferV env g (VVal v RUnit))
      x <- state (freshPathFrom "hoist")
      let b = bindAt t x
      expr captures g (Let b t (Ret (VVal v RUnit)) (mk (SVar (bindScan b))))
  | otherwise = do
      env <- ask
      e' <- descendTyped env g (lamsV lam) (expr captures) e
      return $ case e' of
        -- Removing the last use of a capture changes what closure creation consumes.
        Proj p _ x b | Just y <- varPath (whole p), let free = fvE b, not (usedIn x free)
                           , S.notMember y captures || S.member y free -> b
        _ -> e'
  where
    lam ps r b = expr (fvA (Lam ps r b)) (lamGamma ps b g) b

-- bind deeply nested values first (C compilers limit the nesting of brackets)
hoistDeep :: VExpr -> Maybe (SVal, SVal -> VExpr)
hoistDeep expr
  = case expr of
      Ret v -> one v Ret
      Call f ts vs -> many vs (Call f ts)
      App f vs -> many vs (App f)
      Memoize c d k w -> one w (Memoize c d k)
      _ -> Nothing
  where
    one v k = do (w,mk) <- hoist (nestV 0 v)
                 return (w,k . mk)
    many vs k = case [(i,r) | (i,v) <- zip [0..] vs, Just r <- [hoist (nestV 0 v)]] of
                  ((i,(w,mk)):_) -> Just (w, \x -> k (take i vs ++ [mk x] ++ drop (i+1) vs))
                  [] -> Nothing

-- Track the depth and the first pointer we can hoist. Its replacement is always
-- a scan variable, even when the enclosing value has both parts.
data Nest a = Nest { depth :: Int, hoist :: Maybe (SVal, SVal -> a) }

rebuild :: (a -> b) -> Nest a -> Nest b
rebuild f (Nest n h) = Nest n (fmap (fmap (f .)) h)

children :: [Nest a] -> Nest a
children [] = Nest 0 Nothing
children ns = Nest (1 + maximum (map depth ns)) (listToMaybe (mapMaybe hoist ns))

nestV :: Int -> VVal -> Nest VVal
nestV d (VVal s RUnit) = rebuild (`VVal` RUnit) (nestS d s)
nestV _ (VVal SUnit r) = Nest (depthR r) Nothing
nestV d (VVal s r) = children [rebuild (`VVal` r) (nestS (d+1) s), Nest (depthR r) Nothing]

nestS :: Int -> SVal -> Nest SVal
nestS d v = case v of
  SInj i t w -> one (SInj i t) w
  STuple ws -> children [rebuild (\x -> STuple (take i ws ++ x : drop (i+1) ws)) (next w) | (i,w) <- zip [0..] ws]
  Ptr a w -> let ns = children [rebuild (Ptr a . mk) (nestV (d+1) u) | (u,mk) <- childrenA w]
             in if d >= 24 && depth ns > 8 then Nest (depth ns) (Just (v,id)) else ns
  Pack t ts w -> one (Pack t ts) w
  TyApp w ts -> one (`TyApp` ts) w
  Up w -> one Up w
  _ -> children []
  where
    next = nestS (d+1)
    one f w = children [rebuild f (next w)]

depthR :: RVal -> Int
depthR (RInj _ _ w) = 1 + depthR w
depthR (RTuple ws) = maximum (0 : map ((1+) . depthR) ws)
depthR _ = 0

childrenA :: AVal -> [(VVal, VVal -> AVal)]
childrenA v = case v of
  InjA i a w -> [(u,InjA i a . rebuild) | (u,rebuild) <- childrenA w]
  Fold a w -> [(u,Fold a . rebuild) | (u,rebuild) <- childrenA w]
  InjLazy d a w -> [(u,InjLazy d a . rebuild) | (u,rebuild) <- childrenA w]
  Box w -> [(w,Box)]
  OpenCon c ts ws -> [(w,\x -> OpenCon c ts (take i ws ++ [x] ++ drop (i+1) ws)) | (i,w) <- zip [0..] ws]
  BoxAt r w -> [(w,BoxAt r)]
  _ -> []

