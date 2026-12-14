-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{- Mutation of generated programs (see `Plan/FUZZ-PLAN.md`), to test the contract of
  `checkTypes` rather than only programs that are well-typed by construction.

  `mutate` applies 1–3 random local mutations of these kinds:

  - `mode`: flip a parameter of a function (in its signature and definition) or of a join point
    between owned and borrowed;
  - `variable`: replace a variable (a value or an operand) by another one that the definition
    binds, which may also duplicate a use;
  - `index`: change the index of an injection, an alternative or a projection;
  - `type argument`: replace a type argument of a call, `let glob` or jump.

  Most mutants are ill-typed, and the callers keep the ones that `checkTypes` accepts.
-}
module Mutate( mutate ) where

import qualified Data.Map as M
import Test.QuickCheck hiding ( Fun )
import Lidar
import Lidar.Traversal( Visit(..), descendE, descendA, bindersE, descendS, descendR, paramPaths )
import Shrink( contexts, splits )

-- Apply 1–3 mutations, and name their kinds.
mutate :: Program -> Gen (Program,[String])
mutate p0 = do k <- choose (1,3)
               go (k :: Int) p0 []
  where
    go 0 p ks = return (p, reverse ks)
    go k p ks = case [(kind, ms) | (kind, ms) <- mutants p, not (null ms)] of
                  [] -> return (p, reverse ks)
                  groups -> do (kind, ms) <- elements groups
                               p' <- elements ms
                               go (k-1) p' (kind : ks)

-- the mutants of a program, by kind
mutants :: Program -> [(String,[Program])]
mutants p
  = [ ("mode", paramModes p ++ inDefs (const joinModes))
    , ("variable", inDefs (\d -> variables (definedVars d)))
    , ("index", inDefs (const indices))
    , ("type argument", inDefs (const typeArgs)) ]
  where
    -- the mutants of each subexpression of each definition
    inDefs f = [ p{ progDefs = before ++ d{ defBody = plug e' } : after }
               | (before, d : after) <- splits (progDefs p)
               , (e, plug) <- contexts (defBody d)
               , e' <- f d e ]

-- the variables that a definition binds
definedVars :: Def -> [Path]
definedVars d = [x | DefFun{ defArgs = ps } <- [d], x <- paramPaths ps] ++ bindersE (defBody d)

flipMode :: Mode -> [Mode]
flipMode m = case m of
               Owned -> [Borrowed]
               Borrowed -> [Owned]
               Unique -> []

-- flip the mode of a parameter of a function, in its signature and its definition
paramModes :: Program -> [Program]
paramModes p
  = [ p{ progSigs = M.insert f (SigFun tvs (setAt i (m',t) ps) q r fip) (progSigs p)
       , progDefs = before ++ DefFun f dtvs (setAt i (x,m',t) as) dq dr body inl pa : after }
    | (before, DefFun f dtvs as dq dr body inl pa : after) <- splits (progDefs p)
    , Just (SigFun tvs ps q r fip) <- [M.lookup f (progSigs p)]
    , (i, (x,m,t)) <- zip [0 ..] as
    , m' <- flipMode m ]
  where setAt i y xs = take i xs ++ y : drop (i + 1) xs

-- flip the mode of a parameter of a join point
joinModes :: VExpr -> [VExpr]
joinModes e
  = case e of
      Join j tvs ps e1 e2 -> [ Join j tvs (before ++ (x,m',t) : after) e1 e2
                             | (before, (x,m,t) : after) <- splits ps, m' <- flipMode m ]
      _ -> []

-- replace an operand or a variable in a value of the expression (not of its subexpressions)
variables :: [Path] -> VExpr -> [VExpr]
variables xs e
  = mutations (\x -> Changes x [y | y <- xs, y /= x]) (changes varS varR) e
  where
    varS (SVar x) = [SVar y | y <- xs, y /= x]
    varS _ = []
    varR (RVar x) = [RVar y | y <- xs, y /= x]
    varR _ = []

-- change an index in the expression or its values
indices :: VExpr -> [VExpr]
indices e
  = here ++ mutations pure (changes indexS indexR) e
  where
    here = case e of
             CaseV v alts -> [CaseV v (b ++ (j,x,a) : c) | (b, (i,x,a) : c) <- splits alts, j <- others i (map fst3 alts)]
             CaseA z alts def -> [CaseA z (b ++ (j,x,a) : c) def | (b, (i,x,a) : c) <- splits alts, j <- [i-1, i+1], j >= 0]
             Proj v i x b -> [Proj v j x b | j <- [i-1, i+1], j >= 0]
             _ -> []
    fst3 (i,_,_) = i
    others i is = [j | j <- is, j /= i] ++ [maximum is + 1]

-- change the index of an injection
indexR :: RVal -> [RVal]
indexR (RInj i t w) = [RInj j t w | j <- [i-1, i+1], j >= 0]
indexR _ = []

indexS :: SVal -> [SVal]
indexS (SInj i t w) = [SInj j t w | j <- [i-1, i+1], j >= 0]
indexS (Ptr a w) = map (Ptr a) (indexA w)
  where
    indexA a = case a of
                 InjA i t v -> [InjA j t v | j <- [i-1, i+1], j >= 0]
                 Fold t v -> map (Fold t) (indexA v)
                 _ -> []
indexS _ = []

-- replace a type argument by another one of the same list or a fixed one
typeArgs :: VExpr -> [VExpr]
typeArgs e
  = case e of
      Call f tys vs -> [Call f tys' vs | tys' <- replaceOne tys]
      LetGlob x y tys b -> [LetGlob x y tys' b | tys' <- replaceOne tys]
      Jump j tys vs -> [Jump j tys' vs | tys' <- replaceOne tys]
      _ -> []
  where
    replaceOne tys = [b ++ t' : c | (b, t : c) <- splits tys, t' <- tys ++ [APrim PInt, AUnit, AAny], t' /= t]

-- Keep the original and all variants with exactly one changed site.
data Changes a = Changes a [a]

instance Functor Changes where
  fmap f (Changes x xs) = Changes (f x) (map f xs)

instance Applicative Changes where
  pure x = Changes x []
  Changes f fs <*> Changes x xs = Changes (f x) ([g x | g <- fs] ++ map f xs)

mutations :: (Path -> Changes Path) -> Visit Changes -> VExpr -> [VExpr]
mutations path visit e = case descendE path visit (\_ -> pure) e of
  Changes _ es -> es

changes :: (SVal -> [SVal]) -> (RVal -> [RVal]) -> Visit Changes
changes fs fr = go
  where
    go = Visit (atSite fs (descendS goA go)) (atSite fr (descendR go))
    goA = descendA pure goA go
    atSite f below v = case below v of
      Changes _ vs -> Changes v (f v ++ vs)
