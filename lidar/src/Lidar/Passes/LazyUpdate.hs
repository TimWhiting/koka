-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Lazy values under evaluation as cells (right after `Paths`).

  Koka evaluates a lazy type `T` (`Kind.Infer`) with private functions that pass the lazy
  value under evaluation `@lazy : T⟨B̄⟩*` around:
  - `T/lazy-eval-locked(@lazy, recurse)` matches on `@lazy` and passes it on to `T/lazy-C`
    in the branch of each lazy constructor `C` other than the indirection;
  - `T/lazy-C(@lazy, recurse, fields)` ends every branch in `memoize(@lazy, v)`, which
    elaboration makes an indirection to v (`memoize @lazy (delay (inj_ind v))`, by
    `[memoize-ptr]`), or, where Koka's sizes allow it, in a call
    `T/lazy-C'(@lazy, recurse, fields')`.
  Here the lazy value becomes a cell (`[lock]`): `lazy-eval-locked` locks it in the branch
  of each such constructor (on the `delay` side of its match, see `FromCore.lazyCase`), and
  every `lazy-C` takes it as a cell `cell_|V_C|⟨T⟨ā⟩⟩`. An
  expression in the scope of a cell `c : cell_n⟨T⟨B̄⟩⟩` must consume it:
  - the indirection to `K(v)` (`memoize c (delay (inj_ind K(v)))`) writes K over the cell
    (`[memoize]`, on its side of the lazy sum) if K is a box with `|V_K| ≤ n`, and otherwise,
    like the indirection to any other value, frees the cell or writes the indirection over it
    (`indirect`);
  - a call `lazy-C'(c, recurse, v̄)` passes the cell on if `|V_C'| ≤ n` (by our sizes, which
    may differ from Koka's), and otherwise becomes an indirection to a new thunk `C'(v̄)`,
    which `lazy-whnf` goes on to evaluate;
  - a jump passes the cell on, and the parameter of the join point becomes a cell of the
    smallest size passed (Koka inlines `lazy-C` into `lazy-eval-locked` as a join point); a
    join point that captures a cell, or the lazy value of `lazy-eval-locked`, takes it as a
    parameter instead;
  - a branch without the cell is the thunks of a match on a forced value, which are
    `unreachable` (`[unreachable]` consumes the cell).
  Any other use of a cell is an error (and `CheckLinear` rejects any other `memoize`). The functions are
  found by `Kind.Infer`'s naming (`lazyName`). `Paths` has already named the binders of a lock
  as `[lock]` requires: the box `y.fold.delay.injⱼ` of the lazy value `y`, and its contents
  `y.fold.delay.injⱼ.contents`. Elaboration has made Koka's tests of WHNF `[if-whnf]`
  (`Elab.Lazy.whnfTests`).
-}
module Lidar.Passes.LazyUpdate( lazyUpdateProgram ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Data.Functor.Const( Const(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Types( posField )
import Lidar.Build( padFields, packFields )
import Lidar.Passes.Common( NameSupply, Replacement(Rename), freshFor, freshPathFrom, perDef, substE, substJump )
import Lidar.Traversal( varPath, Visit(..), child, descendE, fvE, fvV, lamsV, visitV, scanBind, contentsOf )
import Lidar.Pretty( ppr )
import Lidar.Env( Env(..), LazyInfo(..), envOf, dataBody, reuseSize, lazySides, M, asks, evalM, gets, liftE, local, modify, state )

-- the lazy value of `lazy-eval-locked` and its type
data LEnv = LEnv{ leEnv :: Env, leInfo :: LazyInfo, leLocked :: Maybe (Path,AType) }

-- fresh names, and the smallest cell passed to each parameter of a join point
type L = M LEnv (NameSupply, M.Map Name (M.Map Int Int))

-- the cells that an expression consumes, with their size and type
type Cells = M.Map Path (Int,AType)

fresh :: String -> L Path
fresh s = state (\(ns,js) -> let (x,ns') = freshPathFrom ("lz" ++ s) ns in (x,(ns',js)))

lazyUpdateProgram :: LazyInfo -> Program -> (Program,[String])
lazyUpdateProgram info prog
  = let (prog',errs) = perDef (\d -> evalM (lazyDef d) (LEnv (envOf prog) info Nothing) (freshFor d, M.empty)) prog
        cells = M.fromList [(f,c) | DefFun f _ ((_,_,c@(VType SCell{} (RProd []))):_) _ _ _ _ _ <- progDefs prog']
    in (prog'{ progSigs = M.mapWithKey (withCell cells) (progSigs prog) }, errs)
  where
    withCell cells f sig
      = case (M.lookup f cells, sig) of
          (Just c, SigFun tvs ((m,_):ps) q r fip) -> SigFun tvs ((m,c):ps) q r fip
          _ -> sig

-- the first parameter of a `lazy-C` function is the cell of its constructor, and the first
-- parameter of `lazy-eval-locked` is the lazy value that it locks
lazyDef :: Def -> L Def
lazyDef def
  = do info <- asks leInfo
       case def of
         DefFun{ defName = f, defArgs = (x,m,t):ps, defBody = body }
           | Just (_,n,_) <- M.lookup f (lzCons info)
           -> case t of
                VType (SPtr a@(ACon tc _)) (RProd []) | M.member tc (lzIndirect info)
                  -> (\body' -> def{ defArgs = (x,m,VType (SCell n a) (RProd [])):ps, defBody = body' }) <$> cellE (M.singleton (bindScan x) (n,a)) body
                _ -> fail ("a lazy constructor function whose first parameter is not a lazy value: " ++ show x)
           | S.member f (lzLocked info), VType (SPtr a) (RProd []) <- t
           -> (\body' -> def{ defBody = body' }) <$> local (\le -> le{ leLocked = Just (bindScan x,a) }) (cellE M.empty body)
         _ -> (\body -> def{ defBody = body }) <$> cellE M.empty (defBody def)

-- An expression that consumes the cells `cs` (see the top).
cellE :: Cells -> VExpr -> L VExpr
cellE _ expr@Unreachable{}
  = return expr
cellE cs expr
  | (c:_) <- [c | c <- M.keys cs, S.notMember c (fvE expr)]
  = fail ("the cell " ++ show c ++ " is not filled")
cellE cs expr
  = do locked <- asks leLocked
       cons <- asks (lzCons . leInfo)
       case expr of
         Deref (SVar x) y (Unfold y' z (IfWhnf z' (s,e1) (l,CaseA l' alts def)))
           | Just (x',a) <- locked, x == x', y' == y, z' == z, l' == l, M.null cs
           -> do ind <- indirectOf a
                 (thunks,_) <- sidesOf a
                 let lockAlt (i,b,e)
                       | i /= ind, Just (ABox w) <- lookup i thunks
                       = do n <- liftE (reuseSize w)
                            (,,) i b <$> lock (x,n,a) b e
                       | otherwise = (,,) i b <$> cellE cs e
                 e1' <- cellE cs e1
                 alts' <- mapM lockAlt alts
                 def' <- traverse (\(u,e) -> (,) u <$> cellE cs e) def
                 return (Deref (SVar x) y (Unfold y z (IfWhnf z (s,e1') (l,CaseA l alts' def'))))
         Memoize (SVar c) Delay i v
           | Just (n,a) <- M.lookup c cs, M.size cs == 1, S.notMember c (fvV v)
           -> do ind <- indirectOf a
                 if i == ind then visitV cellV v >>= memoize c n a
                   else fail ("memoizing alternative " ++ show i ++ " of a value under evaluation, which is not the indirection")
         Call f ts (v0 : vs)
           | Just c <- varPath v0, Just (k,m,fs) <- M.lookup f cons, Just (n,a) <- M.lookup c cs, M.size cs == 1, S.notMember c (S.unions (map fvV vs))
           -> do vs' <- mapM (visitV cellV) vs
                 if m <= n then return (Call f ts (VVal (SVar c) RUnit : vs'))
                   else do let fields = padFields fs (drop 1 vs')   -- without `recurse`
                           let w = packFields (zip (map posField [0..]) fs) fields
                           con <- conValue a k w
                           indirect c a con
         Jump j ts vs
           -> do let passed = [(i,c) | (i,v) <- zip [0..] vs, Just c <- [varPath v], M.member c cs]
                 if length passed /= M.size cs || not (S.disjoint (M.keysSet cs) (S.unions [fvV v | (i,v) <- zip [0..] vs, i `notElem` map fst passed]))
                   then fail ("jump to " ++ show j ++ " with a cell that is not a parameter")
                   else do modify (\(ns,js) -> (ns, M.insertWith (M.unionWith min) j (M.fromList [(i,fst (cs M.! c)) | (i,c) <- passed]) js))
                           Jump j ts <$> mapM (visitV cellV) vs
         Let x t e1 e2
           -> let (cs1,cs2) = M.partitionWithKey (\c _ -> S.member c (fvE e1)) cs
              in Let x t <$> cellE cs1 e1 <*> cellE cs2 e2
         -- a cell or locked value that the join point captures becomes a parameter, which its
         -- jumps pass on
         Join j tvs ps e1 e2
           | captured@(_:_) <- filter ((`S.member` fvE e1) . fst) ([(c,a) | (c,(_,a)) <- M.toList cs] ++ maybe [] pure locked)
           -> do params <- mapM (\(c,a) -> (\c' -> (c,c',a)) <$> fresh "cell") captured
                 let rename y = lookup y [(c,Rename c') | (c,c',_) <- params]
                     ps' = ps ++ [(scanBind c',Owned,VType (SPtr a) (RProd [])) | (_,c',a) <- params]
                     e2' = substJump j (\ts vs -> Jump j ts (vs ++ [VVal (SVar c) RUnit | (c,_,_) <- params])) e2
                 cellE cs (Join j tvs ps' (substE rename e1) e2')
         -- the jumps come first, and give the parameters that are cells
         Join j tvs ps e1 e2
           -> do e2' <- cellE cs e2
                 sizes <- gets (M.findWithDefault M.empty j . snd)
                 ps' <- mapM (\(i,(x,m,t)) -> case (M.lookup i sizes, t) of
                                               (Nothing,_) -> return (x,m,t)
                                               (Just n,VType (SPtr a) (RProd [])) -> return (x,m,VType (SCell n a) (RProd []))
                                               (Just _,_) -> fail ("a cell passed to a parameter of " ++ show j ++ " that is not a pointer"))
                             (zip [0 :: Int ..] ps)
                 e1' <- cellE (M.fromList [(bindScan x,(n,a)) | (x,_,VType (SCell n a) (RProd [])) <- ps']) e1
                 return (Join j tvs ps' e1' e2')
         _ | not (S.disjoint (M.keysSet cs) (operands expr)) -> fail ("unexpected use of a cell in " ++ ppr expr)
           | otherwise -> descendE pure cellV (\_ e -> cellE cs e) expr
  where
    operands e = getConst (descendE (Const . S.singleton) (Inspect fvV) (\_ _ -> Const S.empty) e)

-- Lock the box `b` of a lazy alternative of the lazy value `x` in `e`, whose uses of `x` become
-- uses of the cell `b.credit`. The box is a descendant of `x`, so only `x` itself is renamed.
lock :: (Path,Int,AType) -> Path -> VExpr -> L VExpr
lock (x,n,a) b e
  = do let c = child b SCredit
           body = case e of
                    Unbox b' _ e' | b' == b -> e'
                    _ -> e
       body' <- cellE (M.singleton c (n,a)) (substE (\y -> if y == x then Just (Rename c) else Nothing) body)
       return (Unbox b (contentsOf b) (Lock b body'))

-- the lambdas in a value have no cells
cellV :: Visit L
cellV = lamsV (\_ _ -> cellE M.empty)

-- the indirection to `v` in the cell `c`: write the constructor of `v` over the cell if it fits
memoize :: Path -> Int -> AType -> VVal -> L VExpr
memoize c n a v
  = do (thunks,strict) <- sidesOf a
       case v of
         VVal (Ptr _ (Fold _ (InjLazy d _ (InjA k _ (Box w))))) RUnit
           | Just (ABox s) <- lookup k (case d of Whnf -> strict; Delay -> thunks), Right m <- reuseSize s, m <= n
           -> return (Memoize (SVar c) d k w)
         _ -> indirect c a v

-- `indirect c v`: free the cell if it is unique, and otherwise write an indirection to `v` over it
indirect :: Path -> AType -> VVal -> L VExpr
indirect c a v
  = do i <- indirectOf a
       r <- fresh "r"
       p <- fresh "p"
       let result = VVal (SVar r) RUnit
       return (Let (scanBind r) (VType (SPtr a) (RProd [])) (Ret v)
                (IfUnique c (Free c (Ret result))
                            (Let (scanBind p) (VType (SPtr a) (RProd [])) (Memoize (SVar c) Delay i result) (Ret result))))

-- the lazy constructor with tag k and fields v̄ at the type of a cell
conValue :: AType -> Int -> VVal -> L VVal
conValue a k w
  = do env <- asks leEnv
       b <- liftE (dataBody env a)
       (thunks,_) <- sidesOf a
       case lookup k thunks of
         Just (ABox (VType SExists{} _)) -> existential
         Just (ABox _) -> return (VVal (Ptr a (Fold a (InjLazy Delay b (InjA k (ASum thunks) (Box w))))) RUnit)
         _ -> fail ("no lazy constructor " ++ show k ++ " in " ++ ppr (A a))

  where
    existential = fail ("a lazy constructor with existential fields: " ++ ppr (A a))

-- the thunks and the strict alternatives of a lazy type
sidesOf :: AType -> L ([(Int,AType)],[(Int,AType)])
sidesOf a
  = do env <- asks leEnv
       liftE (lazySides env a)

-- the tag of the indirection of a lazy type
indirectOf :: AType -> L Int
indirectOf a
  = do inds <- asks (lzIndirect . leInfo)
       case a of
         ACon n _ | Just i <- M.lookup n inds -> return i
         _ -> fail ("not a lazy type: " ++ ppr (A a))
