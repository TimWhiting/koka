-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------

{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
{- Linearity checker for programs after Perceus.

  Variables of a trivial type (without pointers, also through named types: `trivialTy`) are
  unrestricted, as are their descendants, even through an unchecked cast (`trivialVarIn`).
  Every other variable is a path (see `Syntax.Path`) and has the mode of its owner, the longest variable on its path that is a
  root (or, in the body of a join point, a variable it captures). An owned root holds one
  reference, which must be consumed exactly once on every path; a borrowed root (a borrowed
  parameter, or a binder of a destructuring of a value that is not a variable) holds a
  reference that may only be inspected.

  The variables one step below a variable are its children: a reference to a variable is one
  reference to each of its children (all fields of a product, the contents and the credit of a
  box, and the only child at any other step), so consuming a child takes it out of its parent,
  and a parent is consumed once all of its children are. The binder of `[deref]`, `[unfold]`,
  `[case-a]` or `[split-a]` of a boxed value is the pointer of its scrutinee, and that of
  `[unpack]` is its scrutinee, so consuming or testing it consumes or tests the scrutinee (`key`). So does a child whose
  siblings are of a trivial type, which is determined from the type of the parent: a `[case-open]`
  binds only its fields, not the product around them. In an alternative whose binder of a trivial type is all of
  the scrutinee (`Nothing`), the scrutinee needs no references: its net count is free to agree with
  the other returning alternatives or, when they all prove it trivial, with its enclosing scope.
  A destructuring of a variable therefore needs no mode: it only reads the scrutinee, and its alternatives consume the children
  they take over. `Unscalar` copies the raw part into an unrestricted root. The parts `z.scan`
  and `z.raw` that `Unbox` binds are children of the box, but only `z.scan` holds references:
  `z.raw`, as every variable of a raw type, is unrestricted. The binders of a destructuring of a value that is
  not a variable are borrowed roots, which borrow the variables of the value for the whole
  alternative.

  `dup x` gives `x` one more reference under the same name, so a variable may hold several:
  the references are counted (`Counts`), where a reference to a variable stands for one to
  each of its children (`refine`). After `dup z.left; drop z`, for example, `z.left` still holds
  a reference, and so does `z.left` after a `let` that consumes the other children of `z`.

  The binder of `[let-glob]` is a borrowed root whose blocks are never counted: it and the
  variables below it with the same blocks are persistent (`persistent`), so their uses need no
  references (an owned use needs no `dup`), and a dup, a drop or a unique use of them is an
  error. They are borrowed owners, also in closures and join points that capture them
  (`ownerOf`), so the contents of their boxes are borrowed children.

  A unique variable is owned and holds the only reference to its block, so `Destruct` may
  take its contents and keep its block as a credit: it splits `z` into its contents and its
  block `z.credit`, which the body consumes as the children of `z` (`z` itself is out of
  scope). `CopyCredit` only reads the block of `z` and binds a copy of it as a new root;
  `ReuseBox` consumes `t` like `Drop` after a dup of its contents, and binds its block as a
  new root. `Lock`
  is checked like `Destruct`, but needs an owned box, and its block is a cell. A cell is
  linear: it is owned and not trivial, so it must be consumed (as `Check` rejects a dup or a
  drop of it, by `memoize`, a uniqueness test or a call or jump). A token is linear too.
  An owned variable is unique in the first branch of `IfUnique`; unique parameters and a
  `let` whose bound expression has a unique result are unique too, and so are the binders
  that are the pointer of a unique variable (`key`). An expression has a unique result (its result mode `q`, which
  follows the join points in scope) if it returns a unique value (a unique variable or a fresh
  context), appends or copies a context, calls a function with a unique result, or is
  `ret (pure null)`, in every tail position (the dummy is unique enough).
  The body of a definition has the definition's result mode. A context is plugged or appended only
  through a unique value. Any borrowed use of a unique variable, or of a variable on its path,
  may duplicate the reference, after which it is only owned.

  The check is bottom-up: a term gives the references it consumes (negative for those it
  creates with `dup`), the references that must exist before it (a consumed or inspected
  variable needs one), and the variables it borrows and consumes as unique (`Use`).
  The variables below an alternative of a destructuring exist only in it, and those below
  different alternatives of a variable are the same parts of it, so the references that an
  alternative needs below it count, outside it, as references to the scrutinee (`liftPeak`).
  Sequencing (`andThen`) adds them up and rejects a unique use after a borrowed one. Branches
  must consume the same references. A root must be consumed once in its scope (a borrowed one
  not at all), it must never be needed when no reference is left, and only a unique one may
  be consumed as unique (`leave`). A term whose every path ends in `unreachable` diverges: it
  counts as consuming every reference it does not use, so it need not consume its roots. A
  jump to a join point whose body diverges diverges as well.

  The body of a join point is checked like the body of a function whose parameters include
  the variables it captures, including those of the join points it jumps to: unique if the
  body uses them as unique, borrowed if the body does not consume them (a join point is not
  recursive and runs in the scope of its definition), and owned otherwise, with as many
  references as the body consumes (Γ_c is a multiset). Each jump must also supply the body's
  peak demand, which can include additional borrowed references. The jumps use the captures
  in the same way, so a `let` before the join point is unique if the body uses its variable as
  unique. A recursive join point captures its variables only borrowed, as its body may run
  any number of times. A jump is checked like a call that also passes the captured variables.
  A uniqueness test leaves no use for the jump to repeat, so it needs a capture that is owned
  where the join point is defined.

  Descriptions need no check here: a root is bound only once in a definition (`CheckTypes`)
  and the variables at its paths always denote its descendants, so a name in a description denotes
  the same value everywhere. Only a jump binds variables again, the parameters of its join
  point, which descriptions in their types do not name (`[join]`), and descriptions do not
  cross definitions, as signatures of functions and closures carry none (`Query.signature`).

  This checks the modes of the typing rules in `Syntax` (the types are checked by `Check`).
  Keep it in sync with the rules: a change here must be reflected there, and vice versa.
-}
module Lidar.Passes.CheckLinear( checkLinear ) where

import qualified Data.Map as M
import qualified Data.Set as S
import Control.Monad( unless, when, forM_, foldM )
import Data.Functor.Const( Const(..) )
import Lidar.Name
import Lidar.Syntax
import Lidar.Traversal( bindersE, varPath, Visit(..), child, descendV, destructAOf, destructVOf, dsAlts, dsScrut, fieldsAt, fvA
                      , joinCaptures, joinRecCaptures, sameBlock, sibling, stepsFrom, within, owning, bindPaths, bindTys
                      , paramPaths )
import Lidar.Types( checkDupType, prodV, scanPart, varType )
import Lidar.Passes.Common( paramModes, prefixes, resultMode, trivialTy, trivialVarIn )
import Lidar.Env( Env(..), envOf, M, ask, evalM, get, gets, liftE, local, modify )
import Lidar.Query( Gamma, bindAll, bindParams, sortedTy, borrowedVars, inferV, globType, inferA, inferVar, altTypes, destructGamma, copyCreditGamma, reuseBoxGamma, allocCreditGamma, lockGamma, uniqueGamma )

-- A join capture may be passed even as unique, so its uses are checked as if it were
-- (`ownerMode`): the jump then makes the same use of it in the enclosing scope. Keep its
-- enclosing mode as well for the checks that leave no use behind for the jump: it determines
-- whether a uniqueness test of it is allowed.
data Owner = Bound Mode | Capture Mode

enclosingMode :: Owner -> Mode
enclosingMode (Bound m) = m
enclosingMode (Capture m) = m

type Owners = M.Map Path Owner

-- the children recorded where a destructuring binds a child of their parent: those of a
-- trivial type, and the fields of each product. A path denotes the same child in the whole
-- definition (see `Syntax.Path`), except below a cast, which another alternative can cast to
-- another type, so each destructuring records its children again (`record`). Also the roots
-- bound by `[let-glob]` (see `persistent`).
data Children = Children{ chTrivial :: S.Set Path, chFields :: M.Map Path [Path], chPersistent :: S.Set Name, chParts :: M.Map Path [Path] }

-- The slot reads (`[part]`) of each owner in a definition, and a sentinel for the rest of its block.
-- A slot read is never all of its owner, and two reads are siblings, so that a count of the owner is split across all of them.
partsOf :: VExpr -> M.Map Path [Path]
partsOf body
  = M.mapWithKey (\z ps -> child z (SPart (-1)) : ps) (M.fromListWith (++) [(Path x (init ss),[p]) | p@(Path x ss@(_:_)) <- bindersE body, SPart _ <- [last ss]])

-- record whether paths are of a trivial type, and the fields of products
record :: [(Path,Bool)] -> [(Path,[Path])] -> Children -> Children
record trivial fields tr
  = tr{ chTrivial = foldl' (\s (p,b) -> (if b then S.insert else S.delete) p s) (chTrivial tr) trivial
      , chFields = M.union (M.fromList fields) (chFields tr) }

-- A variable below a root bound by `[let-glob]`, at steps that keep its blocks (`sameBlock`), is
-- persistent: its uses need no references, and it is never duplicated, dropped or used as
-- unique. The other variables below such a root are borrowed children (`ownerOf`).
persistent :: Children -> Path -> Bool
persistent tr (Path r ss) = S.member r (chPersistent tr) && all sameBlock ss

-- the mode of an owner: a persistent one is borrowed, also where a closure or join point
-- captures it
ownerOf :: Children -> Path -> Mode -> Mode
ownerOf tr p m = if persistent tr p then Borrowed else m

-- numbers of references to variables (`key`) that do not overlap, without zeros; a reference
-- to a variable is one to each of its children (`refine`)
type Counts = M.Map Path Int

-- How a term uses variables: the references it consumes (negative for those it creates with
-- `dup`), the references that must exist before it (a consumed or inspected variable needs
-- one), the variables that it borrows and that it consumes as unique, and whether every path
-- ends in `unreachable`, which consumes all other references (`uDiverges`).
-- uTrivial marks paths (with 1) that hold no runtime references on every return.
-- Their net counts are unconstrained and omitted from uNet. Their peaks still count
-- accesses before the test, including those on alternatives that diverge.
data Use = Use{ uNet :: Counts, uPeak :: Counts, uTrivial :: Counts, uBorrowed :: S.Set Path, uUnique :: S.Set Path, uDiverges :: Bool }

-- The owners in scope and the scrutinees known to be trivial in this alternative.
data LinearEnv = LinearEnv{ owners :: Owners, trivialScruts :: [Path] }

type L a = M LinearEnv Children a

-- the modes of the parameters of the join points in scope, the variables they capture with
-- their modes, the body's entry demand, paths known trivial on return, and divergence
data JoinUse = JoinUse{ joinVars :: S.Set Path, joinModes :: [Mode], joinArgs :: [(Path,Mode)], joinEffect :: Use }
type Joins = M.Map Name JoinUse

checkLinear :: Program -> [String]
checkLinear prog
  = [show (defName d) ++ ": " ++ err | d <- progDefs prog, Left err <- [checkDef (envOf prog) d]]

checkDef :: Env -> Def -> Either String ()
checkDef env def
  = case def of
      DefFun _ _ args q _ body _ _
        -> run (bindParams args M.empty) (params env args) q body
      DefVal _ _ _ _ body -> run M.empty [] Owned body
  where
    run g ps q body = evalM (closed ps (checkE env g M.empty q body)) (LinearEnv M.empty []) (Children S.empty M.empty S.empty (partsOf body))

-- the parameters that are not of a trivial type
params :: Env -> [(Bind,Mode,VType)] -> [(Path,Mode)]
params env ps = [(y,m) | (x,m,t) <- ps, (y,ty) <- bindTys x t, not (trivialTy env ty)]

-- The product that a destructuring of `z` with binders `bs` takes apart, with its type: `z`
-- for a projection, and `z.C`, the scan parts of the fields of the binders, for `[case-open]`
-- with several fields (their raw parts are roots).
destructed :: Gamma -> Path -> [(Path,Ty)] -> Maybe (Path,VType)
destructed g z@(Path _ zs) bs
  = case (M.lookup z g >>= varType, [(c,s) | (Path _ ss,S s) <- bs, SOpen c : _ : _ <- [drop (length zs) ss]]) of
      (Just t, _) -> Just (z,t)
      (_, fs@((c,_):_)) -> Just (child z (SOpen c), prodV [VType s (RProd []) | (_,s) <- fs])
      _ -> Nothing

-- references

-- the other children of the parent of a variable that are not of a trivial type
siblingsOf :: Children -> Path -> [Path]
siblingsOf tr p@(Path x ss@(_:_))
  = [q | q <- others, S.notMember q (chTrivial tr)]
  where
    parent = Path x (init ss)
    others = case last ss of
               SField _ _ -> [q | q <- M.findWithDefault [] parent (chFields tr), q /= p]
               SPart _ -> [q | q <- M.findWithDefault [] parent (chParts tr), q /= p]
               s -> [child parent t | Just t <- [sibling s]]
siblingsOf _ _ = []

-- A child without siblings (that are not of a trivial type) is all of its parent, so a use of
-- it is a use of the parent: references are counted for the parent.
key :: Children -> Path -> Path
key tr p@(Path x ss)
  | not (null ss), null (siblingsOf tr p) = key tr (Path x (init ss))
  | otherwise = p

keyOf :: Path -> L Path
keyOf x = gets (\tr -> key tr x)

-- Counts never overlap: no count is for a path below another. A path comes right after its
-- prefixes, as every path between them has the same prefix, so the only count above a path
-- `q` is the largest one before it, and the counts below `q` come right after it. This lets
-- `insertCount` resolve the overlaps an insertion would create in O(log n), plus the counts
-- below the new path.

-- Add `n` references to `k`: a count above `k` is split toward it, and the references to `k`
-- are split toward the counts below it.
insertCount :: Children -> Path -> Int -> Counts -> Counts
insertCount tr k n m
  | n == 0 = m
  | otherwise
  = case M.lookupLT k m of
      Just (a,c) | k `within` a -> add k n (foldl' (flip (uncurry add)) (M.delete a m) (split tr a c [k]))
      _ -> foldl' (flip (uncurry add)) m (split tr k n (M.keys (below k m)))
  where
    add p x = M.alter (\c -> let c' = maybe x (+ x) c in if c' == 0 then Nothing else Just c') p

-- counts from references to paths that can overlap
fromCounts :: Children -> [(Path,Int)] -> Counts
fromCounts tr = foldl' (\m (p,n) -> insertCount tr p n m) M.empty

-- the references to `k`, which a count above it includes
count :: Counts -> Path -> Int
count m k = case M.lookupLE k m of
              Just (p,n) | k `within` p -> n
              _ -> 0

-- Count the references to a variable with one of the `keys` below it as references to its
-- children. One lookup per key, so `keys` should be the smaller side.
refine :: Children -> [Path] -> Counts -> Counts
refine tr keys m = foldl' step m keys
  where
    step m' q = case M.lookupLT q m' of
                  Just (p,n) | q `within` p -> foldl' (\m'' (r,x) -> insertCount tr r x m'') (M.delete p m') (split tr p n [q])
                  _ -> m'

-- `refine` of a small `m` by the paths of `big`: for each count, a range query for the paths
-- below it (they come right after it)
refineFrom :: Children -> M.Map Path a -> Counts -> Counts
refineFrom tr big m
  = fromCounts tr (concat [split tr p n (M.keys (below p big)) | (p,n) <- M.toList m])

-- the entries of `m` strictly below `p`
below :: Path -> M.Map Path a -> M.Map Path a
below p = M.takeWhileAntitone (`within` p) . M.dropWhileAntitone (<= p)

-- `n` references to `p` as references to the children on the way to each path `qs` below it.
-- The paths are grouped by their child of `p` once, as products can have hundreds of fields.
split :: Children -> Path -> Int -> [Path] -> [(Path,Int)]
split tr p n qs
  = case [(s,q) | q <- qs, q `within` p, s:_ <- [stepsFrom p q]] of
      [] -> [(p,n)]
      sqs@((s,_):_) -> concat [ maybe [(key tr c,n)] (split tr c n) (M.lookup t byStep)
                              | c <- child p s : siblingsOf tr (child p s), t <- stepsFrom p c ]
        where byStep = M.fromListWith (++) [(t,[q]) | (t,q) <- sqs]

-- The counts `f a1 a2 b1 b2` at each variable, from the counts of the small side `(a1,a2)`
-- and the large side `(b1,b2)`, where `f` gives `b1` wherever `a1` and `a2` have none. Only
-- the variables of the small side change, so this costs O(s · log b) for the sizes `s` and `b`
-- of the two sides, plus the paths of the large side below a path of the small one. The small
-- side is refined by the paths of the large side below it and by its own, then the large side
-- by the result. Each result replaces the count at its path through `insertCount`.
pointwise :: Children -> (Int -> Bool) -> (Int -> Int -> Int -> Int -> Int) -> (Counts,Counts) -> (Counts,Counts) -> Counts
pointwise tr keep f (a1,a2) (b1,b2)
  = foldl' at b1' (S.toList ks)
  where
    inBig = refineFrom tr b1 . refineFrom tr b2
    (a1s,a2s) = (inBig a1, inBig a2)
    a1' = refine tr (M.keys a2s) a1s
    a2' = refine tr (M.keys a1s) a2s
    ks = S.union (M.keysSet a1') (M.keysSet a2')
    b1' = refine tr (S.toList ks) b1
    b2' = refine tr (S.toList ks) b2
    at m k = let v = f (count a1' k) (count a2' k) (count b1' k) (count b2' k)
             in insertCount tr k ((if keep v then v else 0) - count m k) m

-- the smaller and the larger of two counts
bySize :: Counts -> Counts -> (Counts,Counts)
bySize a b = if M.size a <= M.size b then (a,b) else (b,a)

-- Count the references to all children of a variable as references to the variable. Like
-- `[own-pair]` and `[own-child]` of the paper, read bottom-up, this happens only where a
-- destructuring binds the children, so that alternatives that take a variable apart differently
-- agree on it.
rollUp :: Children -> Counts -> Counts
rollUp tr m
  = case [(p,qs,n) | (p,n) <- M.toList m, let qs = siblingsOf tr p, not (null qs), all ((== Just n) . (`M.lookup` m)) qs] of
      ((p@(Path x ss),qs,n):_) -> rollUp tr (insertCount tr (key tr (Path x (init ss))) n (foldr M.delete m (p:qs)))
      [] -> m

-- The steps to an alternative of a variable: the variables below one exist only in it.
alternative :: Step -> Bool
alternative s
  = case s of
      SInjV{} -> True
      SInjA{} -> True
      SRest{} -> True
      SLo{} -> True
      SHi{} -> True
      SWhnf -> True
      SDelay -> True
      SOpen{} -> True
      SSome -> True
      SField{} -> False
      SPart{} -> False
      SPack -> False
      SDeref -> False
      SCast -> False
      SFold -> False
      SScan -> False
      SRaw -> False
      SCredit -> False

-- The references needed at and below the alternative `a` of a variable, as references needed at
-- its key, the scrutinee's. No term outside the alternative names the variables below it, so
-- there each has as many references as the scrutinee, but `split` would take them for parts
-- other than those below another alternative of the scrutinee, which are the same.
liftPeak :: Children -> Path -> Counts -> Counts
liftPeak tr a m
  = case M.elems inA of
      [] -> m
      ns -> upper tr (M.difference m inA) (M.singleton (key tr a) (maximum ns))
  where
    inA = M.takeWhileAntitone (`within` a) (M.dropWhileAntitone (< a) m)

plus :: Children -> Counts -> Counts -> Counts
plus tr a b = pointwise tr (/= 0) (\x _ y _ -> x + y) (s,M.empty) (l,M.empty)
  where (s,l) = bySize a b

minus :: Children -> Counts -> Counts -> Counts
minus tr a b = plus tr a (M.map negate b)

-- the larger number of references to each variable (a missing one is 0) of two counts that
-- are not negative
upper :: Children -> Counts -> Counts -> Counts
upper tr a b = pointwise tr (> 0) (\x _ y _ -> max x y) (s,M.empty) (l,M.empty)
  where (s,l) = bySize a b

-- Restrict counts to marked paths. The mark is 1, so multiplication selects the
-- count there and gives zero elsewhere, splitting overlapping paths as in plus.
onPaths :: Children -> Counts -> Counts -> Counts
onPaths tr mask counts = pointwise tr (/= 0) (\x _ _ y -> x * y) (s,M.empty) (M.empty,l)
  where (s,l) = bySize mask counts

without :: Children -> Counts -> Counts -> Counts
without tr mask counts
  | M.null mask = counts
  | otherwise = minus tr counts (onPaths tr mask counts)

-- uses

noUse :: Use
noUse = Use M.empty M.empty M.empty S.empty S.empty False

-- `u1` is evaluated before `u2`
andThen :: Use -> Use -> L Use
andThen u1 _ | uDiverges u1 = return u1
andThen u1 u2
  = do forM_ (S.toList (uUnique u2)) $ \p ->
         when (any (`S.member` uBorrowed u1) (p : prefixes p))
           (fail ("unique use of a variable after a borrowed use: " ++ show p))
       tr <- get
       let trivial = upper tr (uTrivial u1) (uTrivial u2)
           net = plus tr (without tr (uTrivial u2) (uNet u1)) (without tr (uTrivial u1) (uNet u2))
           peak = neededBefore tr u1 (without tr (uTrivial u1) (uPeak u2))
       return (Use net peak trivial
                   (S.union (uBorrowed u1) (uBorrowed u2)) (S.union (uUnique u1) (uUnique u2))
                   (uDiverges u2))

-- The references needed before a term with a continuation needing `after` references.
-- Where the continuation needs none, the term's peak suffices, since its net is at
-- most its peak.
neededBefore :: Children -> Use -> Counts -> Counts
neededBefore tr u after
  | M.size (uNet u) + M.size (uPeak u) <= M.size after
  = pointwise tr (> 0) (\n p a _ -> max p (n + a)) (uNet u,uPeak u) (after,M.empty)
  | otherwise
  = pointwise tr (> 0) (\a _ p n -> max p (n + a)) (after,M.empty) (uPeak u,uNet u)

-- the uses of terms that are evaluated in order
uses :: [L Use] -> L Use
uses = foldM (\u c -> c >>= andThen u) noUse

-- a term is evaluated before another
before :: L Use -> L Use -> L Use
before c1 c2 = uses [c1,c2]

-- Every returning branch must consume the same references. A scrutinee known to
-- be trivial has none, even when one branch consumes a product containing it.
branches :: [Use] -> L Use
branches us
  = do tr <- get
       trivial <- trivialScruts <$> ask
       let merge (net,free) u = do
             let fixedLeft = without tr (uTrivial u) net
                 fixedRight = without tr free (uNet u)
                 relevant = M.filterWithKey (\p _ -> not (any (p `within`) trivial)) . refine tr trivial
             unless (M.null (relevant (minus tr fixedLeft fixedRight)))
               (fail ("branches consume different variables: " ++ show (M.toList net) ++ " vs. " ++ show (M.toList (uNet u))))
             -- Keep the first branch's fixed counts and fill its free paths from this branch.
             return (plus tr net (onPaths tr free (uNet u)), onPaths tr free (uTrivial u))
           returning = filter (not . uDiverges) us
       (net,free) <- case returning of
         u:rest -> foldM merge (uNet u,uTrivial u) rest
         -- A diverging join still captures references consumed before it diverges.
         [] -> return (foldr (upper tr . M.filter (> 0) . uNet) M.empty us,M.empty)
       return (Use net (foldr (upper tr . uPeak) M.empty us) free (S.unions (map uBorrowed us))
                   (S.unions (map uUnique us)) (null returning && not (null us)))

-- Leaving the scope of owners with their mode: an owned one must be consumed once (as unique
-- only if it is unique), unless the use diverges, and a borrowed one not at all, and neither
-- may be needed when no reference is left. An owner given several times holds as many
-- references.
leave :: [(Path,Mode)] -> Use -> L Use
leave xs u
  = do tr <- get
       let zs = [(key tr x,ownerOf tr x m) | (x,m) <- xs]
           mine p = any ((p `within`) . fst) zs
           held = fromCounts tr [(z,1) | (z,_) <- zs]
           owned = fromCounts tr [(z,1) | (z,m) <- zs, owning m]
           left = refine tr (M.keys held) (without tr (uTrivial u) (minus tr (uNet u) owned))
           peak = refine tr (M.keys held) (uPeak u)
       forM_ (M.toList left) $ \(p,n) ->
         when (mine p && (n > 0 || not (uDiverges u)))
           (fail ((if n < 0 then "owned variable is not consumed: " else "variable is consumed more often than it is owned: ") ++ show p))
       forM_ (M.toList peak) $ \(p,n) ->
         when (mine p && n > count held p) (fail ("use of a consumed variable: " ++ show p))
       forM_ (S.toList (uUnique u)) $ \p -> forM_ zs $ \(z,m) ->
         when (p `within` z && childMode tr z m p /= Unique)
           (fail ("unique use of a variable that is not unique: " ++ show p))
       return (Use (M.filterWithKey (\p _ -> not (mine p)) left) (M.filterWithKey (\p _ -> not (mine p)) peak)
                   (M.filterWithKey (\p _ -> not (mine p)) (refine tr (M.keys held) (uTrivial u)))
                   (S.filter (not . mine) (uBorrowed u)) (S.filter (not . mine) (uUnique u)) (uDiverges u))

withOwners :: [(Path,Mode)] -> L a -> L a
withOwners xs = local (\ctx -> ctx{ owners = M.union (M.map Bound (M.fromList xs)) (owners ctx) })

-- the scope of binders that are new roots with a mode
roots :: Env -> Mode -> [(Path,Ty)] -> L Use -> L Use
roots env m bs check
  = do let xs = [(x,m) | (x,t) <- bs, not (trivialTy env t)]
       withOwners xs check >>= leave xs

-- a body (of a function or closure) whose only variables are its parameters
closed :: [(Path,Mode)] -> L Use -> L ()
closed ps check
  = do u <- local (\ctx -> ctx{ owners = M.map Bound (M.fromList ps) }) check
       _ <- leave ps u
       return ()

-- variables

-- The mode of a variable `x` below an owner `z` of mode `m`, as in the structural rules of the
-- paper: a descendant that is all of `z` (`key`) has the mode of `z`, and any other is at most
-- owned. In particular, the contents of a unique box are not unique, as they are not all of
-- it: only the box holds the only reference to its block (the paper's `[box]`).
childMode :: Children -> Path -> Mode -> Path -> Mode
childMode tr z m x
  | m == Unique && key tr x /= key tr z = Owned
  | otherwise = m

-- the mode of a variable: its mode as a descendant of the longest variable on its path that is
-- an owner. A join capture counts as unique: a unique use of it makes `captured` pass it as
-- unique, so the jump uses it as unique in the enclosing scope, and an owned use makes the jump
-- consume it there; borrowed uses and dups are allowed at any mode.
ownerMode :: Path -> L Mode
ownerMode = modeOf available
  where
    available (Bound m) = m
    available (Capture _) = Unique

modeOf :: (Owner -> Mode) -> Path -> L Mode
modeOf mode x
  = do os <- owners <$> ask
       tr <- get
       case [childMode tr p (ownerOf tr p (mode o)) x | p <- x : reverse (prefixes x), Just o <- [M.lookup p os]] of
         (m:_) -> return m
         [] -> fail ("unbound variable " ++ show x)

-- A use of a reference that is not of a trivial type: it consumes `n` references (as unique
-- if the mode is) and borrows the variable if `b`. A persistent variable needs none, and is
-- neither duplicated nor used as unique.
useVar :: Env -> Gamma -> Mode -> Int -> Bool -> Path -> L Use
useVar env g m n b x
  | trivialVarIn env g x = return noUse
  | otherwise
  = do tr <- get
       if persistent tr x then persistentUse else countedUse
  where
    persistentUse
      = do when (m == Unique) (fail ("unique use of a persistent variable: " ++ show x))
           when (n < 0) (fail ("duplication of a persistent variable: " ++ show x))
           return noUse
    countedUse
      = do o <- ownerMode x
           when (m == Unique && o == Borrowed) (fail ("unique use of a variable that is not unique: " ++ show x))
           p <- keyOf x
           return (Use (M.filter (/= 0) (M.singleton p n)) (M.singleton p 1) M.empty (if b then S.singleton p else S.empty)
                       (if m == Unique then S.singleton p else S.empty) False)

-- consume a reference
consume, uniqueName :: Env -> Gamma -> Path -> L Use
consume env g = useVar env g Owned 1 False
uniqueName env g = useVar env g Unique 1 False

-- borrow a variable, or only read it
inspect, readVar :: Env -> Gamma -> Path -> L Use
inspect env g = useVar env g Borrowed 0 True
readVar env g = useVar env g Borrowed 0 False

-- values

ownedV :: Env -> Gamma -> VVal -> L Use
ownedV env g val
  | Just x <- varPath val = consume env g x
  | otherwise = uses (getConst (descendV (\a -> Const [ownedA env g a]) (Inspect (pure . ownedV env g)) val))

ownedA :: Env -> Gamma -> AVal -> L Use
ownedA env g val
  = case val of
      Fun _ -> do liftE (inferA env g val) >>= ownedParams
                  return noUse
      Lam ps _ e
        -> do unless (all (\(_,m,_) -> m == Owned) ps) (fail ("closure with parameters that are not owned: " ++ show val))
              let caps = S.toList (fvA val)
              closed ([(x,Owned) | x <- caps, not (trivialVarIn env g x)] ++ params env ps)
                     (checkE env (bindParams ps g) M.empty Owned e)
              uses (map (consume env g) caps)
      UnitA -> return noUse
      InjA _ _ v -> ownedA env g v
      Fold _ v -> ownedA env g v
      InjLazy _ _ v -> ownedA env g v
      Box v -> ownedV env g v
      Constant _ -> return noUse
      Scalar v -> ownedV env g (VVal SUnit v)
      OpenCon _ _ vs -> uses (map (ownedV env g) vs)
      -- the value is evaluated before the block is written
      BoxAt r v -> uses [ownedV env g v, consume env g r]

-- a unique value is a unique variable, a fresh context, or a structural value of unique values
uniqueV :: Env -> Gamma -> VVal -> L Use
uniqueV env g (VVal SUnit r) = raw r
  where
    raw v = case v of
      RVar x -> uniqueName env g x
      RUnit -> return noUse
      RLit _ -> return noUse
      RInj _ _ w -> raw w
      RTuple vs -> uses (map raw vs)
uniqueV env g (VVal s r) = case r of
  RUnit -> scan s
  _ -> uses [scan s, ownedV env g (VVal SUnit r)]
  where
    scan v = case v of
      SVar x -> uniqueName env g x
      SUnit -> return noUse
      SLit _ -> return noUse
      SInj _ _ w -> scan w
      STuple vs -> uses (map scan vs)
      Pack _ _ w -> scan w
      Context _ k -> ownedV env g (VVal k RUnit)
      Some w -> scan w
      Null _ -> return noUse
      Up w -> scan w
      _ -> fail ("unique use of a value that is not unique: " ++ show (VVal v RUnit))

borrowedV :: Env -> Gamma -> VVal -> L Use
borrowedV env g val
  = do xs <- liftE (borrowedVars val)
       uses (map (inspect env g) xs)

-- closures only have owned parameters
ownedParams :: AType -> L ()
ownedParams a = unless (all (== Owned) (modes a)) (fail ("closure with parameters that are not owned: " ++ show a))
  where
    modes (AFun ps _) = map fst ps
    modes (AForall _ t) = modes t
    modes _ = []

-- expressions

checkE :: Env -> Gamma -> Joins -> Mode -> VExpr -> L Use
-- the binder is a copy of trivial contents, which reads the scalar
checkE env g js q expr@(Unscalar z x e)
  = do t <- liftE (inferVar g z)
       [[tx]] <- liftE (altTypes env t expr)
       before (readVar env g z) (checkE env (bindAll [(x,tx)] g) js q e)
checkE env g js q expr
  | Just ds <- destructAOf expr = destructE (liftE (inferVar g (dsScrut ds))) (VVal (SVar (dsScrut ds)) RUnit) (dsAlts ds)
  | Just (v,alts) <- destructVOf expr = destructE (liftE (inferV env g v >>= sortedTy)) v alts
  where
    destructE infer v alts
      = do t <- infer
           tss <- liftE (altTypes env t expr)
           destruct env g js q (isNull expr) v [(zip xs ts, e) | ((xs,e),ts) <- zip alts tss]
    isNull e = case e of
                 IsNull{} -> True
                 _ -> False
checkE env g js q expr
  = case expr of
      Ret v | q == Unique -> uniqueV env g v
            | otherwise -> ownedV env g v
      -- the binder is unique if it is used as unique (and the expression's result is unique)
      Let x t e1 e2 -> do let bs = bindTys x t
                          u2 <- withOwners [(bindScan x,Owned)] (checkE env (bindAll bs g) js q e2)
                          let m = if S.member (bindScan x) (uUnique u2) then Unique else Owned
                          rest <- leave [(y,m) | (y,ty) <- bs, not (trivialTy env ty)] u2
                          u1 <- checkE env g M.empty m e1
                          andThen u1 rest
      -- a persistent root, which holds no reference
      LetGlob x y ts e
        -> do t <- liftE (globType env y ts)
              modify (\tr -> tr{ chPersistent = S.union (S.fromList [r | Path r _ <- bindPaths x]) (chPersistent tr) })
              roots env Borrowed (bindTys x t) (checkE env (bindAll (bindTys x t) g) js q e)
      -- control never gets here, so every reference counts as consumed
      Unreachable _ _ -> return noUse{ uDiverges = True }
      Call f _ vs -> do when (q == Unique && resultMode env f /= Unique)
                          (fail ("unique result of a call to a function without one: " ++ show f))
                        args noUse [] (paramModes env f (length vs)) vs
      Jump j _ vs -> case M.lookup j js of
                     Just info -> args (joinEffect info) (joinArgs info) (joinModes info) vs
                     Nothing -> fail ("jump to unknown join point " ++ show j)
      -- the captured variables that are not descendants of other captured variables, including those
      -- of the join points that the body jumps to
      Join j _ ps e1 e2
                        -> do let fvs = S.toList (joinCaptures (maybe S.empty joinVars . (`M.lookup` js)) (paramPaths ps) e1)
                              tr <- get
                              let xs = [x | x <- fvs, not (trivialVarIn env g x), not (any (\y -> y /= x && x `within` y) fvs)]
                                  -- the captures by their keys: one for each key (a cast `z.cast` is all
                                  -- of `z`, for example), and none below another
                                  covers y x = key tr x `within` key tr y && (key tr x /= key tr y || y < x)
                                  reps = [x | x <- xs, not (any (\y -> y /= x && covers y x) xs)]
                              modes <- mapM (modeOf enclosingMode) xs
                              let capturedOwners = M.fromList (zip xs (map Capture modes))
                              u <- local (\ctx -> ctx{ owners = capturedOwners }) $ withOwners (params env ps)
                                         (checkE env (bindParams ps g) js q e1)
                              outer <- leave (params env ps) u
                              caps <- concat <$> mapM (captured outer) reps
                              -- A call in the body can both consume and borrow the same
                              -- capture. Check its peak at each jump, before consuming caps.
                              let effect = noUse{ uTrivial = uTrivial outer, uPeak = uPeak outer
                                                , uDiverges = uDiverges outer }
                              _ <- leave caps outer{ uPeak = M.empty }
                              checkE env g (M.insert j (JoinUse (S.fromList xs) [m | (_,m,_) <- ps] caps effect) js) q e2
      -- bodies, like those of functions, in which only the group is in scope, and whose
      -- captures (those of all bodies) are borrowed: every jump lends them
      JoinRec _ ds e
        -> do let fvs = S.toList (joinRecCaptures ds)
                  caps = [(x,Borrowed) | x <- fvs, not (trivialVarIn env g x), not (any (\y -> y /= x && x `within` y) fvs)]
                  group = M.fromList [(j,JoinUse (S.fromList (map fst caps)) [m | (_,m,_) <- ps] caps noUse) | JoinDef j _ ps _ <- ds]
              forM_ ds $ \(JoinDef _ _ ps e1) -> closed (params env ps ++ caps) (checkE env (bindParams ps g) group q e1)
              checkE env g (M.union group js) q e
      App f vs -> do ft <- liftE (inferVar g f)
                     case ft of
                       A a -> ownedParams a
                       _ -> fail "unboxed function operand"
                     uses (consume env g f : map (ownedV env g) vs)
      Gen _ e -> checkE env g M.empty Owned e
      Drop x e -> do tr <- get
                     when (persistent tr x) (fail ("drop of a persistent variable: " ++ show x))
                     before (consume env g x) (checkE env g js q e)
      -- consumes `t`, whose contents stay owned (as after `dup t.contents; drop t`) and whose
      -- block becomes a new root
      ReuseBox t r e -> do tr <- get
                           when (persistent tr t) (fail ("reuse of a persistent variable: " ++ show t))
                           g' <- liftE (reuseBoxGamma g t r)
                           before (useVar env g Borrowed (-1) True (child t SScan))
                                  (before (consume env g t) (roots env Owned [(r,g' M.! r)] (checkE env g' js q e)))
      Free r e -> before (consume env g r) (checkE env g js q e)
      Dup n x e -> do liftE (inferVar g x >>= checkDupType)
                      before (useVar env g Borrowed (-n) True x) (checkE env g js q e)
      -- the test reads the variable without borrowing it, which is unique in the first branch.
      -- The first branch does not report a unique use, so a join capture needs an owned
      -- enclosing mode here already.
      IfUnique x e1 e2 -> do m <- modeOf enclosingMode x
                             when (m == Borrowed) (fail ("uniqueness test of a variable that is not owned: " ++ show x))
                             z <- keyOf x
                             u1 <- checkE env (uniqueGamma g x) js q e1
                             u2 <- checkE env g js q e2
                             before (readVar env g x) (branches [u1{ uUnique = S.delete z (uUnique u1) }, u2])
      -- the test reads the credit, which is empty in the second branch: the test consumes it there
      IfFull r e1 e2 -> do u1 <- checkE env g js q e1
                           u2 <- before (consume env g r) (checkE env g js q e2)
                           before (readVar env g r) (branches [u1, u2])
      -- a unique use of `z` that splits it into its contents and its block `z.credit`, which
      -- the body consumes as children of `z`
      Destruct z e
        -> do g' <- liftE (destructGamma g z)
              u <- uniqueName env g z
              before (return u{ uNet = M.empty }) (checkE env g' js q e)
      -- a copy of the block of `z`, which only reads the block `z.credit`, as a new root
      CopyCredit z r e
        -> do g' <- liftE (copyCreditGamma g z r)
              c <- keyOf (child z SCredit)
              before (return noUse{ uPeak = M.singleton c 1 }) (roots env Owned [(r,g' M.! r)] (checkE env g' js q e))
      -- a fresh block with the header of `z`, which does not read the block of `z`, as a new root
      AllocCredit z r e
        -> do g' <- liftE (allocCreditGamma g z r)
              roots env Owned [(r,g' M.! r)] (checkE env g' js q e)
      -- the same for an owned box, whose block becomes a cell
      Lock z e
        -> do g' <- liftE (lockGamma g z)
              u <- consume env g z
              before (return u{ uNet = M.empty }) (checkE env g' js q e)
      -- appending and copying give a unique context, plugging and memoizing an owned value
      Append c d -> uses [uniqueV env g (VVal c RUnit), uniqueV env g (VVal d RUnit)]
      CtxCopy c -> ownedV env g (VVal c RUnit)
      CastEv _ _ e -> ownedResult expr >> checkE env g M.empty Owned e
      -- the region makes its token, which its body consumes
      Exceptional e -> checkE env g M.empty q e
      Total k e -> do ownedResult expr
                      leave [(k,Owned)] =<< withOwners [(k,Owned)] (checkE env (M.insert k (S SWorld) g) M.empty Owned e)
      Plug c v -> ownedResult expr >> uses [uniqueV env g (VVal c RUnit), ownedV env g (VVal v RUnit)]
      -- after `Passes.LazyUpdate`, only a cell is memoized (not `[memoize-ptr]`)
      Memoize c _ _ v -> do tc <- liftE (inferV env g (VVal c RUnit))
                            case tc of
                              VType SCell{} (RProd []) -> ownedResult expr >> uses [ownedV env g v, ownedV env g (VVal c RUnit)]
                              _ -> fail ("memoizing into a non-cell: " ++ show c)
      CaseLit v alts def -> before (borrowedV env g (VVal SUnit v)) (branches =<< mapM (checkE env g js q) (def : map snd alts))
      _ -> fail "unexpected destructuring form"
  where
    ownedResult e = when (q == Unique) (fail ("unique result of an expression without one: " ++ show e))
    -- owned and unique arguments (and captured variables) first: a borrowed argument must not
    -- be derived from one of them
    args effect caps ms vs = do
      u <- uses ([ownedV env g v | (Owned,v) <- zip ms vs] ++
                 [uniqueV env g v | (Unique,v) <- zip ms vs] ++
                 [return noUse{ uPeak = uPeak effect } | not (M.null (uPeak effect))] ++
                 [consume env g x | (x,Owned) <- caps] ++
                 [uniqueName env g x | (x,Unique) <- caps] ++
                 [borrowedV env g v | (Borrowed,v) <- zip ms vs] ++
                 [inspect env g x | (x,Borrowed) <- caps])
      tr <- get
      return u{ uNet = without tr (uTrivial effect) (uNet u), uTrivial = uTrivial effect, uDiverges = uDiverges effect }
    -- A variable is captured unique if the body uses it as unique (the jump then uses it as
    -- unique), borrowed if the body does not consume it, and owned otherwise, once for each
    -- reference that the body consumes, at the children it consumes them (the body may consume
    -- one child more often than another). (An owned variable that is captured borrowed is not
    -- consumed by the jump, which its scope then rejects.)
    captured :: Use -> Path -> L [(Path,Mode)]
    captured u x
      = do k <- keyOf x
           tr <- get
           let consumed = [(if k `within` p then x else p,n) | (p,n) <- M.toList (refine tr [k] (uNet u)), n > 0, p `within` k || k `within` p]
           return (if S.member k (uUnique u) then [(x,Unique)]
                   else if null consumed then [(x,Borrowed)]
                   else concat [replicate n (p,Owned) | (p,n) <- consumed])

-- The binders of a destructuring of a variable are its children, which the scrutinee only reads.
-- The binders of a destructuring of another value are new borrowed roots. In the null branch
-- of `[is-null]` (`nulls`, the alternative without binders), the variable is the null, which
-- holds no references, so it is trivial there.
destruct :: Env -> Gamma -> Joins -> Mode -> Bool -> VVal -> [([(Path,Ty)],VExpr)] -> L Use
destruct env g js q nulls v alts
  = case varPath v of
     Just z -> do zc <- keyOf z
                  rs <- sequence [alt zc bs e | (bs,e) <- alts]
                  tr <- get
                  let mark (whole,u)
                        | whole && branching =
                            let mask = M.singleton zc 1
                            in u{ uNet = without tr mask (uNet u), uPeak = without tr mask (uPeak u)
                                , uTrivial = upper tr mask (uTrivial u) }
                        | otherwise = u
                      -- A single destructuring (e.g. a cast) selects no alternative.
                      branching = case alts of { _:_:_ -> True; _ -> False }
                  u <- branches (map mark rs)
                  before scrutinee (return u)
                  where
                    scrutinee | trivialVarIn env g z = return noUse
                              | otherwise = readVar env g z
                    -- The children of a trivial type need no references. A binder of a trivial type
                    -- that is all of `z` (see `key`) makes `z` trivial in its alternative.
                    alt zc bs e
                      = do let ts = [x | (x,t) <- bs, trivialTy env t]
                               fields = [(p,fieldsAt p t) | Just (p,t) <- [destructed g z bs]]
                           modify (record ([(x,trivialVarIn env (bindAll bs g) x) | (x,_) <- bs] ++ [(y,trivialTy env (S (scanPart u))) | (_,fs) <- fields, (y,_,u) <- fs])
                                          [(p,[y | (y,_,_) <- fs]) | (p,fs@(_:_)) <- fields])
                           tr <- get
                           let whole = not (trivialVarIn env g z) && (any ((== zc) . key tr) ts || (nulls && null bs))
                               check = checkE env (bindAll bs g) js q e
                           u <- if whole then local (\ctx -> ctx{ trivialScruts = zc : trivialScruts ctx }) check else check
                           tr' <- get
                           let views = S.fromList [child z s | (b,_) <- bs, s:_ <- [stepsFrom z b], alternative s]
                           return (whole, u{ uNet = rollUp tr' (uNet u), uTrivial = rollUp tr' (uTrivial u), uPeak = foldr (liftPeak tr') (uPeak u) views })
     -- the binders borrow the variables of the scrutinee for the whole alternative
     _ -> uses [borrowedV env g v, branches =<< sequence [roots env Borrowed bs (checkE env (bindAll bs g) js q e) | (bs,e) <- alts], borrowedV env g v]
