-----------------------------------------------------------------------------
-- Copyright 2026, Microsoft Research, Daan Leijen, Anton Lorenzen.
--
-- This is free software; you can redistribute it and/or modify it under the
-- terms of the Apache License, Version 2.0. A copy of the License can be
-- found in the LICENSE file at the root of this distribution.
-----------------------------------------------------------------------------
{-# LANGUAGE PatternSynonyms, ViewPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- The typed intermediate language.

  Each form below carries its typing rule. The rules follow the unboxing and linearity calculus
  of the fiplazy paper, with the changes recorded in FINDINGS.md. `CheckTypes` checks the types
  and `CheckLinear` the modes (after Perceus). Keep the rules and the checkers in sync.

  Contexts and judgements

    Γ ::= ∅ | Γ, x :q A | Γ, x :q S | Γ, x : R  variables: boxed, scan and raw
    J ::= ∅ | J, j : Γ_c; ∀ā. (q̄ V̄) -> W       join points in scope, with their captures
    Σ                                          signatures (`Sigs`) and datatypes (`TypeDefs`)

    Γ ⊢ a :q A       the boxed value a has type A
    Γ ⊢ v :q V       the unboxed value v has type V (a variable has type S = ⟨S | 𝟙⟩ or R = ⟨𝟙 | R⟩)
    Γ | J ⊢ e : W    the expression e has type W and consumes every owned variable of Γ
    Γ | J ⊢ e :! W   the same, with a unique result
    ⊢ def            the top-level definition is well-typed

    Γ holds no V: every form that binds a V = ⟨S | R⟩ binds one variable per part (`Bind`).
    In the rules, a binder `x :q V` (of a parameter, say) stands for `x :q S, x' : R`.

    `^Γ` marks every variable of Γ as borrowed. Rules omit J where they only pass it on to
    subexpressions in tail position; outside tail position J is ∅. The result mode works the
    same way: an expression in tail position has the mode of the expression around it (written
    `: W` for both), and one outside tail position is owned (except in `[let-unique]`). Only
    `[ret]`, `[call]` and the operations on contexts and cells have their own mode,
    and a jump has the mode of the body of its join point. A unique result can be used as an
    owned one.

    The tag of a box z, tag(z), is i if z is the binder of alternative i of a `[case-a]`, and 0
    otherwise (`Traversal.boxTag`).

  Structural rules

         Γ | J ⊢ e : W                       Γ, x :^ t, x :^ t | J ⊢ e : W
    ─────────────────────── [weaken]       ─────────────────────────────── [contract]
     Γ, x :^ t | J ⊢ e : W                   Γ, x :^ t | J ⊢ e : W

    - Raw variables and variables of a trivial scan type are unrestricted and need no `dup` or
      `drop`. A raw variable has no mode.
    - When a case alternative establishes that the entire scrutinee is trivial, its
      reference count is unrestricted in that arm. If every returning arm establishes
      this, the count stays unrestricted after the case. Inspecting the scrutinee still
      requires a live reference before the case.
    - A unique variable `x :! t` is owned and holds the only reference to its block. A borrowed
      use of x, or of a variable on its path, demotes it to `x : t`; branches agree on the
      weaker mode.
    - A persistent variable `x :* t` (bound by `[let-glob]`) refines a borrowed one: its block
      is never counted or freed, so it needs no `drop`, and an owned use needs no `dup`. It is
      never dropped, duplicated or tested for uniqueness, and a unique position rejects it.
      Persistence is shallow: the variables below x with the same blocks (at every step but
      `scan`, `raw`, `credit` and the fields of `[case-open]`, `Traversal.sameBlock`) are
      persistent, but the contents of its boxes are borrowed children, whose owned uses need a
      `dup`.
    - Borrowing is non-lexical, as in the paper, but the context is not ordered: the IR may
      borrow an owned variable z anywhere before z is consumed. The binders of a destructuring
      of z are its *children*, named by their paths (`z.left`, see `Path`). Borrowed uses of a
      child become invalid once z is consumed, so a call cannot borrow an argument that it also
      takes owned.
    - The children of an owned variable are owned. Consuming a child takes it out of its
      parent, and the parent is consumed once all of its children are: all fields of a product,
      the contents `z.scan` and the block `z.credit` of a box (which are not binders, see
      `[destruct]`), or the single binder of any other destructuring. The binders of `[case-a]`, `[split-a]`, `[if-whnf]`, `[deref]`,
      `[let-cast]`, `[unfold]` and `[unpack]` stand for the parent itself (or its pointer): consuming or
      testing them consumes or tests the parent.
    - Γ is a multiset: `[dup]` adds another owned reference under the same name. A reference
      held by a child outlives its parent, as consuming the parent consumes one reference of
      each child: after `dup z.left; drop z`, the context still holds `z.left : S`.
    - Code generation reads a block only at `[unbox]`, where it copies the contents out.

  Constructor contexts

    A context `c : ctx⟨A,B⟩` is an `A` with one hole of type `B*` (Koka's `cctx<a,b>`). It is
    either empty (`ctx □`, with A = B), or a pointer `res` to a block together with the address
    of the hole. The hole is a field of the last block on the *context path* from `res`:
    - the blocks on the path were allocated by `[ctx]` (or copied by the runtime), and each
      header records which field leads to the next block (or is the hole);
    - every block on the path except `res` is referenced only by the block before it;
    - the hole holds a placeholder that is not a pointer, so dropping `res` skips it.
    A unique context also holds the only reference to `res`, so `[plug]` can write the hole in
    place. Duplicating a context demotes it to owned; `[ctx-copy]` makes it unique again by
    copying the path. Nothing else can reach into the path. A fresh context `ctx K` is a value,
    but `[ctx-append]`, `[plug]` and `[ctx-copy]` write to existing blocks, so they are
    expressions.

  Nullable values

    `V?` is a V or its *null*, a dummy value that stands for no V, with the layout of V. The
    `?` is on the scan part, also when that part is 𝟙: `⟨S | R⟩? = ⟨S? | R⟩`, so raw types
    have no `?`. `[some]`, `[null]` and `[is-null]` work on the scan part, and the raw part of
    a null is an ordinary raw value (`Build.rawDummy`). If S has a *niche* (a pointer, or the
    tag of a sum, also as a leaf of a product: `Layout.niche`), the null has a pattern that no
    valid S has, and `[is-null]` tests it: every pointer is a shared null block, and the tags
    of sums are all ones. Otherwise S is *full*, and `[is-null]` takes the value branch. So
    `𝟙?` is full, and a result `⟨𝟙? ⊗ World | R⟩` is tested by its flag only. `?` is an
    unboxed type former only: a type variable never stands for a `V?`, a heap block never
    contains one (`Types.wellNull`), and `V??` is `V?`. V contains no credits, cells or tokens.
    There is no subtyping: W becomes `W?` by `[some]` or eta-expansion, and `[is-null]`
    extracts a W from a `W?`.

  The world token

    A function may take the token `World` as its last parameter and return it in the scan part
    of its result. Write W ⊗ World for ⟨S ⊗ World | R⟩ when W = ⟨S | R⟩, using World alone
    on the scan side for a raw result. The token stands for the state of the world. It
    is linear (never duplicated or dropped, never in a heap block, under `?` or in a closure
    capture), so passes can neither drop nor reorder calls that take it. It has no runtime
    representation: its layout is that of 𝟙, and code generation leaves out token parameters
    and arguments. Code without a token can call a function that needs one in a `[total]`
    region, which makes a token and drops the token of its result.

  Effect yields

    Koka's use of both. Koka compiles effects to a monadic form: while an effect yields, a call
    returns a dummy value and sets a global flag. A function whose effect is more than `div`
    takes the world token, and one that may yield returns `W? ⊗ World`, where the dummy is
    `ret (null, k)` (its pointers are Koka's shared `box-any`). Total and `div` code has no
    token; where it calls a function that needs one (an effect-polymorphic function at a total
    instance, a handler, a local variable), it uses `[total]`. The flag is part of the state of
    the world: it is read by the external `yielding`, which takes and returns the token, and a
    `case` on its result is an ordinary branch. So a missing or misplaced flag test is a
    semantic error, never a memory-safety one (apart from the unchecked `[cast-ev]`, which
    removes the `?` of a pointer, and `[let-cast]`). A result that may be the dummy has a `?`
    on the scan part of its value, beside the token (`⟨S? ⊗ World | R⟩`, also when S is 𝟙).
    Passes know nothing about the flag. Elaboration tests a result that may be the dummy where
    it binds it, as

      let (r₀, k) = e₁ in
      let ⟨k' | b⟩ : ⟨World | bool⟩ = yielding(k) in
      case b of { True -> exceptional e₃; False -> is-null r₀ of { null -> unreachable; y -> e₂ } }

    (a raw result, whose `𝟙?` is full, is not tested for null) or casts it; that is its own
    discipline, and no pass relies on it. The flag is clear in e₂, so r₀ is not null unless
    Koka's invariant "the flag is set iff the result is null" is broken. The yielding branch e₃
    passes on the dummy as `ret (null, k')`, or extends the continuation; it is
    `[exceptional]`, as `fip` functions are only `fip` if no effect yields.
-}
module Lidar.Syntax where

import qualified Data.Map as M
import Data.List( intercalate )
import GHC.Float( castDoubleToWord64, castFloatToWord32 )
import Lidar.Name

-- Types. Type variables range over boxed types: a value at type `a` has the unboxed type `a*`.
-- Elaboration instantiates a Koka type argument V with `rep(V)`: `A` if `V = A*`, and otherwise
-- Koka's `box` of V (`boxA(V)`), which also boxes the parameters and results of functions in V.
type TVar = Int

-- modes q ::= · | ! | ^  (owned, unique, borrowed)
data Mode = Owned | Unique | Borrowed
          deriving (Eq,Ord,Show)

-- a unique value is also owned
owning :: Mode -> Bool
owning m
  = case m of
      Owned    -> True
      Unique   -> True
      Borrowed -> False

-- Boxed types A, B: what a pointer points to.
--
-- - `Box V`, `1` and `⊕ᵢ Aᵢ` are *shapes*: their tags are known, so they can be destructured.
--   A `Box V` is always a heap block with a header, even for `𝟙`. Sums are flat: their
--   alternatives are `Box V` or `1` (so `a + 1` or `T⟨B̄⟩ + 1` is not a shape), indexed by their
--   positions among the constructors of their datatype, from 0. A sub-sum keeps the indices of
--   its alternatives. The IR knows no runtime's tags: a C generator maps the indices to them.
-- - `Scalar raw` is Koka's `box` of a raw value: an immediate value, or a block allocated by
--   the runtime (such as a large `float64`). It has no tag, and it is never reused or tested
--   for uniqueness. `boxA` uses it for raw values and for products of one raw field
--   (`Types.scalarField`).
-- - `a`, `a⟨B̄⟩` and `T⟨B̄⟩` without a definition are opaque: their values are only passed around.
-- - `λā.A` only occurs as the argument of a higher-kinded variable, and applying it is
--   β-reduction. A partial application `T⟨B̄⟩` may occur there as well.
--   As a higher-kinded argument, `any` is the constant type constructor returning `any`.
-- - `T⟨B̄⟩` with a declaration `data T⟨ā⟩ := A` is a datatype, which may be recursive (also
--   mutually) and nested. Named types are compared by name: only `[fold]`, `[unfold]` and
--   `[memoize]` relate `T⟨B̄⟩` to `A[B̄/ā]` (iso-recursive types). Queries on layout and
--   triviality may look at the definition (`Env.dataBody`).
-- - A lazy sum `L ~> S` is one flat sum at run time, split into the thunks L and the strict
--   alternatives S. Both are nonempty sums, with the indices of the datatype's constructors. A
--   lazy datatype has the indirection `Box(τ*)` among its thunks. Elaboration pads every thunk
--   to at least the size of the indirection (`Elab.TypeInfo.conFieldTypes`), so that any
--   thunk can be overwritten by one; `[memoize]` checks the size.
data AType = ABox VType                 -- Box V
           | AScalar Raw                -- Scalar raw
           | AUnit                      -- 1
           | ASum [(Int,AType)]         -- ⊕ᵢ Aᵢ, indexed by constructor positions
           | ALazy AType AType          -- L ~> S, a lazy sum of the thunks L and the strict alternatives S
           | AFun [(Mode,VType)] VType  -- (q̄ V̄) -> W, for top-level functions and closures alike
           | AForall [TVar] AType       -- ∀ā. A
           | AVar TVar                  -- a
           | AApp TVar [AType]          -- a⟨B̄⟩, an applied higher-kinded variable
           | ACon Name [AType]          -- T⟨B̄⟩, a named type
           | AAny                       -- any, the top type of `[up]`
           | APrim Prim                 -- int, string: the builtin abstract reference types
           | ALam [TVar] AType          -- λā. A, a partially applied type
           deriving (Eq,Ord,Show)

-- the builtin abstract reference types, the types of literals (`Lit`)
data Prim = PInt | PString
          deriving (Eq,Ord,Show)

-- the sides of a lazy sum `L ~> S`: its strict alternatives S (`whnf`) and its thunks L (`delay`)
data Side = Whnf | Delay
          deriving (Eq,Ord,Show)

-- Unboxed types V, W: values of a fixed size, without a header.
--
-- - `A*` is the only pointer-sized type (`Types.isPtr`): a pointer to an `A`, or for a shape,
--   possibly an immediate value with its tag.
-- - Types are equal up to renaming of bound variables and β-reduction.
-- - A type is *trivial* if it contains no pointers (`Passes.Common.trivialTy`): `𝟙`, raw
--   types, and sums, products, existentials and named types of trivial types.
-- - Every unboxed type is a pair ⟨S | R⟩ of a *scan type* S (pointers, linear resources, and
--   sums and products of them) and a *raw type* R (raw values, enumerations, and sums and
--   products of them). A part that is 𝟙 is the empty product of its sort: `scanV S` is
--   ⟨S | 𝟙⟩ and `rawV R` is ⟨𝟙 | R⟩. A tree of units is spelled as a scan type (`rawV`),
--   so a type is of the raw sort if its scan part is 𝟙 and its raw part is not (`rawOnly`),
--   and of one sort if one of its parts is 𝟙 (`viewScan`, `viewRaw`). The pair is the only
--   form that mixes the sorts: the fields of a product and the alternatives of a sum all have
--   the sort of the product or sum. A pair is laid out with the scan part first. It is not a
--   product: a binder of a V binds one variable per part (`Bind`), and only `[pair]` builds it.
-- - Scan sums have a boxed tag and raw sums have a raw tag. A scan sum has at least one
--   alternative that is not a unit; a sum of units is a raw enumeration.
-- - `|V|` is the size of the heap block of a `Box V` (`Layout.blockSize`); unit has a block
--   with just a header. Fields are laid out in memory order, whatever the order of a product.
--   Heap blocks never contain credits or cells.
-- - `ctx⟨A,B⟩` is a constructor context (see "Constructor contexts" above), with the layout of
--   `A* ⊗ B*`. It is not trivial.
-- - A credit `◇n[k; p : V]` is the paper's space credit: an n-byte block, or nothing. A full
--   credit `◆n` always holds a block, and so does a nonempty context `ctx⁺`. A full one can be
--   used where one that may be empty is expected (`Query.expectV`), and branches that disagree
--   agree on the latter.
-- - A cell `cell_n⟨τ⟩` is the n-byte block of a lazy value under evaluation (the paper's
--   locked location), represented by the block pointer. Its contents were taken out by
--   `[lock]`, and other references must see a τ once `[memoize]` fills it. Cells are linear:
--   never duplicated or dropped, but consumed by `[memoize]`, `[if-unique-cell]`, or a call or
--   jump with a cell parameter. They never occur inside another type or a closure. A `cell_n` can be used where `cell_m` is expected if m ≤ n.
-- - `V?` is a `V` or its null, a dummy value (see "Nullable values" above), with the layout
--   of `V`. The `?` of a pair is on its scan part (`Types.orNull`).
-- - `World` is the world token (see "The world token" above), with the layout of `𝟙`. Like a
--   cell, it is linear, but it may be a field of a product.
-- - Existentials bind type variables of the scan part only, as raw types have none.
data VType = VType SType RType         -- ⟨S | R⟩
           deriving (Eq,Ord,Show)

data SType = SPtr AType                 -- A*
           | SProd [(Field,SType)]      -- ⊗ᵢ fᵢ: Sᵢ; 𝟙 is the empty product
           | SSum [(Con,SType)]         -- ⊕ᵢ Sᵢ, with at least one non-unit alternative
           | SExists [TVar] SType       -- ∃ā. S
           | SReuse Fill Int (Maybe Contents)  -- ◇n[k; p : V] or ◆n[k; p : V]
           | SContext Fill AType AType  -- ctx⟨A,B⟩ or ctx⁺⟨A,B⟩
           | SCell Int AType            -- cell_n⟨τ⟩
           | SOrNull SType              -- S?
           | SWorld                     -- World
           deriving (Eq,Ord,Show)

data RType = RRaw Raw
           | RProd [(Field,RType)]      -- ⊗ᵢ fᵢ: Rᵢ
           | RSum [(Con,RType)]         -- ⊕ᵢ Rᵢ, including enumerations
           deriving (Eq,Ord,Show)

-- the unit type 𝟙
unitV :: VType
unitV = VType unitS unitR

unitS :: SType
unitS = SProd []

unitR :: RType
unitR = RProd []

-- ⟨S | 𝟙⟩
scanV :: SType -> VType
scanV s = VType s unitR

-- ⟨𝟙 | R⟩, spelled as a scan type if R is a tree of units
rawV :: RType -> VType
rawV r = maybe (VType unitS r) scanV (unitTree r)
  where
    unitTree (RProd fs) = SProd <$> traverse (traverse unitTree) fs
    unitTree _ = Nothing

-- ⟨S | R⟩, as `rawV R` if S is 𝟙
pairV :: SType -> RType -> VType
pairV (SProd []) r = rawV r
pairV s r = VType s r

-- whether a type is ⟨𝟙 | R⟩ with R not 𝟙, a type of the raw sort
rawOnly :: VType -> Bool
rawOnly (VType s r) = s == unitS && r /= unitR

-- the scan part of a type that has no raw part (also a tree of units)
viewScan :: VType -> Maybe SType
viewScan (VType s (RProd [])) = Just s
viewScan _ = Nothing

-- the raw part of a type that has no scan part (also a tree of units)
viewRaw :: VType -> Maybe RType
viewRaw (VType (SProd []) r) = Just r
viewRaw (VType s (RProd [])) = units s
  where
    units (SProd fs) = RProd <$> traverse (traverse units) fs
    units _ = Nothing
viewRaw _ = Nothing

-- The fields of a product of one sort, for `[proj]`.
viewProd :: VType -> Maybe [(Field,VType)]
viewProd (VType (SProd []) (RProd [])) = Nothing
viewProd (VType (SProd fs) (RProd [])) = Just (map (fmap scanV) fs)
viewProd (VType (SProd []) (RProd fs)) = Just (map (fmap rawV) fs)
viewProd _ = Nothing

-- The alternatives of a sum, for `[inj]` and `[case-v]`.
viewSum :: VType -> Maybe [(Con,VType)]
viewSum (VType (SSum ts) (RProd [])) = Just (map (fmap scanV) ts)
viewSum (VType (SProd []) (RSum ts)) = Just (map (fmap rawV) ts)
viewSum _ = Nothing

-- the product of fields of one sort (a tree of units is a scan product)
sortedProd :: [(Field,VType)] -> Maybe VType
sortedProd fs
  | Just ss <- traverse (traverse viewScan) fs = Just (scanV (SProd ss))
  | Just rs <- traverse (traverse viewRaw) fs = Just (rawV (RProd rs))
  | otherwise = Nothing

-- the sum of alternatives of one sort (a sum of units is a raw enumeration)
sortedSum :: [(Con,VType)] -> Maybe VType
sortedSum ts
  | Just rs <- traverse (traverse viewRaw) ts = Just (rawV (RSum rs))
  | Just ss <- traverse (traverse viewScan) ts = Just (scanV (SSum ss))
  | otherwise = Nothing

-- `∃ā. V`, which binds the variables in the scan part
existsV :: [TVar] -> VType -> VType
existsV [] t = t
existsV tvs t@(VType s r)
  | rawOnly t = t
  | otherwise = VType (SExists tvs s) r

-- the type S of `S?`, for `[is-null]` (a pair is tested by its scan part)
viewOrNull :: VType -> Maybe VType
viewOrNull (VType (SOrNull s) (RProd [])) = Just (scanV s)
viewOrNull _ = Nothing

-- the binders and body of `∃ā. S`, for `[unpack]`
viewExists :: VType -> Maybe ([TVar],VType)
viewExists (VType (SExists vs s) (RProd [])) = Just (vs,scanV s)
viewExists _ = Nothing

-- the labels of the fields of a product of one sort, also under an existential
prodLabels :: VType -> [Field]
prodLabels v
  | Just (_,b) <- viewExists v = prodLabels b
  | otherwise = maybe [] (map fst) (viewProd v)

-- raw types: unboxed primitive values, named by their C type (Koka's `TypeInfo.rawType`; the
-- unsigned integer types wider than `uint8` are only Lean's)
data Raw = RInt IntType | RChar | RFloat64 | RFloat32
         deriving (Eq,Ord,Show)

-- a raw integer type: `int8` .. `int64`, `uint8` .. `uint64`, `ssize_t`, `size_t`, `intptr_t`
data IntType = IntType{ intSign :: Sign, intWidth :: Width }
             deriving (Eq,Ord,Show)

data Sign = Signed | Unsigned
          deriving (Eq,Ord,Show)

-- the width of a raw integer type: WSize is that of `size_t`, WPtr that of `intptr_t`
data Width = W8 | W16 | W32 | W64 | WSize | WPtr
           deriving (Eq,Ord,Show)

-- the literals of a raw integer type (those of a width that depends on the platform fit in
-- 32 bits)
intRange :: IntType -> (Integer,Integer)
intRange (IntType sign w)
  = case sign of
      Signed   -> (-(2^(b-1)), 2^(b-1) - 1)
      Unsigned -> (0, 2^b - 1)
  where
    b :: Int
    b = case w of { W8 -> 8; W16 -> 16; W32 -> 32; W64 -> 64; WSize -> 32; WPtr -> 32 }

-- the name of a raw type in the IR (that of its C type, as in `int32_t`, without `_t`, except
-- for the types of a width that depends on the platform)
rawName :: Raw -> String
rawName r
  = case r of
      RChar    -> "char"
      RFloat64 -> "float64"
      RFloat32 -> "float32"
      RInt (IntType Signed WSize)   -> "ssize_t"
      RInt (IntType Unsigned WSize) -> "size_t"
      RInt (IntType Signed WPtr)    -> "intptr_t"
      RInt (IntType Unsigned WPtr)  -> "uintptr_t"
      RInt (IntType Signed w)       -> "int" ++ show (widthBits w)
      RInt (IntType Unsigned w)     -> "uint" ++ show (widthBits w)

-- the raw types
allRaws :: [Raw]
allRaws = [RChar, RFloat64, RFloat32]
          ++ [RInt (IntType s w) | s <- [Signed,Unsigned], w <- [W8, W16, W32, W64, WSize, WPtr]]

-- the bits of a width on a 64-bit platform
widthBits :: Width -> Int
widthBits w = case w of { W8 -> 8; W16 -> 16; W32 -> 32; W64 -> 64; WSize -> 64; WPtr -> 64 }

-- The description `k; p : V` of a credit's block: the tag k in its header and its contents p,
-- an unevaluated value of type V with |V| = n. A description carries no ownership: its names
-- denote the values they were bound to, and need not be in scope. Descriptions are local to a
-- definition, so the parameters and results of functions carry none (`Query.signature`), and
-- those of join points do not mention the parameters (`[join]`). A pass may forget a
-- description, just its tag (`_; p : V`, so that code generation writes it), or just its
-- contents (`k; _ : V`, so that code generation writes all fields), but never invent one.
data Contents = Contents (Maybe Int) (Maybe VVal) VType
              deriving (Eq,Ord,Show)

-- A full credit `◆n` holds a block, while a credit `◇n` may be empty (`no-reuse`). Likewise, a
-- full context `ctx⁺` has a `res` block, while a context `ctx` may be empty.
data Fill = Full | MaybeEmpty
          deriving (Eq,Ord,Show)

-- t ::= A | S | R: the type of a variable. A V is bound as one variable per part (`Bind`).
data Ty = A AType | S SType | R RType
          deriving (Eq,Ord,Show)

-- the type of a variable as a value (`[var]`): ⟨S | 𝟙⟩ or ⟨𝟙 | R⟩
varType :: Ty -> Maybe VType
varType t
  = case t of
      S s -> Just (scanV s)
      R r -> Just (rawV r)
      A _ -> Nothing

-- a datatype declaration `data T⟨ā⟩ := A` (see `AType`). A lazy datatype has a lazy sum as its
-- body. Without a body (`int`, `string`, open types, ...) the named type is abstract. The labels
-- of its constructors name the paths into its values (see `Path`); an abstract type has none.
--
-- Only the body of a reference datatype is part of the typing rules. The other kinds of
-- bodies, and the declared types of fields (`lblDecls`), are metadata for C generation, which
-- names Koka's types as Koka's C backend does. They are not part of any type, and type
-- equivalence ignores them: a value datatype is inlined at its uses (`V`), and an open or
-- abstract one is never unfolded.
data TypeDef = TypeDef{ tdefName :: Name, tdefParams :: [TVar], tdefBody :: TypeBody, tdefLabels :: [ConLabel] }
             deriving (Eq,Ord,Show)

data TypeBody = BodyRef AType   -- a reference datatype, `T⟨ā⟩ := A`
              | BodyValue VType -- a value datatype: the type its uses inline (`⟨𝟙 | int32⟩` for `int32`, ...)
              | BodyOpen        -- an extensible datatype, whose constructors are `SigCon`s
              | BodyAbstract    -- a reference datatype without constructors (`evv`, `ref`, ...)
              deriving (Eq,Ord,Show)

-- The label of a constructor: its name and the names of its fields (as in `conFieldNames`). A
-- datatype has the labels of its constructors in the order of their indices, which start at 0.
-- Printed paths name an alternative of a value of the datatype by its constructor, and a field
-- of the alternative by the name of the field. The declared type of each field is the value
-- datatype that the source names for it, if any (metadata, see `TypeDef`).
data ConLabel = ConLabel{ lblCon :: Name, lblFields :: [Field], lblDecls :: [Maybe Name] }
              deriving (Eq,Ord,Show)

type TypeDefs = M.Map Name TypeDef

-- Immediates: the literals of raw types, and the small integers of `int*` (`isSmallInt`). The
-- type of a literal, `type(l)` (`Query.litType`), is `int*` (a builtin abstract type, `APrim`)
-- or a raw type. A raw integer literal is in the range of its type (`intRange`).
newtype SLit = LitSmallInt Integer deriving (Eq,Ord,Show)

data RLit = LitInt IntType Integer
         | LitChar Char
         | LitFloat Double
         | LitFloat32 Float
         deriving (Show)

-- IR comparisons are structural: a NaN must equal itself, and the two signed
-- zeros must remain distinct when a pass compares expressions for substitution.
instance Eq RLit where
  x == y = compare x y == EQ

instance Ord RLit where
  compare (LitInt t x) (LitInt u y) = compare (t,x) (u,y)
  compare LitInt{} _ = LT
  compare _ LitInt{} = GT
  compare (LitChar x) (LitChar y) = compare x y
  compare LitChar{} _ = LT
  compare _ LitChar{} = GT
  compare (LitFloat x) (LitFloat y) = compare (castDoubleToWord64 x) (castDoubleToWord64 y)
  compare LitFloat{} _ = LT
  compare _ LitFloat{} = GT
  compare (LitFloat32 x) (LitFloat32 y) = compare (castFloatToWord32 x) (castFloatToWord32 y)

-- Constants: the literals that allocate, a big integer (not `isSmallInt`) or a string. A
-- constant is a fresh block of a builtin abstract type, `type(c)` (`Query.constType`).
data Constant = ConstInt Integer
           | ConstString String
           deriving (Eq,Ord,Show)

-- Integers that every runtime holds in an `int*` without an allocation (on 32-bit platforms
-- too).
isSmallInt :: Integer -> Bool
isSmallInt n = -(2^(29::Int)) <= n && n < 2^(29::Int)

-- an `int*` literal: an immediate if it is small, otherwise a constant
intLit :: Integer -> VVal
intLit n = if isSmallInt n then VVal (SLit (LitSmallInt n)) RUnit else constVal (ConstInt n)

-- a `string*` literal
stringLit :: String -> VVal
stringLit s = constVal (ConstString s)

-- a pointer to a constant
constVal :: Constant -> VVal
constVal c = VVal (Ptr (APrim (constPrim c)) (Constant c)) RUnit

constPrim :: Constant -> Prim
constPrim c
  = case c of
      ConstInt _ -> PInt
      ConstString _ -> PString

-- the integer of an integer literal value: an immediate, or a pointer to a constant
intValue :: VVal -> Maybe Integer
intValue val
  = case val of
      VVal (SLit (LitSmallInt n)) RUnit -> Just n
      VVal SUnit (RLit (LitInt _ n)) -> Just n
      VVal (Ptr _ (Constant (ConstInt n))) RUnit -> Just n
      _ -> Nothing

-- Variables are paths, as in the paper: a root followed by the steps of the destructurings
-- that lead to the variable, outermost first. For example, `let ptr x = z.left` binds
-- `z.left.deref`. A field of `[case-open]` adds two steps, its constructor and its field.
-- The binders of other forms are roots, and each root is bound only once in a definition.
-- `Paths` establishes these invariants after elaboration, and the other passes keep them.
data Path = Path Name [Step]
          deriving (Eq,Ord)

-- the steps from the scrutinee of a destructuring form to its binders
data Step = SField Int Field       -- [proj]
          | SInjV Int Con          -- [case]
          | SPack                  -- [unpack]
          | SDeref                 -- [deref]
          | SCast                  -- [let-cast]
          | SFold                  -- [unfold]
          | SInjA Int Con         -- [case-a]: an explicit alternative
          | SRest [Int]           -- [case-a]: the default, with its excluded tags in order
          | SLo Int | SHi Int      -- [split-a]: the side and its threshold
          | SWhnf | SDelay         -- [if-whnf]
          | SScan | SRaw           -- [unbox]: the parts of the contents
          | SCredit                -- [destruct], [lock]: the rest of the block
          | SOpen Name             -- [case-open]
          | SSome                  -- [is-null]
          deriving (Eq,Ord)

instance Show Path where
  show (Path x ss) = show x ++ concatMap (('.':) . show) ss

instance Show Step where
  show s = case s of
             SField _ f -> show f
             SInjV _ c -> show c
             SPack     -> "pack"
             SDeref    -> "deref"
             SCast     -> "cast"
             SFold     -> "fold"
             SInjA _ c -> show c
             SRest is  -> "rest" ++ concatMap (('-':) . show) is
             SLo k     -> "lo-" ++ show k
             SHi k     -> "hi-" ++ show k
             SWhnf     -> "whnf"
             SDelay    -> "delay"
             SScan     -> "scan"
             SRaw      -> "raw"
             SCredit   -> "credit"
             SOpen c   -> show c
             SSome     -> "some"

isSplitStep :: Step -> Bool
isSplitStep SLo{} = True
isSplitStep SHi{} = True
isSplitStep _ = False

-- the constructor of an alternative of a sum, for reading the IR: steps and types compare by tag
newtype Con = Con Name

instance Eq Con where
  _ == _ = True

instance Ord Con where
  compare _ _ = EQ

-- shown by its stem, which is unique within its datatype
instance Show Con where
  show (Con c) = show (unqualifyFull c)

-- an alternative without a constructor of its own, named by its tag
tagCon :: Int -> Con
tagCon i = Con (newName ("inj" ++ show i))

-- the name of a field of a product, for reading the IR: steps and types compare by position
newtype Field = Field Name

instance Eq Field where
  _ == _ = True

instance Ord Field where
  compare _ _ = EQ

instance Show Field where
  show (Field f) = show (unqualify f)

-- a field without a name of its own, named by its position (the fields of a constructor are
-- named as in the source, `TypeInfo.conFieldNames`)
posField :: Int -> Field
posField i = Field (newName ("field" ++ show i))

root :: Name -> Path
root x = Path x []

-- The binder of a value of a type ⟨S | R⟩: a variable for each part, both always named, also
-- when their part is 𝟙.
data Bind = Bind{ bindScan :: Path, bindRaw :: Path }
          deriving (Eq,Ord,Show)

bindPaths :: Bind -> [Path]
bindPaths (Bind s r) = [s,r]

mapBind :: (Path -> Path) -> Bind -> Bind
mapBind f (Bind s r) = Bind (f s) (f r)

-- The binder named x of a value of type t: x names the part that holds the value (the scan
-- part of a pair or of a unit), and the other part has the name x@' (`partner`). So a value of
-- one sort is the variable x (`bindVal`).
bindAt :: VType -> Path -> Bind
bindAt t x
  | rawOnly t = Bind (partner x) x
  | otherwise = scanBind x

-- the value of the binder named x at type t (`bindAt`, `bindVal`)
valAt :: VType -> Path -> VVal
valAt t x = bindVal (bindAt t x) t

-- the binder named x of a value whose raw part is 𝟙
scanBind :: Path -> Bind
scanBind x = Bind x (partner x)

-- the variable of a binder at a type of one sort (`bindVal`), Nothing at a pair type
bindVar :: Bind -> VType -> Maybe Path
bindVar (Bind x y) t@(VType _ r)
  | rawOnly t = Just y
  | r == unitR = Just x
  | otherwise = Nothing

-- Koka names may end in primes but contain no @ (only hidden names do, never before a prime),
-- so x@' is not also the name of another variable
partner :: Path -> Path
partner (Path x ss) = Path (nameMapStem x (++ "@'")) ss

-- the variables of a binder at type t, with their types
bindTys :: Bind -> VType -> [(Path,Ty)]
bindTys (Bind x y) (VType s r) = [(x,S s),(y,R r)]

-- the variables of parameters, with their types
paramTys :: [(Bind,Mode,VType)] -> [(Path,Ty)]
paramTys ps = concat [bindTys x t | (x,_,t) <- ps]

bindVal :: Bind -> VType -> VVal
bindVal (Bind x y) t@(VType _ r)
  = VVal (if rawOnly t then SUnit else SVar x) (if r == unitR then RUnit else RVar y)

bindParts :: Bind -> VType -> VVal -> [(Path,VVal)]
bindParts (Bind x y) t@(VType _ rt) (VVal s r)
  = [(x,scanVal s) | not (rawOnly t)] ++ [(y,rawVal r) | rt /= unitR]

-- the parts of the contents of a box z (`[unbox]`)
contentsOf :: Path -> Bind
contentsOf (Path x ss) = Bind (Path x (ss ++ [SScan])) (Path x (ss ++ [SRaw]))

-- the binders of parameters
paramPaths :: [(Bind,Mode,VType)] -> [Path]
paramPaths ps = concat [bindPaths x | (x,_,_) <- ps]

-- the name under which the type of the hole is bound in the one-hole value of a context
nameHole :: Path
nameHole = root (newHiddenName "hole")

-- Values `Γ ⊢ v :q t`. As in the paper, a borrowed value is structural: a variable,
-- literal, `()`, `null` or function, or a type application, tuple, injection, pack, `some` or
-- cast of borrowed values. A unique value is a variable, a context `ctx K`, `()`, `null`, a
-- literal, or a tuple, injection, pack, `some` or cast of unique values. All other values are
-- owned.
--
-- Boxed values `Γ ⊢ a :q A`. Boxed variables are only operands (see `[var]`).
data AVal
  --   f : ∀ā. (q̄ V̄) -> W ∈ Σ    q̄ = ·
  --  ──────────────────────────────── [fun]
  --   ∅ ⊢ f :q ∀ā. (q̄ V̄) -> W
  --
  -- A top-level function used as a value is a static closure, at any mode. Only functions with
  -- owned parameters can be closures.
  = Fun Name

  --  ────────────── [unit]
  --   ∅ ⊢ () : 1
  | UnitA

  --   Γ ⊢ v : Aᵢ
  --  ──────────────────────── [inj-a]
  --   Γ ⊢ injᵢ v : ⊕ⱼ Aⱼ
  | InjA Int AType AVal

  --   data T⟨ā⟩ := A ∈ Σ    Γ ⊢ v : A[B̄/ā]
  --  ─────────────────────────────────────── [fold]
  --   Γ ⊢ fold v : T⟨B̄⟩
  --
  -- A no-op at run time.
  | Fold AType AVal

  --       Γ ⊢ v : S                          Γ ⊢ v : L
  --  ─────────────────── [whnf]          ─────────────────── [delay]
  --   Γ ⊢ whnf v : L ~> S                 Γ ⊢ delay v : L ~> S
  --
  -- No-ops at run time, as the lazy sum keeps the tags of L and S.
  | InjLazy Side AType AVal

  --   Γ ⊢ v : V
  --  ──────────────────── [box]
  --   Γ ⊢ box v : Box V
  --
  -- A fresh allocation (the paper's `alloc_n; box v`).
  | Box VVal

  --  ─────────────────────── [const]
  --   ∅ ⊢ const c : type(c)
  --
  -- A fresh allocation of a constant, as `[box]` (an owned pointer to it is printed as the
  -- bare literal, `"abc"`). A code generator may share one static block among all uses.
  | Constant Constant

  --   Γ ⊢ v : raw
  --  ────────────────────────────── [scalar]
  --   Γ ⊢ scalar v : Scalar raw
  --
  -- Allocates only if the value is not immediate.
  | Scalar RVal

  --   C : ∀ā. V̄ -> T⟨ā⟩ ∈ Σ    Γᵢ ⊢ vᵢ : Vᵢ[B̄/ā]
  --  ───────────────────────────────────────────── [open-con]
  --   Γ̄ ⊢ C[B̄](v̄) : T⟨B̄⟩
  --
  -- A constructor of an open datatype, whose constructors are spread over modules. It takes
  -- one value for each source field, each with its own layout.
  | OpenCon Name [AType] [VVal]

  --   ⌊Γ⌋, x̄ : V̄ | ∅ ⊢ e : W    q̄ = ·
  --  ───────────────────────────────────────── [lam]
  --   Γ ⊢ fn(x̄ :q̄ V̄) : W -> e : (q̄ V̄) -> W
  --
  -- A closure consumes its captures Γ, which are owned in its body (`⌊Γ⌋`). Its parameters
  -- are owned. As every binder of a V, a parameter `⟨x | y⟩ : ⟨S | R⟩` binds x : S and y : R
  -- (`Bind`); its mode is that of x.
  | Lam [(Bind,Mode,VType)] VType VExpr

  --   Γ ⊢ v : V    |V| = n
  --  ────────────────────────────── [box-at]
  --   Γ, r : ◇n ⊢ box@r v : Box V
  --
  -- Allocates the box in the block of a credit, or freshly if the credit is empty (the paper's
  -- `[box]`). A full credit needs no test.
  | BoxAt Path VVal

  deriving (Eq,Ord,Show)

-- Unboxed values `Γ ⊢ v :q V`.
data VVal = VVal SVal RVal deriving (Eq,Ord,Show)
data Val = SV SVal | RV RVal deriving (Eq,Ord,Show)
data RVal = RVar Path | RUnit | RLit RLit | RInj Int RType RVal | RTuple [RVal]
  deriving (Eq,Ord,Show)

data SVal
  --  ───────────────── [var]
  --   x :q S ⊢ x :q ⟨S | 𝟙⟩        x : R ⊢ x :q ⟨𝟙 | R⟩
  --
  -- As in the paper, a variable is a value only at an unboxed type. A V of both sorts is the
  -- `[pair]` of its variables (`bindVal`). A boxed variable (bound by
  -- `[case-a]`, `[deref]` or `[unfold]`) is only an operand: of a destructuring, `[unscalar]`,
  -- `[drop]`, `[dup]`, `[if-unique]` or `[app]`. It cannot be stored again as a boxed value.
  = SVar Path

  --  ─────────────── [unit]
  --   ∅ ⊢ () :q 𝟙
  | SUnit

  --  ───────────────────── [lit]
  --   ∅ ⊢ l :q type(l)
  --
  -- An immediate, at any mode.
  | SLit SLit

  --   Γ ⊢ v :q Vᵢ
  --  ──────────────────────── [inj]
  --   Γ ⊢ injᵢ v :q ⊕ⱼ Vⱼ
  | SInj Int SType SVal

  --   Γᵢ ⊢ vᵢ :q Vᵢ   (for each i)
  --  ──────────────────────────────────────────────── [tuple]
  --   Γ₁, ..., Γₙ ⊢ (v₁, ..., vₙ) :q ⊗ᵢ fᵢ: Vᵢ
  --
  -- The fields are named by their position (`posField`). The Vᵢ all have the same sort, so
  -- the product is a scan type or a raw type (`sortedProd`); a pair builds a mixed value.
  | STuple [SVal]

  --   Γ ⊢ v : A
  --  ───────────────── [ptr]
  --   Γ ⊢ ptr v : A*
  --
  -- A no-op at run time.
  | Ptr AType AVal

  --   Γ ⊢ v :q V[B̄/ā]
  --  ──────────────────────────── [pack]
  --   Γ ⊢ pack[B̄] v :q ∃ā. V
  | Pack SType [AType] SVal

  --   Γ ⊢ v :q (∀ā. A)*
  --  ──────────────────────────── [tyapp]
  --   Γ ⊢ v[B̄] :q (A[B̄/ā])*
  --
  -- The paper's `[inst]`, on pointers so that it keeps the memory layout.
  | TyApp SVal [AType]

  --   Γ ⊢ v :q A*
  --  ──────────────────── [up]
  --   Γ ⊢ up v :q any*
  --
  -- A cast to Koka's top type `any`, for front ends whose typing the IR cannot express (such
  -- as erased dependent types). A no-op at run time that keeps the mode. The cast back is
  -- `[let-cast]`.
  | Up SVal

  --  ────────────────────── [no-reuse]
  --   ∅ ⊢ no-reuse n : ◇n
  --
  --   |V| = n
  --  ─────────────────────────────────────────────── [no-reuse-desc]
  --   ∅ ⊢ no-reuse n [k; p : V] : ◇n[k; p : V]
  --
  -- An empty credit. It satisfies every description, so it can take the description of the
  -- credit in the other branches.
  | NoReuse Int (Maybe Contents)

  -- Constructor contexts (see "Constructor contexts" at the top) are built from a one-hole
  -- value K, whose hole lies in a field of a block that K allocates:
  --
  --   K ::= □ | ptr C          C ::= fold C | injᵢ C | whnf C | delay C | box F | box@r F
  --   F ::= K | (F, v) | (v, F)
  --
  -- The hole occurs exactly once, in K (not in the values v beside the path, nor in a closure).
  --
  --  ───────────────── [hole]
  --   □ : B* ⊢ □ : B*
  | Hole

  --   Γ, □ : B* ⊢ K : A*    K ≠ □
  --  ────────────────────────────── [ctx]
  --   Γ ⊢ ctx K :! ctx⁺⟨A,B⟩
  --
  --  ────────────────────────── [ctx-empty]
  --   ∅ ⊢ ctx □ :! ctx⟨A,A⟩
  --
  -- A fresh context is unique. The annotation is B. Code generation records the context path
  -- in the headers of the blocks on the way to `□`.
  | Context AType SVal

  --   Γ ⊢ v :q S
  --  ──────────────────── [some]
  --   Γ ⊢ some v :q S?
  --
  -- A value that is not null. A no-op at run time. The `some` of a pair is
  -- `⟨some s | r⟩` (`Build.someVal`).
  | Some SVal

  --   S contains no credits or cells
  --  ─────────────────────────── [null]
  --   ∅ ⊢ null[S] :q S?
  --
  -- The dummy value of a yield. It has every mode, as `:! S?` promises nothing about the null.
  -- Code generation fills its niche (`CGen.yieldedValue`). The null of a pair is
  -- `⟨null[S] | d⟩` with the raw dummy d (`Build.nullVal`).
  | Null SType
  deriving (Eq,Ord,Show)

-- Embeddings of single-sort values. Passes that visit an operand of
-- either sort use these to share their recursion.
scanVal :: SVal -> VVal
scanVal s = VVal s RUnit

rawVal :: RVal -> VVal
rawVal r = VVal SUnit r

whole :: Val -> VVal
whole (SV s) = scanVal s
whole (RV r) = rawVal r

scanValue :: VVal -> SVal
scanValue (VVal s RUnit) = s
scanValue v = error ("expected a scan value: " ++ show v)

rawValue :: VVal -> RVal
rawValue (VVal SUnit r) = r
rawValue v = error ("expected a raw value: " ++ show v)

singleVal :: VVal -> Val
singleVal (VVal s RUnit) = SV s
singleVal (VVal SUnit r) = RV r
singleVal v = error ("expected a single sort: " ++ show v)

varPathOf :: VVal -> Maybe Path
varPathOf (VVal (SVar x) RUnit) = Just x
varPathOf (VVal SUnit (RVar x)) = Just x
varPathOf _ = Nothing

pattern Var :: Path -> VVal
pattern Var x <- (varPathOf -> Just x)

pattern PartVar :: Path -> Val
pattern PartVar x <- (whole -> Var x)

-- A path renaming carries no sort. Keep the sort at its occurrence.
renameVar :: VVal -> Path -> VVal
renameVar v = if hasRaw v then rawVar else scanVar

scanVar :: Path -> VVal
scanVar = scanVal . SVar

rawVar :: Path -> VVal
rawVar = rawVal . RVar

pattern UnitV :: VVal
pattern UnitV = VVal SUnit RUnit

pattern Lit :: RLit -> VVal
pattern Lit l = VVal SUnit (RLit l)

pattern Small :: SLit -> VVal
pattern Small l = VVal (SLit l) RUnit

pattern VPtr :: AType -> AVal -> VVal
pattern VPtr a v = VVal (Ptr a v) RUnit

pattern VHole :: VVal
pattern VHole = VVal Hole RUnit

pattern VNoReuse :: Int -> Maybe Contents -> VVal
pattern VNoReuse n p = VVal (NoReuse n p) RUnit

pattern VNull :: VType -> VVal
pattern VNull t <- VVal (Null (scanV -> t)) RUnit where
  VNull t = scanVal (Null (onlyScan t))

onlyScan :: VType -> SType
onlyScan (VType s (RProd [])) = s
onlyScan t = error ("expected scan type: " ++ show t)

pattern VPack :: VType -> [AType] -> VVal -> VVal
pattern VPack t ts v <- VVal (Pack (scanV -> t) ts (scanVal -> v)) RUnit where
  VPack t ts v = scanVal (Pack (onlyScan t) ts (scanValue v))

pattern VTyApp :: VVal -> [AType] -> VVal
pattern VTyApp v ts <- VVal (TyApp (scanVal -> v) ts) RUnit where
  VTyApp v ts = scanVal (TyApp (scanValue v) ts)

pattern VUp :: VVal -> VVal
pattern VUp v <- VVal (Up (scanVal -> v)) RUnit where
  VUp v = scanVal (Up (scanValue v))

pattern VContext :: AType -> VVal -> VVal
pattern VContext t v <- VVal (Context t (scanVal -> v)) RUnit where
  VContext t v = scanVal (Context t (scanValue v))

pattern VSome :: VVal -> VVal
pattern VSome v <- VVal (Some (scanVal -> v)) RUnit where
  VSome v = scanVal (Some (scanValue v))

tupleValues :: VVal -> Maybe [VVal]
tupleValues (VVal (STuple vs) RUnit) = Just (map scanVal vs)
tupleValues (VVal SUnit (RTuple vs)) = Just (map rawVal vs)
tupleValues _ = Nothing

pattern Tuple :: [VVal] -> VVal
pattern Tuple vs <- (tupleValues -> Just vs) where
  Tuple vs | any hasRaw vs = rawVal (RTuple (map rawValue vs))
           | otherwise = scanVal (STuple (map scanValue vs))

hasRaw :: VVal -> Bool
hasRaw (VVal _ RUnit) = False
hasRaw _ = True

injection :: VVal -> Maybe (Int,VType,VVal)
injection (VVal (SInj i t v) RUnit) = Just (i,scanV t,scanVal v)
injection (VVal SUnit (RInj i t v)) = Just (i,VType unitS t,rawVal v)
injection _ = Nothing

pattern Inj :: Int -> VType -> VVal -> VVal
pattern Inj i t v <- (injection -> Just (i,t,v)) where
  Inj i t v = case t of
    VType s (RProd []) -> scanVal (SInj i s (scanValue v))
    VType (SProd []) r -> rawVal (RInj i r (rawValue v))
    _ -> error ("injection into " ++ show t)

mixedValue :: VVal -> Maybe (VVal,VVal)
mixedValue (VVal SUnit _) = Nothing
mixedValue (VVal _ RUnit) = Nothing
mixedValue (VVal s r) = Just (scanVal s,rawVal r)

pattern Pair :: VVal -> VVal -> VVal
pattern Pair s r <- (mixedValue -> Just (s,r)) where
  Pair s r = VVal (scanValue s) (rawValue r)

{-# COMPLETE Var, UnitV, Lit, Small, Inj, Tuple, Pair, VPtr, VHole, VNoReuse, VNull, VPack, VTyApp, VUp, VContext, VSome #-}

-- A recursive join point `j⟨ā⟩(x̄ :q̄ V̄) = e` of a group (`[join-rec]`).
data JoinDef = JoinDef{ joinName :: Name, joinTVars :: [TVar], joinParams :: [(Bind,Mode,VType)], joinBody :: VExpr }
  deriving (Eq,Ord,Show)

-- Expressions `Γ | J ⊢ e : W`. As in the paper, expressions always have an unboxed type.
data VExpr
  --   Γ ⊢ v :q V
  --  ────────────────── [ret]
  --   Γ ⊢ ret v :q V
  = Ret VVal

  --   Γ₁, ^Γ₂ | ∅ ⊢ e₁ : ⟨S | R⟩    Γ₂, x : S, y : R | J ⊢ e₂ : W
  --  ──────────────────────────────────────────────────────────── [let]
  --   Γ₁, Γ₂ | J ⊢ let ⟨x | y⟩ : ⟨S | R⟩ = e₁ in e₂ : W
  --
  --   Γ₁, ^Γ₂ | ∅ ⊢ e₁ :! ⟨S | R⟩    Γ₂, x :! S, y : R | J ⊢ e₂ : W
  --  ──────────────────────────────────────────────────────────── [let-unique]
  --   Γ₁, Γ₂ | J ⊢ let ⟨x | y⟩ : ⟨S | R⟩ = e₁ in e₂ : W
  --
  -- The binder is unique if every tail position of e₁ has a unique result: a unique value, a
  -- call of a function with a unique result, `[ctx-append]` or `[ctx-copy]`. Both binders
  -- are roots.
  | Let Bind VType VExpr VExpr

  --   x : ∀ā. ⟨S | R⟩ ∈ Σ    Γ, y :* S[B̄/ā], y' : R | J ⊢ e : W
  --  ──────────────────────────────────────────────────────────── [let-glob]
  --   Γ | J ⊢ let glob ⟨y | y'⟩ = x[B̄] in e : W
  --
  -- Reads a top-level value into a persistent variable (see "Structural rules"): the top
  -- blocks of every top-level value are never counted (C generation makes them static or
  -- persistent), so a use of y needs no reference counting. The binders are roots.
  | LetGlob Bind Name [AType] VExpr

  --  ───────────────────────────── [unreachable]
  --   Γ | J ⊢ unreachable s? : W
  --
  -- An impossible alternative, such as the thunks of a forced value. Γ may hold anything,
  -- including credits and cells. Code generation aborts, with the message s if there is one,
  -- unless the client assumes that it is not reached (`optAssumeUnreachable`).
  | Unreachable (Maybe String) VType

  --   Γ | ∅ ⊢ e : U    (U, V) is (A*?, A*) or (A*? ⊗ World, A* ⊗ World)
  --  ─────────────────────────────────────────────────────────────────── [cast-ev]
  --   Γ | J ⊢ cast-ev[U, V] e : V
  --
  -- Removes the `?` of a pointer without a test: a no-op at run time, and a known hole in the
  -- typing. Elaboration emits it only where Koka passes the dummy of a yield on as a value
  -- (whose pointer is the shared `box-any`): in `std/core/hnd`'s `protect-prompt`, for the result
  -- of `yield-to-final` where Koka types it as total. There the dummy is only passed on,
  -- duplicated or dropped. Everywhere else a `?` is removed by `[is-null]`. It is an expression,
  -- like `[gen]`; the annotation U is the type of e, which does not follow from e (as the type
  -- of a `let` binder). The result is owned.
  | CastEv VType VType VExpr

  --   Γ contains no World    Γ, k : World | ∅ ⊢ e : W ⊗ World
  --  ───────────────────────────────────────────────────────── [total]
  --   Γ | J ⊢ total k. e : W
  --
  -- A region of code without a token whose body needs one: it makes the token k, and drops
  -- the token of the result of e. Koka's typing contains the effects inside the region (a
  -- handled effect, a local variable, a total instance of an effect-polymorphic function, or
  -- `unsafe-total`), which are ordered by k, but the region is not ordered against the code
  -- around it. As no token is in scope, a region cannot occur in token-threaded code, where
  -- it would forget the order of effects. The binder k is a root. Code generation emits e.
  | Total Path VExpr

  --   f : ∀ā. (q̄ V̄) -> q W ∈ Σ    Γᵢ ⊢ vᵢ :qᵢ Vᵢ[B̄/ā]
  --  ───────────────────────────────────────────────── [call]
  --   Γ₁, ..., Γₙ ⊢ f[B̄](v₁, ..., vₙ) :q W[B̄/ā]
  --
  -- The modes come from the signature of f.
  | Call Name [AType] [VVal]

  --   Γ₀ ⊢ v : (V̄) -> W    Γᵢ ⊢ vᵢ : Vᵢ
  --  ──────────────────────────────────────── [app]
  --   Γ₀, Γ₁, ..., Γₙ ⊢ v(v₁, ..., vₙ) : W
  --
  -- Applying a closure consumes it. The parameters of closures are always owned.
  | App Path [VVal]

  -- Destructuring. As in the paper, destructuring borrows its scrutinee and has no mode; only
  -- `[destruct]` and `[lock]` take ownership. For a variable scrutinee z, the
  -- binders are children of z (see "Structural rules"): they are owned where z is owned, and
  -- those that stand for z itself are unique where z is unique. For any other scrutinee, the
  -- binders are roots that borrow the variables of the scrutinee in the whole alternative.
  -- `[proj]` and `[case]` work on either sort: their V is an S or an R (`Val`), and each
  -- binder is one variable of that sort.
  --
  --   Γ₁ ⊢ v :^ ⊗ⱼ fⱼ: Vⱼ    Γ₂, x :^ Vᵢ ⊢ e : W
  --  ──────────────────────────────────────────── [proj]
  --   Γ₁, Γ₂ ⊢ let x = v.fᵢ in e : W
  --
  -- Binds field i of a product; the other fields stay available. Products are logical: their
  -- fields are in source order and may be products themselves, and code generation lays out
  -- their leaves in memory order (`Layout.layout`). A pair is not a product.
  | Proj Val Int Path VExpr

  --   Γ₁ ⊢ v :^ ⊕ᵢ Vᵢ    Γ₂, xᵢ :^ Vᵢ ⊢ eᵢ : W   (for each i)
  --  ────────────────────────────────────────────────────────── [case]
  --   Γ₁, Γ₂ ⊢ case v of { injᵢ xᵢ -> eᵢ } : W
  --
  -- Every alternative occurs once, in the order in which to test them. Each Vᵢ has the
  -- sort of the sum or is unit. For a variable scrutinee z, branch i substitutes injᵢ xᵢ
  -- for z in credit descriptions.
  | CaseV Val [(Int,Path,VExpr)]

  --   Γ₁ ⊢ v :^ ⊕ⱼ∈J Aⱼ    Γ₂, xᵢ :^ Aᵢ ⊢ eᵢ : W (i ∈ I)    Γ₂, d :^ ⊕ⱼ∈J\I Aⱼ ⊢ e : W
  --  ──────────────────────────────────────────────────────────────────────────── [case-a]
  --   Γ₁, Γ₂ ⊢ case v of { injᵢ xᵢ -> eᵢ; _ d -> e } : W
  --
  -- The indices are distinct and belong to the sum. The default is nonempty and keeps the tags
  -- of the remaining alternatives; without one, every alternative occurs. The binders are the
  -- block of v, with the tags of their alternatives (tag(xᵢ) = i).
  | CaseA Path [(Int,Path,VExpr)] (Maybe (Path,VExpr))

  --   Γ₁ ⊢ v :^ ⊕ᵢ∈J Aᵢ    Γ₂, x :^ ⊕ᵢ∈J,i<k Aᵢ ⊢ e₁ : W    Γ₂, y :^ ⊕ᵢ∈J,i≥k Aᵢ ⊢ e₂ : W
  --  ─────────────────────────────────────────────────────────────────────────── [split-a]
  --   Γ₁, Γ₂ ⊢ split v at k of { x -> e₁; y -> e₂ } : W
  --
  -- Both sides are nonempty sums and keep their tags.
  | SplitA Path Int (Path,VExpr) (Path,VExpr)

  --   Γ₁ ⊢ v :^ L ~> S    Γ₂, s :^ S ⊢ e₁ : W    Γ₂, l :^ L ⊢ e₂ : W
  --  ──────────────────────────────────────────────────────────────── [if-whnf]
  --   Γ₁, Γ₂ ⊢ if-whnf v of { whnf s -> e₁; delay l -> e₂ } : W
  --
  -- Tests whether a lazy value is evaluated, by its tag. As for `[split-a]`, both sides keep
  -- their tags.
  | IfWhnf Path (Path,VExpr) (Path,VExpr)

  --   Γ₁ ⊢ v :^ A*    Γ₂, x :^ A ⊢ e : W
  --  ───────────────────────────────────── [deref]
  --   Γ₁, Γ₂ ⊢ let ptr x = v in e : W
  | Deref SVal Path VExpr

  --   Γ₁ ⊢ v :^ A*    Γ₂, x :^ B* ⊢ e : W
  --  ───────────────────────────────────── [let-cast]
  --   Γ₁, Γ₂ ⊢ let cast[B] x = v in e : W
  --
  -- A pointer cast, for front ends whose typing the IR cannot express (such as Lean's two types
  -- of an object with computed fields, or Koka's effect variables, which leave `?`s and tokens
  -- under a pointer to the instance: a function that never yields used as one that may, or one
  -- whose effect variable is instantiated at a total effect, `Build.castTo`). It is unchecked:
  -- nothing relates A to B, so a destructuring of x must not move above the test that
  -- justifies the cast. For a variable scrutinee z, the binder is z.cast, an alias of z (its
  -- pointer at another type), which is owned and unique where z is. Unlike the binders of
  -- other destructurings, it has a pointer type, so it is a value. A cast of z while z.cast is
  -- in scope casts z.cast (`Paths`).
  | LetCast SVal AType Path VExpr

  --   data T⟨ā⟩ := A ∈ Σ    Γ₁ ⊢ v :^ T⟨B̄⟩    Γ₂, x :^ A[B̄/ā] ⊢ e : W
  --  ──────────────────────────────────────────────────────────────── [unfold]
  --   Γ₁, Γ₂ ⊢ let fold x = v in e : W
  | Unfold Path Path VExpr

  --   Γ₁ ⊢ z :^ Box ⟨S | R⟩    Γ₂, z.scan :^ S, z.raw : R ⊢ e : W
  --  ────────────────────────────────────────────────────────── [unbox]
  --   Γ₁, Γ₂ ⊢ let box ⟨z.scan | z.raw⟩ = z in e : W
  --
  -- Copies the contents out of the block. Their scan part is a child of z, and their raw part,
  -- a copy, needs no mode. The owned unbox is `[destruct]`.
  | Unbox Path Bind VExpr

  --   Γ₁ ⊢ v :^ Scalar raw    Γ₂, x : raw ⊢ e : W
  --  ───────────────────────────────────────────── [unscalar]
  --   Γ₁, Γ₂ ⊢ let scalar x = v in e : W
  --
  -- Copies the contents, which are trivial, so x is a root. Like `[unbox]`, it only reads the
  -- scalar, which is dropped separately (a scalar is never reused, so an owned read would only
  -- combine the read with the drop).
  | Unscalar Path Path VExpr

  --   Γ₁ ⊢ v :^ ∃ā. S    Γ₂, x :^ S[b̄/ā] ⊢ e : W    b̄ ∉ ftv(Γ₂, W)
  --  ────────────────────────────────────────────────────────────────── [unpack]
  --   Γ₁, Γ₂ ⊢ let pack[b̄] x = v in e : W
  --
  -- For a variable scrutinee z, credit descriptions substitute pack[b̄] x for z.
  | Unpack SVal [TVar] Path VExpr

  --   Γ₁ ⊢ v :^ S?    Γ₂, x :^ S ⊢ e₂ : W    Γ₂ ⊢ e₃ : W
  --  ───────────────────────────────────────────────── [is-null]
  --   Γ₁, Γ₂ ⊢ is-null v of { null -> e₃; x -> e₂ } : W
  --
  -- The value branch runs only with a valid S: if v is not null, it runs; if v is null and S
  -- is full, either branch may run (code generation takes the value branch without a test).
  -- For a variable scrutinee z, the binder is z.some, which stands for z itself, and z is
  -- trivial in the null branch: the null holds no references (its pointers, to a shared
  -- block, are never dropped).
  | IsNull SVal VExpr (Path,VExpr)

  --   Γ₁ ⊢ v :^ raw    type(lᵢ) = raw    Γ₂ ⊢ eᵢ : W    Γ₂ ⊢ e : W
  --  ──────────────────────────────────────────────────────────────── [case-lit]
  --   Γ₁, Γ₂ ⊢ case v of { lᵢ -> eᵢ; _ -> e } : W
  --
  -- Only on raw types: a front end compares `int*` and `string*` values by calls.
  | CaseLit RVal [(RLit,VExpr)] VExpr

  --   Γ₁ ⊢ v :^ T⟨B̄⟩    Cᵢ : ∀ā. V̄ᵢ -> T⟨ā⟩ ∈ Σ    Γ₂, x̄ᵢ :^ V̄ᵢ[B̄/ā] ⊢ eᵢ : W    Γ₂ ⊢ e : W
  --  ──────────────────────────────────────────────────────────────────────────────── [case-open]
  --   Γ₁, Γ₂ ⊢ case v of { Cᵢ(x̄ᵢ) -> eᵢ; _ -> e } : W
  --
  -- Matches on the tag of an open datatype; the default is required. Each field binds a
  -- variable per part (`Bind`). For a variable v, the scan binders are the fields of the
  -- product `v.C` (just `v.C` if there is one field), and the raw binders are roots.
  | CaseOpen Path [(Name,[Bind],VExpr)] VExpr

  --   Γ | ∅ ⊢ e : A*    ā ∉ ftv(Γ)
  --  ──────────────────────────────── [gen]
  --   Γ | J ⊢ gen ā. e : (∀ā. A)*
  --
  -- The introduction form of `[tyapp]`. It is an expression, as Koka generalizes any total
  -- expression, not only values; this is sound because the result is a pointer. Its body sees
  -- no token of Γ: it may be a `[total]` region, which elaboration trusts. The paper's `[gen]`
  -- on a value `v : A` is `gen ā. ret (ptr v)`.
  | Gen [TVar] VExpr

  --   Γ | ∅ ⊢ e : W
  --  ──────────────────────────────── [exceptional]
  --   Γ | J ⊢ exceptional e : W
  --
  -- A path that is outside the guarantees of `fip` and `fbip` functions, such as the yielding
  -- branch of a flag test: `CheckFip` does not check a path that reaches it (as one that ends
  -- in `unreachable`). Code generation emits e.
  | Exceptional VExpr

  --       Γ ⊢ e : W                             Γ ⊢ e : W
  --  ─────────────────────────── [drop]   ───────────────────────────────── [drop-ctx]
  --   Γ, x : A ⊢ drop x; e : W            Γ, x : ctx⟨A,B⟩ ⊢ drop x; e : W
  --
  -- Other unboxed values are dropped by destructuring them (`Passes.Common.dropValue`).
  -- Dropping a context drops its `res`.
  | Drop Path VExpr

  --   Γ, t.scan : S, r : ◇n[tag(t); ⟨t.scan | t.raw⟩ : V] | J ⊢ e : W    t : Box V    |V| = n
  --  ──────────────────────────────────────────────────────────────────────────────── [reuse]
  --   Γ, t : Box V, t.scan : S | J ⊢ let r = reuse t in e : W
  --
  -- Consumes t: its contents become owned, and its block a credit, full if t was unique (and
  -- empty otherwise). As for `[destruct]`, the contents must have been read. Like the binder of
  -- `[copy-credit]`, r is a new root. Its definition (`Query.reuseDef`):
  --
  --   let r = reuse t in e  ≜  let r = if-unique t then (let @ t.credit = t in ret t.credit)
  --                                    else (dup t.scan; drop t; ret no-reuse) in e
  --
  -- `DropSpec` expands it (see its header); the passes after it and code generation accept it
  -- too, and code generation expands it by its definition.
  | ReuseBox Path Path VExpr

  --       Γ ⊢ e : W
  --  ─────────────────────────── [free]
  --   Γ, r : ◇n ⊢ free r; e : W
  --
  -- Frees the block of a credit, if it has one. A full credit needs no test.
  | Free Path VExpr

  --   Γ, xⁿ : t ⊢ e : W    n ≥ 1    t is not a credit or a cell
  --  ──────────────────────────────── [dup]
  --   Γ, x :^ t ⊢ dup[n] x; e : W
  --
  -- x gains n owned references under the same name, so it is still a child of its parent.
  -- With `[contract]`, x also stays available borrowed. A boxed operand is duplicated through
  -- its pointer.
  | Dup Int Path VExpr

  --   Γ, x :! Box V ⊢ e₁ : W    Γ, x : Box V ⊢ e₂ : W    |V| defined
  --  ────────────────────────────────────────────────────────────────── [if-unique]
  --   Γ, x : Box V ⊢ if-unique x then e₁ else e₂ : W
  --
  --   Γ, c : ◆n | J ⊢ e₁ : W    Γ, c : cell_n⟨τ⟩ | J ⊢ e₂ : W
  --  ───────────────────────────────────────────────────────────── [if-unique-cell]
  --   Γ, c : cell_n⟨τ⟩ | J ⊢ if-unique c then e₁ else e₂ : W
  --
  -- Tests whether a box or a cell is unique (`DropSpec`). Nobody else sees a unique cell, so
  -- it is just an empty block: a full credit.
  | IfUnique Path VExpr VExpr

  --   Γ, r : ◆n[k; p : V] ⊢ e₁ : W    Γ ⊢ e₂ : W
  --  ─────────────────────────────────────────────── [if-full]
  --   Γ, r : ◇n[k; p : V] ⊢ if-full r then e₁ else e₂ : W
  --
  -- Tests whether a credit holds a block (`ExpandReuse`).
  | IfFull Path VExpr VExpr

  --   Γ, z.scan :^ S, z.credit : ◆n[tag(z); ⟨z.scan | z.raw⟩ : V] ⊢ e : W    |V| = n
  --  ──────────────────────────────────────────────────────────────────────── [destruct]
  --   Γ, z :! Box V, z.scan :^ S ⊢ let @ z.credit = z in e : W
  --
  -- The paper's `[destruct]`, and the inverse of `[box-at]`: a unique box whose contents were
  -- read splits into its contents and its block, which becomes the credit `z.credit`. No
  -- reference counts change. The body consumes both children instead of z. The description of
  -- the credit names the contents, which the block still holds until it is written.
  | Destruct Path VExpr

  --   Γ, z :^ Box V, r : ◆n[tag(z); ⟨z.scan | z.raw⟩ : V] ⊢ e : W    |V| = n
  --  ─────────────────────────────────────────────────────────────────── [copy-credit]
  --   Γ, z :^ Box V ⊢ let @copy r = z in e : W
  --
  -- Like `[destruct]`, but for a box that may be shared: the credit r is a fresh block that
  -- holds a bitwise copy of z, with the same tag. No reference counts change, as the block of z
  -- still holds the copied fields. As the credit has the same description as in `[destruct]`,
  -- the branches of an `[if-unique]` can agree on it (`FillCredits`).
  | CopyCredit Path Path VExpr

  --   Γ, z :^ Box V, r : ◆n[tag(z); _ : V] ⊢ e : W    |V| = n
  --  ─────────────────────────────────────────────────────── [alloc-credit]
  --   Γ, z :^ Box V ⊢ let @alloc r = z in e : W
  --
  -- Like `[copy-credit]`, but the fresh block only has the header of z: its contents are unknown,
  -- so a box written into it writes all fields. A credit can forget its contents, so this one
  -- can stand for a described credit of the other branch of an `[if-unique]` (`FillCredits`).
  -- The block of z is not read.
  | AllocCredit Path Path VExpr

  --   Γ, z.scan :^ S, z.credit : cell_|V|⟨τ⟩ | J ⊢ e : W    V = ⟨S | R⟩
  --  ──────────────────────────────────────────────────────────────────── [lock]
  --   Γ, z : Box V, z.scan :^ S | J ⊢ let lock z.credit = z in e : W
  --                 (z = y.fold.delay.p.injⱼ with y : τ, p ∈ {lo,hi}*)
  --
  -- Like `[destruct]`, but for an owned thunk that may be shared (the `delay` step shows that
  -- z is a thunk). Its contents are taken out, and its block becomes the cell `z.credit`,
  -- which `[memoize]` must fill (or `[if-unique-cell]` frees). Consuming both children
  -- consumes z, and so the pointer it was matched from.
  | Lock Path VExpr

  --   Γ_c, x̄ :q̄ V̄ | J ⊢ e₁ : W    Γ, Γ_c | J, j : Γ_c; ∀ā. (q̄ V̄) -> W ⊢ e₂ : W    ā ∉ ftv(Γ_c, W)
  --  ────────────────────────────────────────────────────────────────────────────────── [join]
  --   Γ, Γ_c | J ⊢ join j⟨ā⟩(x̄ :q̄ V̄) = e₁ in e₂ : W
  --
  -- A join point captures the variables Γ_c that are free in its body (but not the children
  -- of other free variables), with their modes: as it runs at most once, in the scope of its
  -- definition, it may also capture unique and borrowed variables. It is not recursive, but
  -- its body may jump to outer joins.
  -- As J is ∅ outside tail positions, every jump is a tail call. A borrowed parameter
  -- needs its arguments to stay alive throughout the join body. Perceus makes it owned
  -- if a jump may need to release a reference after the borrow. Captures come from
  -- elaboration, `Anf`, `DropSpec`, `StaticArgs` and `ExpandReuse`; Perceus passes them owned
  -- at the jumps (or borrowed, where they hold no references). A captured variable is not
  -- bound again in e₂. The descriptions in V̄ do not mention x̄. The type parameters ā
  -- abstract over existentials that are unpacked before the jumps (`Elab.Match`).
  --
  | Join Name [TVar] [(Bind,Mode,VType)] VExpr VExpr

  --   ^Γ_c, x̄ᵢ :q̄ᵢ V̄ᵢ | J_rec ⊢ eᵢ : W   (for each i)
  --   Γ, Γ_c | J, J_rec ⊢ e : W    āᵢ ∉ ftv(Γ_c, W)
  --  ────────────────────────────────────────────────────────────────────────────────── [join-rec]
  --   Γ, Γ_c | J ⊢ join rec : W { j₁⟨ā₁⟩(x̄₁ :q̄₁ V̄₁) = e₁; ...; jₙ⟨āₙ⟩(x̄ₙ :q̄ₙ V̄ₙ) = eₙ } in e : W
  --                 (J_rec = j₁ : ^Γ_c; ∀ā₁. (q̄₁ V̄₁) -> W, ..., jₙ : ^Γ_c; ∀āₙ. (q̄ₙ V̄ₙ) -> W)
  --
  -- A loop of mutually recursive join points: the group is in scope in its bodies, which may
  -- run many times. They therefore only borrow their captures Γ_c (those of all bodies), which
  -- are consumed after the loop if they are owned, and a captured variable is not bound again
  -- in e. The bodies cannot jump to outer joins, and have the result mode of the context. The
  -- parameters may have any mode: a borrowed one is lent anew by every jump. W is annotated for
  -- the jumps in the bodies. Recursive joins come from tail calls within a group of functions
  -- (`TailRec`, after Perceus), and are closed until `StaticArgs` turns invariant borrowed
  -- parameters into captures. (Not in the paper.)
  | JoinRec VType [JoinDef] VExpr

  -- Operations on contexts and cells. They write to memory that they did not allocate, or
  -- change reference counts, so they are expressions and cannot be duplicated or reordered
  -- like values. Their operands are values.
  --
  --   Γ₁ ⊢ c₁ :! ctx^f₁⟨A,B⟩    Γ₂ ⊢ c₂ :! ctx^f₂⟨B,C⟩
  --  ──────────────────────────────────────────────────── [ctx-append]
  --   Γ₁, Γ₂ | J ⊢ c₁ ++ c₂ :! ctx^(f₁ ∨ f₂)⟨A,C⟩
  --
  -- Plugs the `res` of c₂ into the hole of c₁ in place, and keeps the hole of c₂. An empty c₂
  -- gives c₁. If c₂ is nonempty, this is TRMC's step and needs no test.
  | Append SVal SVal

  --   Γ₁ ⊢ c :! ctx⟨A,B⟩    Γ₂ ⊢ v : B*
  --  ─────────────────────────────────── [plug]
  --   Γ₁, Γ₂ | J ⊢ c[v] : A*
  --
  -- Fills the hole in place, without a test. The empty context gives v itself, which may be
  -- shared, so the result is owned.
  | Plug SVal SVal

  --   Γ ⊢ c : ctx^f⟨A,B⟩
  --  ───────────────────────────────── [ctx-copy]
  --   Γ | J ⊢ ctx-copy c :! ctx^f⟨A,B⟩
  --
  -- Copies the path if `res` is shared. Elaboration uses it before plugging or appending a
  -- context that may be shared, and where a closure passes a captured context to a unique
  -- parameter.
  | CtxCopy SVal

  --   data T⟨ā⟩ := L ~> S ∈ Σ    Sₖ[B̄/ā] = Box V    Γ ⊢ v : V    |V| ≤ n
  --  ──────────────────────────────────────────────────────────────────── [memoize]
  --   Γ, c : cell_n⟨T⟨B̄⟩⟩ | J ⊢ memoize c (whnf (injₖ v)) : T⟨B̄⟩*
  --
  --   data T⟨ā⟩ := L ~> S ∈ Σ    Lₖ[B̄/ā] = Box V    Γ ⊢ v : V    |V| ≤ n
  --  ──────────────────────────────────────────────────────────────────── [memoize-delay]
  --   Γ, c : cell_n⟨T⟨B̄⟩⟩ | J ⊢ memoize c (delay (injₖ v)) : T⟨B̄⟩*
  --
  -- Writes alternative k into the block of the cell, keeping its reference count, and returns
  -- the block. A strict k is the paper's `memoize`; a thunk k replaces the thunk by another
  -- (Koka's step mode), and the indirection is the paper's `indirect`.
  --
  --   data T⟨ā⟩ := L ~> S ∈ Σ    (L ~> S)ₖ[B̄/ā] = Box V    Γ ⊢ v : V
  --  ──────────────────────────────────────────────────────────── [memoize-ptr]
  --   Γ, x : T⟨B̄⟩* | J ⊢ memoize x (d (injₖ v)) : T⟨B̄⟩*
  --
  -- Only in input programs, before `Passes.LazyUpdate`: Koka's `memoize(x, v)` is the indirection
  -- to v written over the lazy value x under evaluation. `Passes.LazyUpdate` makes x a cell, and
  -- `CheckLinear` (after it) rejects this rule.
  | Memoize SVal Side Int VVal

  --   j : Γ_c; ∀ā. (q̄ V̄) -> W ∈ J    Γᵢ ⊢ vᵢ :qᵢ Vᵢ[B̄/ā]
  --  ──────────────────────────────────────────────────────── [jump]
  --   Γ_c, Γ₁, ..., Γₙ | J ⊢ jump j[B̄](v₁, ..., vₙ) : W
  --
  -- A jump passes the captures of the join point as well as its arguments.
  | Jump Name [AType] [VVal]
  deriving (Eq,Ord,Show)

-- Definitions `⊢ def`, with `f : ∀ā. (q̄ V̄) -> q W ∈ Σ` and `x : ∀ā. V ∈ Σ`
data Def
  --   x̄ :q̄ V̄ | ∅ ⊢ e :q W
  --  ──────────────────────────────── [deffun]
  --   ⊢ fun f⟨ā⟩(x̄ :q̄ V̄) :q W = e
  --
  -- The result is owned or unique. Elaboration, imported functions and closures only have
  -- owned results. Whether a function is inlined (`defInline`) does not change its typing:
  -- C generation defines an `inline` function (`InlineAlways`) in the header, where other
  -- modules can inline it, and no other (`noinline` or unannotated `InlineAuto`). Nor do the
  -- passes that a definition opts out of (`defPasses`).
  = DefFun{ defName :: Name, defParams :: [TVar], defArgs :: [(Bind,Mode,VType)], defResMode :: Mode, defRes :: VType, defBody :: VExpr, defInline :: DefInline, defPasses :: DefPasses }

  --   ∅ | ∅ ⊢ e : V
  --  ───────────────────────── [defval]
  --   ⊢ val x⟨ā⟩ : V = e
  --
  -- A top-level value. It may be polymorphic. It is initialised when the module is loaded, or
  -- on demand (`defInit`): at its first use, once, if its body is pure (`Passes.ExtractClosed`).
  | DefVal{ defName :: Name, defParams :: [TVar], defInit :: ValInit, defType :: VType, defBody :: VExpr }
  deriving (Eq,Ord,Show)

-- when a top-level value is initialised
data ValInit = AtLoad | OnDemand
             deriving (Eq,Ord,Show)

-- Koka's inlining annotation of a definition (as `Common.Syntax.DefInline`)
data DefInline = InlineNever | InlineAlways | InlineAuto
               deriving (Eq,Ord)

instance Show DefInline where
  show di = case di of
              InlineNever  -> "noinline"
              InlineAlways -> "inline"
              InlineAuto   -> "autoinline"

-- The optional passes that run on a function, which a client can turn off for some of its
-- functions (Lean's options `compiler.reuse` and `compiler.extract_closed`, set per declaration):
-- constructor reuse (`Passes.Reuse`), and the extraction of closed values (`Passes.ExtractClosed`).
-- `Passes.LambdaLift` gives the functions it lifts those of their parent.
data DefPasses = DefPasses{ passReuse :: Bool, passExtract :: Bool }
               deriving (Eq,Ord,Show)

allPasses :: DefPasses
allPasses = DefPasses True True

-- the optional passes that run on a definition: all of them on a value
passesOf :: Def -> DefPasses
passesOf def = case def of
                 DefFun{ defPasses = pa } -> pa
                 DefVal{} -> allPasses

-- Koka's `fip` annotation of a function (as `Common.Syntax.Fip`), which `Passes.CheckFip` checks
data Fip = Fip   { fipAlloc_ :: !FipAlloc }
         | Fbip  { fipAlloc_ :: !FipAlloc, fipTail :: !Bool }
         | NoFip { fipTail :: !Bool }
         deriving (Eq,Ord)

-- how much a `fip` function may allocate
data FipAlloc = AllocAtMost !Int | AllocFinitely | AllocUnlimited
              deriving (Eq,Show)

instance Ord FipAlloc where
  compare a1 a2
    = case (a1, a2) of
        (AllocAtMost n, AllocAtMost m)   -> compare n m
        (_, AllocAtMost _)               -> GT
        (AllocAtMost _, AllocFinitely)   -> LT
        (AllocFinitely, AllocFinitely)   -> EQ
        (AllocUnlimited, AllocFinitely)  -> GT
        (AllocUnlimited, AllocUnlimited) -> EQ
        (_, AllocUnlimited)              -> LT

instance Semigroup FipAlloc where
  AllocAtMost n <> AllocAtMost m = AllocAtMost (n + m)
  _ <> _ = AllocFinitely

instance Monoid FipAlloc where
  mempty = AllocAtMost 0

instance Show Fip where
  show fip = case fip of
               Fip n    -> "fip" ++ showN n
               Fbip n t -> unwords' [showTail t, "fbip" ++ showN n]
               NoFip t  -> showTail t
    where
      showN (AllocAtMost 0) = ""
      showN (AllocAtMost n) = "(" ++ show n ++ ")"
      showN AllocFinitely   = "(n)"
      showN AllocUnlimited  = "(inf)"   -- which Koka never gives
      showTail t = if t then "tail" else ""
      unwords' = intercalate " " . filter (not . null)

fipAlloc :: Fip -> FipAlloc
fipAlloc fip
  = case fip of
      Fip n    -> n
      Fbip n _ -> n
      NoFip _  -> AllocUnlimited

-- no annotation
isFipTop :: Fip -> Bool
isFipTop (NoFip False) = True
isFipTop _             = False

-- `fipSubsumes f1 f2`: a function annotated with f2 may stand for one annotated with f1
-- (as `Common.Syntax.fipSubsumes`)
fipSubsumes :: Fip -> Fip -> Bool
fipSubsumes f1 f2
  = case (f1,f2) of
      (NoFip _, Fip _)         -> True
      (NoFip t1, _)            -> not t1 || fipTail f2
      (Fbip a1 t1, Fbip a2 t2) -> a1 >= a2 && (not t1 || t2)
      (Fbip a1 _, Fip a2)      -> a1 >= a2
      (Fip a1, Fip a2)         -> a1 >= a2
      _                        -> False

-- signatures Σ
data Sig = SigFun [TVar] [(Mode,VType)] Mode VType Fip  -- f : ∀ā. (q̄ V̄) -> q W, with its annotation
         | SigVal [TVar] VType                          -- x : ∀ā. V
         | SigCon [TVar] [VType] Name                   -- C : ∀ā. V̄ -> T⟨ā⟩, a constructor of an open type T
         deriving (Eq,Ord,Show)

-- the annotation of the global `f` (none if it is no function)
fipOf :: Sigs -> Name -> Fip
fipOf sigs f
  = case M.lookup f sigs of
      Just (SigFun _ _ _ _ fip) -> fip
      _ -> NoFip False

type Sigs = M.Map Name Sig

-- An external function or value, called through its C format. Its typed signature is in
-- `progSigs`; this is metadata for C generation, as the bodies of `TypeDef`s: Koka's C types of
-- its parameters (with their names, which a format may use) and of its result.
data Extern = Extern{ extFormat :: String, extParams :: [(Name,KType)], extResult :: KType }
            deriving (Eq,Ord,Show)

-- Koka's C type of an external's parameter or result
data KType = KCon Name   -- the datatype or primitive type of that name
           | KBox        -- a type variable: boxed
           | KFun        -- a function
           deriving (Eq,Ord,Show)

type Externs = M.Map Name Extern

-- The C code of a module's `extern include` and `extern import` declarations: before and at the
-- end of its header, and before its source.
data Foreign = Foreign{ forHeader :: [String], forHeaderEnd :: [String], forSource :: [String] }
             deriving (Eq,Ord,Show)

data Program = Program{ progName :: Name, progTypes :: TypeDefs, progSigs :: Sigs, progExterns :: Externs
                      , progForeign :: Foreign, progDefs :: [Def] }
              deriving (Eq,Ord,Show)
