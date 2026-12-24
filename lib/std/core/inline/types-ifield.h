/*---------------------------------------------------------------------------
  Copyright 2026, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Inline array fields: a constructor field `g : t[n]` is stored as `n+1` consecutive scan fields of the constructor's block,
// its length (a small `int`) at scan index `base`, followed by `n` slots.
// Slots at or past the length hold `kk_box_null()`, which the generic drop, free and copy of a block skip.
// Only the view of an inline array calls these, and the compiler builds a view only from a constructor that has the array,
// so `base` and `cap` are always valid for the block.
// The owner `t` is a boxed pointer to the constructor's block; the updates take it owned and update it in place when it is unique.

static inline kk_box_t* kk_ifield_fields(kk_box_t t, kk_context_t* ctx) {
  return kk_block_field_address(kk_ptr_unbox(t, ctx), 0);
}

static inline kk_ssize_t kk_ifield_base(kk_integer_t base) {
  return (kk_ssize_t)kk_smallint_from_integer(base);
}

static inline kk_ssize_t kk_ifield_count(kk_box_t* f, kk_ssize_t base) {
  kk_integer_t n;
  n.ibox = f[base].box;
  return (kk_ssize_t)kk_smallint_from_integer(n);
}

static inline void kk_ifield_set_count(kk_box_t* f, kk_ssize_t base, kk_ssize_t n) {
  f[base].box = kk_integer_from_small((kk_intf_t)n).ibox;
}

// An index `i` with `0 <= i < bound`; anything else is a fatal error, as an index past the length would read a null slot.
// One unsigned comparison checks both ends: a negative `i` converts to an unsigned value above every bound.
static inline kk_ssize_t kk_ifield_index(int32_t i, kk_ssize_t bound) {
  if kk_likely((size_t)(kk_ssize_t)i < (size_t)bound) return (kk_ssize_t)i;
  kk_fatal_error(ERANGE, "inline array index out of range");
  return 0;
}

// The block itself when unique, else a copy that holds its own reference to every field; either way the result is unique.
static inline kk_box_t kk_ifield_own(kk_box_t t, kk_context_t* ctx) {
  kk_block_t* b = kk_ptr_unbox(t, ctx);
  if kk_likely(kk_block_is_unique(b)) return t;
  kk_block_t* c = kk_block_alloc_copy(b, ctx);
  kk_block_drop(b, ctx);
  return kk_ptr_box(c, ctx);
}

static inline int32_t kk_ifield_len(kk_box_t t, kk_integer_t base, kk_context_t* ctx) {
  return (int32_t)kk_ifield_count(kk_ifield_fields(t, ctx), kk_ifield_base(base));
}

static inline bool kk_ifield_valid(kk_box_t t, kk_integer_t base, int32_t i, kk_context_t* ctx) {
  return ((size_t)(kk_ssize_t)i < (size_t)kk_ifield_count(kk_ifield_fields(t, ctx), kk_ifield_base(base)));
}

static inline kk_box_t kk_ifield_set(kk_box_t t, kk_integer_t base, int32_t i, kk_box_t x, kk_context_t* ctx) {
  t = kk_ifield_own(t, ctx);
  kk_box_t* f = kk_ifield_fields(t, ctx);
  kk_ssize_t b = kk_ifield_base(base);
  kk_ssize_t j = kk_ifield_index(i, kk_ifield_count(f, b));
  kk_box_drop(f[b + 1 + j], ctx);
  f[b + 1 + j] = x;
  return t;
}

// Inserts `x` at index `i` (`0 <= i <= len`), moving the slots after it up by one; the length must stay within `cap`.
static inline kk_box_t kk_ifield_insert(kk_box_t t, kk_integer_t base, kk_integer_t cap, int32_t i, kk_box_t x, kk_context_t* ctx) {
  t = kk_ifield_own(t, ctx);
  kk_box_t* f = kk_ifield_fields(t, ctx);
  kk_ssize_t b = kk_ifield_base(base);
  kk_ssize_t n = kk_ifield_count(f, b);
  if kk_unlikely(n >= kk_ifield_base(cap)) kk_fatal_error(ERANGE, "inline array is full");
  kk_ssize_t j = kk_ifield_index(i, n + 1);
  kk_box_t* s = &f[b + 1];
  // A push (`j == n`) skips the `memmove`, which clang emits as a library call for a variable count (union of two 100000-key int sets, typed backend: 1.41 ms with the call, 1.06 ms without).
  if (j < n) memmove(&s[j + 1], &s[j], (size_t)(n - j) * sizeof(kk_box_t));
  s[j] = x;
  kk_ifield_set_count(f, b, n + 1);
  return t;
}

// Removes the slot at index `i`, moving the slots after it down by one.
static inline kk_box_t kk_ifield_remove(kk_box_t t, kk_integer_t base, int32_t i, kk_context_t* ctx) {
  t = kk_ifield_own(t, ctx);
  kk_box_t* f = kk_ifield_fields(t, ctx);
  kk_ssize_t b = kk_ifield_base(base);
  kk_ssize_t n = kk_ifield_count(f, b);
  kk_ssize_t j = kk_ifield_index(i, kk_ifield_count(f, b));
  kk_box_t* s = &f[b + 1];
  kk_box_drop(s[j], ctx);
  if (j < n - 1) memmove(&s[j], &s[j + 1], (size_t)(n - j - 1) * sizeof(kk_box_t));
  s[n - 1] = kk_box_null();
  kk_ifield_set_count(f, b, n - 1);
  return t;
}

// Keeps the slots `lo` to `hi - 1` (`0 <= lo <= hi <= len`), moved to the front.
static inline kk_box_t kk_ifield_slice(kk_box_t t, kk_integer_t base, int32_t lo, int32_t hi, kk_context_t* ctx) {
  t = kk_ifield_own(t, ctx);
  kk_box_t* f = kk_ifield_fields(t, ctx);
  kk_ssize_t b = kk_ifield_base(base);
  kk_ssize_t n = kk_ifield_count(f, b);
  kk_ssize_t h = kk_ifield_index(hi, n + 1);
  kk_ssize_t l = kk_ifield_index(lo, h + 1);
  kk_box_t* s = &f[b + 1];
  for (kk_ssize_t j = 0; j < l; j++) { kk_box_drop(s[j], ctx); }
  for (kk_ssize_t j = h; j < n; j++) { kk_box_drop(s[j], ctx); }
  if (l > 0) memmove(&s[0], &s[l], (size_t)(h - l) * sizeof(kk_box_t));
  for (kk_ssize_t j = h - l; j < n; j++) { s[j] = kk_box_null(); }
  kk_ifield_set_count(f, b, h - l);
  return t;
}

// Drops slot `i` of a unique block and leaves it null, so that a value read from it before can be unique; the slot must be set before it is read again.
// A shared block is returned unchanged.
static inline kk_box_t kk_ifield_clear(kk_box_t t, kk_integer_t base, int32_t i, kk_context_t* ctx) {
  if kk_likely(kk_block_is_unique(kk_ptr_unbox(t, ctx))) {
    kk_box_t* f = kk_ifield_fields(t, ctx);
    kk_ssize_t b = kk_ifield_base(base);
    kk_ssize_t j = kk_ifield_index(i, kk_ifield_count(f, b));
    kk_box_drop(f[b + 1 + j], ctx);
    f[b + 1 + j] = kk_box_null();
  }
  return t;
}
