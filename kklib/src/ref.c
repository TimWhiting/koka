/*---------------------------------------------------------------------------
  Copyright 2020-2021, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/
#include "kklib.h"


// Atomic path for mutable references
kk_decl_export kk_box_t kk_ref_get_thread_shared(struct kk_ref_s* r, kk_context_t* ctx) {
  // careful: we cannot first read and then dup the read value as it may be 
  // overwritten and _dropped_ by another thread in between. To avoid this
  // situation we first atomically swap in `KK_REF_LOCKED`, then dup, and 
  // write back the old value again.
again: ;
  kk_box_t b; 
  b.box = kk_atomic_load_relaxed(&r->value);
  do {
    if (kk_box_is_value(b)) return b;  // optimize: if it is a raw value (that is not heap allocated), we can immediately return
    if (b.box == KK_REF_LOCKED) { b.box = KK_REF_LOCKED + 1; }  // expect any value but the guard
  } while (!kk_atomic_cas_weak_relaxed(&r->value, &b.box, KK_REF_LOCKED));
  // we got it, and hold the "locked" reference (`r->value == KK_REF_LOCKED`)
  kk_box_dup(b,ctx);
  // and release our lock by writing back `b`    
  kk_intb_t guard = KK_REF_LOCKED;
  while (!kk_atomic_cas_strong_relaxed(&r->value, &guard, b.box)) {
    assert(false); 
    // should never happen! as a last resort, restart the operation
    kk_box_drop(b,ctx);
    goto again;
  }
  kk_block_drop(&r->_block, ctx);
  return b;
}

kk_decl_export kk_box_t kk_ref_take_thread_shared(struct kk_ref_s* r, kk_context_t* ctx) {
  kk_unused(ctx);
  // swap in the guard, waiting while another thread holds it
  kk_box_t b;
  b.box = kk_atomic_load_relaxed(&r->value);
  do {
    if (b.box == KK_REF_LOCKED) { b.box = KK_REF_LOCKED + 1; }  // expect any value but the guard
  } while (!kk_atomic_cas_weak_acq_rel(&r->value, &b.box, KK_REF_LOCKED));
  return b;
}

kk_decl_export void kk_ref_put_thread_shared(struct kk_ref_s* r, kk_box_t value, kk_context_t* ctx) {
  // as in a swap, `value` is marked thread-shared before it is published
  kk_box_mark_shared(value, ctx);
  kk_assert_internal(kk_atomic_load_relaxed(&r->value) == KK_REF_LOCKED);
  kk_atomic_store_release(&r->value, value.box);
}

kk_decl_export kk_box_t kk_ref_swap_thread_shared_borrow(struct kk_ref_s* r, kk_box_t value, kk_context_t* ctx) {
  // once stored, `value` is reachable from other threads, so it must be marked
  // thread-shared before the swap publishes it: a reader can dup it right after
  kk_box_mark_shared(value, ctx);
  // atomically swap, but not while the guard is in place (to not interfere with a `ref_get`)
  kk_box_t b; 
  b.box = kk_atomic_load_relaxed(&r->value);
  //uintptr_t exp = kk_atomic_load_relaxed(&r->value);
  do {
    if (b.box == KK_REF_LOCKED) { b.box = KK_REF_LOCKED + 1; }  // any value but the guard
  } while (!kk_atomic_cas_weak_relaxed(&r->value, &b.box, value.box));
  return b;
}


