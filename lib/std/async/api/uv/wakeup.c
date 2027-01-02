/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/


// The one-shot cross-thread wakeup that `std/async` builds its channels, variables and semaphores on.

#include <uv.h>

// -------------------------------------------------------------------------
// wakeup: a one-shot wake of a strand waiting on its own loop, that any thread may fire.
//
// The waiting loop creates it, holding the loop's waker so the loop stays alive while it waits.
// It is consumed exactly once: `post` (any thread) delivers a value, or `drop` (the loop's thread) withdraws it unused.
// Whoever removes it from the structure it waits in consumes it, so it is never consumed twice.
// `cancel` (the loop's thread) marks a wakeup that another thread has removed but not yet delivered:
// the delivery then goes to `lost` instead of `resume`, so a value handed to a cancelled waiter can be passed on.
// `resume` and `lost` are called and dropped only on the loop's thread, so they are never marked thread-shared.
// The boxed handle does not own the wakeup, so copies of it may outlive it but are never used after it is consumed.
// -------------------------------------------------------------------------

typedef struct kk_wakeup_s {
  kk_uv_wake_t   wake;       // MUST be first: posted to the loop's waker
  kk_uv_waker_t* waker;
  size_t         home;       // the loop's thread
  kk_function_t  resume;
  kk_function_t  lost;
  kk_box_t       value;      // set by `post`
  bool           cancelled;  // loop thread only
} kk_wakeup_t;

static void kk_wakeup_free(kk_wakeup_t* w, kk_context_t* ctx) {
  kk_uv_waker_release(w->waker);
  kk_function_drop(w->resume, ctx);
  kk_function_drop(w->lost, ctx);
  kk_free(w, ctx);
}

// Loop thread: deliver the posted value.
static void kk_wakeup_fire(kk_uv_wake_t* item, kk_context_t* ctx) {
  kk_wakeup_t* w = (kk_wakeup_t*)item;
  kk_function_t f = kk_function_dup(w->cancelled ? w->lost : w->resume, ctx);
  kk_box_t value = w->value;
  kk_wakeup_free(w, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), f, (f, value, ctx), ctx);
}

static kk_wakeup_t* kk_wakeup_unbox(kk_box_t wbox, kk_context_t* ctx) {
  kk_wakeup_t* w = (kk_wakeup_t*)kk_cptr_unbox_borrowed(wbox, ctx);
  kk_box_drop(wbox, ctx);
  return w;
}

kk_box_t kk_wakeup_new(kk_uv_loop_t loop, kk_function_t resume, kk_function_t lost, kk_context_t* ctx) {
  kk_uv_waker_t* waker = kk_uv_waker_hold(kk_uv_loop(loop, ctx), ctx);
  kk_box_drop(loop, ctx);
  kk_wakeup_t* w = (waker == NULL ? NULL : (kk_wakeup_t*)kk_zalloc(sizeof(kk_wakeup_t), ctx));
  if (w == NULL) kk_fatal_error(ENOMEM, "async: cannot create a wakeup on this loop");
  w->wake.fire = &kk_wakeup_fire;
  w->waker = waker;
  w->home = ctx->thread_id;
  w->resume = resume;
  w->lost = lost;
  w->value = kk_box_null();
  w->cancelled = false;
  return kk_cptr_box(w, ctx);
}

// Any thread. On the loop's own thread the value is delivered at once.
kk_unit_t kk_wakeup_post(kk_box_t wbox, kk_box_t value, kk_context_t* ctx) {
  kk_wakeup_t* w = kk_wakeup_unbox(wbox, ctx);
  w->value = value;
  if (w->home == ctx->thread_id) {
    kk_wakeup_fire(&w->wake, ctx);
  }
  else {
    kk_box_mark_shared(value, ctx);
    kk_uv_waker_post(w->waker, &w->wake);
  }
  return kk_Unit;
}

// Loop thread: withdraw a wakeup that was never posted.
kk_unit_t kk_wakeup_drop(kk_box_t wbox, kk_context_t* ctx) {
  kk_wakeup_free(kk_wakeup_unbox(wbox, ctx), ctx);
  return kk_Unit;
}

// Loop thread: the waiter was cancelled after another thread removed its wakeup, so its delivery goes to `lost`.
kk_unit_t kk_wakeup_cancel(kk_box_t wbox, kk_context_t* ctx) {
  kk_wakeup_unbox(wbox, ctx)->cancelled = true;
  return kk_Unit;
}
