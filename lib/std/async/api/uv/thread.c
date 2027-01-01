/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Threading primitives for `std/async`, built on libuv.
//
// - `kk_uv_queue_work` : run a pure computation on a libuv threadpool worker
//   thread and deliver the (thread-shared) result back on the owning loop.
//
// The heap is thread-local and Perceus refcounts are non-atomic, so anything
// that crosses a thread boundary is marked thread-shared first (atomic
// refcounts) exactly as `kk_task_schedule`/`kk_promise_set` do in
// `kklib/src/thread.c`. The `work` closure crosses to the worker (marked on
// the loop thread before queueing); the `result` crosses back (marked on the
// worker thread before the loop consumes it).

// for IDE
// #include <kklib.h>
// #include "std_async_api_uv_evloop.h"

#include <uv.h>

#if defined(__APPLE__)
#include <pthread/qos.h>
#elif defined(__linux__)
#include <sys/prctl.h>
#endif

// -------------------------------------------------------------------------
// compute: offload a pure `work` computation to a libuv threadpool thread
// -------------------------------------------------------------------------

// `kk_function_t` is a (boxed) datatype value, not a pointer, so — like the uv
// `handle->data` idiom in evloop.c — we store the underlying block pointer as a
// `void*` (NULL when consumed) and rebuild the function on use.
typedef struct kk_uv_compute_s {
  uv_work_t     req;       // must be first: we alias `kk_uv_compute_t*` <-> `uv_work_t*`
  void*         work;      // () -> box  block ptr ; marked thread-shared before queueing; NULL once consumed
  kk_box_t      result;    // filled by the worker (marked thread-shared there)
  void*         resume;    // (box) -> ioc () block ptr ; loop-thread callback; NULL once consumed/disposed
  bool          ran;       // whether `work` actually executed (vs. canceled before it started)
} kk_uv_compute_t;

// Runs on a libuv threadpool (worker) thread.
static void kk_uv_compute_work_cb(uv_work_t* req) {
  kk_uv_compute_t* w = (kk_uv_compute_t*)req;
  // libuv reuses a small fixed pool of worker threads; `kk_get_context` lazily
  // creates (and caches) a Koka context per OS thread.
  kk_context_t* ctx = kk_get_context();
  kk_function_t work = kk_datatype_from_ptr((kk_ptr_t)w->work, ctx);
  w->work = NULL;
  // call consumes (drops) the `work` reference; the reachable graph is already thread-shared
  kk_box_t res = kk_function_call(kk_box_t, (kk_function_t, kk_context_t*), work, (work, ctx), ctx);
  // the result was allocated on this worker heap and is about to cross back to
  // the loop thread: mark it thread-shared so refcounting stays atomic
  kk_box_mark_shared(res, ctx);
  w->result = res;
  w->ran = true;
}

// Runs on the owning (loop) thread after the worker completes or the request is canceled.
static void kk_uv_compute_after_cb(uv_work_t* req, int status) {
  kk_unused(status);
  kk_context_t* ctx = kk_get_context();
  kk_uv_compute_t* w = (kk_uv_compute_t*)req;
  void* resume_ptr = w->resume;
  w->resume = NULL;
  if (resume_ptr != NULL && w->ran) {
    // normal delivery on the loop thread; `resume` consumes both itself and the boxed result
    kk_function_t resume = kk_datatype_from_ptr((kk_ptr_t)resume_ptr, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, w->result, ctx), ctx);
  }
  else {
    // disposed/canceled before delivery: release anything still held
    if (w->ran) { kk_box_drop(w->result, ctx); }
    if (w->work != NULL) { kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)w->work, ctx), ctx); }
  }
  kk_free(w, ctx);
}

// Dispose (on cancelation). Runs on the loop thread (same thread as `after_cb`),
// so there is no race on `w->resume`. Prevents delivery and best-effort cancels
// the queued work; `after_cb` still runs exactly once and frees `w`.
static void kk_uv_compute_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  kk_uv_compute_t* w = (kk_uv_compute_t*)h;
  if (w->resume != NULL) {
    kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)w->resume, ctx), ctx);
    w->resume = NULL;
  }
  uv_cancel((uv_req_t*)&w->req);  // if it already started/finished, after_cb still frees w
}

// Setup: queue `work` on the loop's threadpool, delivering the result via `resume`.
// `work` : () -> box , `resume` : (box) -> ioc () . Returns a dispose function.
kk_std_core_exn__error kk_uv_queue_work(kk_uv_loop_t loop, kk_function_t work, kk_function_t resume, kk_context_t* ctx) {
  kk_uv_compute_t* w = (kk_uv_compute_t*)kk_zalloc(sizeof(kk_uv_compute_t), ctx);
  if (w == NULL) {
    kk_function_drop(work, ctx);
    kk_function_drop(resume, ctx);
    return kk_error_from_uv_errno(UV_ENOMEM, ctx);
  }
  // `work` crosses to a worker thread -> mark its reachable graph thread-shared (atomic refcounts)
  kk_block_mark_shared(kk_datatype_as_ptr(work, ctx), ctx);
  w->work = (void*)kk_datatype_as_ptr(work, ctx);
  w->resume = (void*)kk_datatype_as_ptr(resume, ctx);   // stays on the loop thread; not marked
  w->ran = false;
  int err = uv_queue_work(kk_uv_loop(loop, ctx), &w->req, &kk_uv_compute_work_cb, &kk_uv_compute_after_cb);
  if (err != 0) {
    kk_function_drop(work, ctx);
    kk_function_drop(resume, ctx);
    kk_free(w, ctx);
    return kk_error_from_uv_errno(err, ctx);
  }
  return kk_result_uv_handle_dispose((uv_handle_t*)w, NULL, &kk_uv_compute_dispose, ctx);
}

// -------------------------------------------------------------------------
// xchannel: a THREAD-SAFE channel. Any thread may `xemit`; each value is marked
// thread-shared, pushed onto a mutex-protected FIFO queue, and the OWNER loop is
// woken via `uv_async_send`. The async callback (which runs on the owner loop
// thread) drains the whole queue and hands each value to `deliver` -- an
// owner-thread callback that emits into a normal loop-local Koka channel that
// receivers await.
//
// The channel is a refcounted, thread-shared box, so it is freed by whichever
// thread drops the last reference. The open uv handle holds one reference of its
// own, so the channel outlives the handle; the handle (owner-loop memory) is freed
// by its close callback on the owner thread. Only malloc'd memory and thread-shared
// values are released from other threads.
// -------------------------------------------------------------------------

typedef struct kk_xnode_s { struct kk_xnode_s* next; kk_box_t value; } kk_xnode_t;

typedef struct kk_xchan_s {
  uv_mutex_t   mutex;
  kk_xnode_t*  head;     // FIFO queue head/tail, guarded by `mutex`
  kk_xnode_t*  tail;
  bool         closed;   // guarded by `mutex`; set by `kk_xchan_close` BEFORE uv_close
  uv_async_t*  async;    // owner-loop handle; valid while not `closed`; `async->data` is this channel
  kk_box_t     handle_ref; // the reference held by the open handle, dropped by its close callback
  void*        deliver;  // (box) -> ioc () block ptr; OWNER-thread ref (delivers into the Koka channel)
} kk_xchan_t;

static void kk_xchan_drop_queue(kk_xchan_t* c, kk_context_t* ctx) {
  uv_mutex_lock(&c->mutex);
  kk_xnode_t* n = c->head; c->head = NULL; c->tail = NULL;
  uv_mutex_unlock(&c->mutex);
  while (n != NULL) { kk_xnode_t* next = n->next; kk_box_drop(n->value, ctx); kk_free(n, ctx); n = next; }
}

// OWNER loop thread: drain the queue and deliver each value in FIFO order. libuv
// coalesces `uv_async_send`s, so we must drain ALL queued values per wake.
static void kk_xchan_async_cb(uv_async_t* async) {
  kk_xchan_t* c = (kk_xchan_t*)async->data;
  kk_context_t* ctx = kk_get_context();
  uv_mutex_lock(&c->mutex);
  kk_xnode_t* n = c->head; c->head = NULL; c->tail = NULL;
  uv_mutex_unlock(&c->mutex);
  while (n != NULL) {
    kk_xnode_t* next = n->next;
    // keep our stored `deliver` ref alive across the (consuming) call
    kk_function_t deliver = kk_datatype_from_ptr((kk_ptr_t)c->deliver, ctx);
    kk_function_dup(deliver, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), deliver, (deliver, n->value, ctx), ctx);
    kk_free(n, ctx);
    n = next;
  }
}

// after uv_close completes (owner thread): free the handle, drop any undelivered
// values and the deliver ref, and give up the handle's reference.
static void kk_xchan_close_cb(uv_handle_t* h) {
  kk_xchan_t* c = (kk_xchan_t*)h->data;
  kk_context_t* ctx = kk_get_context();
  kk_free(h, ctx);
  kk_xchan_drop_queue(c, ctx);
  if (c->deliver != NULL) kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)c->deliver, ctx), ctx);
  c->deliver = NULL;
  kk_box_drop(c->handle_ref, ctx);
}

// Any thread, once the last reference is gone; the handle has closed by then.
static void kk_xchan_free(void* p, kk_block_t* b, kk_context_t* ctx) {
  kk_unused(b);
  kk_xchan_t* c = (kk_xchan_t*)p;
  kk_xchan_drop_queue(c, ctx);
  uv_mutex_destroy(&c->mutex);
  kk_free(c, ctx);
}

// noop dispose for the creation await (the channel outlives the await; it is
// closed explicitly via `xchannel/close`)
static void kk_xchan_noop_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(h); kk_unused(arg); kk_unused(ctx);
}

// Setup (owner loop thread): create the channel on `loop`, deliver its values via
// `deliver`, and hand the boxed channel back through `resume`.
kk_std_core_exn__error kk_xchan_create(kk_uv_loop_t loop, kk_function_t deliver, kk_function_t resume, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_zalloc(sizeof(kk_xchan_t), ctx);
  uv_async_t* async = (uv_async_t*)kk_zalloc(sizeof(uv_async_t), ctx);
  if (c == NULL || async == NULL) { kk_free(c, ctx); kk_free(async, ctx); kk_function_drop(deliver, ctx); kk_function_drop(resume, ctx); return kk_error_from_uv_errno(UV_ENOMEM, ctx); }
  int err = uv_async_init(kk_uv_loop(loop, ctx), async, kk_xchan_async_cb);
  if (err != 0) { kk_free(c, ctx); kk_free(async, ctx); kk_function_drop(deliver, ctx); kk_function_drop(resume, ctx); return kk_error_from_uv_errno(err, ctx); }
  uv_mutex_init(&c->mutex);
  c->head = c->tail = NULL;
  c->async = async;
  async->data = c;
  c->deliver = (void*)kk_datatype_as_ptr(deliver, ctx);   // owner-thread ref
  kk_box_t boxed = kk_cptr_raw_box(&kk_xchan_free, c, ctx);
  kk_box_mark_shared(boxed, ctx);
  c->handle_ref = kk_box_dup(boxed, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, boxed, ctx), ctx);
  return kk_result_uv_handle_dispose(NULL, NULL, &kk_xchan_noop_dispose, ctx);
}

// Close the channel from the OWNER thread (the loop that created it): set the
// `closed` flag under the mutex (so any concurrent `xemit` either got its wake in
// before us, or sees the flag and no-ops), then uv_close the async handle.
// Emits that arrive after close are safe no-ops that drop the value (see
// `kk_xchan_emit`); closing twice is likewise a no-op.
kk_unit_t kk_xchan_close(kk_box_t xcbox, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_cptr_raw_unbox_borrowed(xcbox, ctx);
  uv_mutex_lock(&c->mutex);
  bool was_closed = c->closed;
  c->closed = true;
  uv_mutex_unlock(&c->mutex);
  if (!was_closed) {
    uv_close((uv_handle_t*)c->async, kk_xchan_close_cb);
  }
  kk_box_drop(xcbox, ctx);
  return kk_Unit;
}

// Emit `value` into the channel from ANY thread: mark it thread-shared, enqueue
// under the mutex, and wake the owner loop. The `closed` check and the
// `uv_async_send` both happen INSIDE the critical section: `kk_xchan_close` sets
// `closed` under the same mutex before it calls uv_close, so we can never call
// uv_async_send on a closed (or closing) handle -- either our send completes
// before close takes the lock, or we see `closed` and safely drop the value.
kk_unit_t kk_xchan_emit(kk_box_t xcbox, kk_box_t value, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_cptr_raw_unbox_borrowed(xcbox, ctx);
  kk_box_mark_shared(value, ctx);
  uv_mutex_lock(&c->mutex);
  if (c->closed) {
    uv_mutex_unlock(&c->mutex);
    kk_box_drop(value, ctx);          // emit-after-close: drop the value, no wake
  }
  else {
    kk_xnode_t* n = (kk_xnode_t*)kk_malloc(sizeof(kk_xnode_t), ctx);
    n->next = NULL; n->value = value; // ownership of `value` transferred to the node
    if (c->tail != NULL) c->tail->next = n; else c->head = n;
    c->tail = n;
    uv_async_send(c->async);
    uv_mutex_unlock(&c->mutex);
  }
  kk_box_drop(xcbox, ctx);
  return kk_Unit;
}

// -------------------------------------------------------------------------
// spawn-thread: a PERSISTENT worker thread running its OWN Koka async loop.
// The thread gets a fresh per-thread Koka context and calls `body`, which is a
// Koka wrapper that runs `async(...)` -- i.e. it inits its own uv_loop, installs
// the async/exn handlers, runs the user body, and `uv_run(UV_RUN_DEFAULT)`s until
// its work drains. So the worker is "just another async main" on its own thread,
// able to host the delivery callbacks of thread-safe channels correctly.
// -------------------------------------------------------------------------

// `thread-priority` in thread.kk
#define KK_THREAD_BACKGROUND   0
#define KK_THREAD_NORMAL       1
#define KK_THREAD_INTERACTIVE  2

// Apply `priority` to the calling thread. A hint: a level the platform refuses
// (raising a Linux thread's priority needs privilege) leaves the default.
static void kk_thread_set_priority(int32_t priority) {
  if (priority == KK_THREAD_NORMAL) return;
#if defined(__APPLE__)
  // QoS, not scheduling priority, is what macOS acts on -- including timer
  // coalescing, which batches a default-QoS thread's timers once the process
  // is a GUI app
  pthread_set_qos_class_self_np(priority == KK_THREAD_INTERACTIVE ? QOS_CLASS_USER_INTERACTIVE : QOS_CLASS_UTILITY, 0);
#else
#if defined(__linux__)
  // the unprivileged counterpart of coalescing: how late a timer may fire (default 50us)
  if (priority == KK_THREAD_INTERACTIVE) prctl(PR_SET_TIMERSLACK, 1UL, 0UL, 0UL, 0UL);
#endif
#if (UV_VERSION_HEX >= 0x013000)  // uv_thread_setpriority: libuv 1.48
  uv_thread_setpriority(uv_thread_self(), priority == KK_THREAD_INTERACTIVE ? UV_THREAD_PRIORITY_ABOVE_NORMAL : UV_THREAD_PRIORITY_BELOW_NORMAL);
#endif
#endif
}

typedef struct kk_thread_start_s {
  void*   body;      // the `() -> ioc ()` body block (marked thread-shared before spawn)
  int32_t priority;
} kk_thread_start_t;

static void kk_thread_entry(void* arg) {
  kk_thread_start_t start = *(kk_thread_start_t*)arg;
  free(arg);
  kk_thread_set_priority(start.priority);
  kk_context_t* ctx = kk_get_context();   // fresh, lazily-created per-thread context
  kk_function_t body = kk_datatype_from_ptr((kk_ptr_t)start.body, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_context_t*), body, (body, ctx), ctx);
}

// Spawn an OS thread that runs `body` (a `() -> ioc ()` that wraps `async(...)`).
// The `uv_thread_t` is deliberately discarded: workers are DETACHED (never
// joined), and process exit does not wait for them -- see the doc comment on
// `spawn-thread` in thread.kk. Completion must be signaled through a channel.
kk_unit_t kk_spawn_thread(kk_function_t body, int32_t priority, kk_context_t* ctx) {
  // `body` crosses to the new thread -> mark its reachable graph thread-shared
  kk_block_mark_shared(kk_datatype_as_ptr(body, ctx), ctx);
  kk_thread_start_t* start = (kk_thread_start_t*)malloc(sizeof(kk_thread_start_t));
  if (start == NULL) {
    kk_function_drop(body, ctx);
    kk_warning_message("spawn-thread: out of memory\n");
    return kk_Unit;
  }
  start->body = (void*)kk_datatype_as_ptr(body, ctx);
  start->priority = priority;
  uv_thread_t tid;
  int err = uv_thread_create(&tid, kk_thread_entry, start);
  if (err != 0) {
    // reclaim the body ref on failure
    kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)start->body, ctx), ctx);
    free(start);
    kk_warning_message("spawn-thread: uv_thread_create failed: %s\n", uv_strerror(err));
  }
  return kk_Unit;
}

// -------------------------------------------------------------------------
// xlvar: a THREAD-SAFE monotonic variable whose readers suspend instead of
// blocking. The value only grows (`put` merges with a combine function), and a
// reader waits for the value to satisfy its own `ready` predicate.
//
// A waiting reader is an await on its own loop: it holds that loop's waker (see
// evloop.c) and registers a waiter here. A `put` that makes the value ready for it
// unlinks it and posts it to its loop, whose thread then resumes the reader. No OS
// thread ever blocks, and no handle is created per wait.
//
// `combine` and `ready` run under the mutex, on whichever thread does the `put` or
// the registration. They must therefore be total, short, and must not touch this
// variable themselves.
// -------------------------------------------------------------------------

// A waiter belongs to its loop's thread: only that thread creates it, resumes it,
// cancels it and frees it. Other threads only move it from a variable's list to the
// loop's wake queue, setting `value` on the way.
typedef struct kk_xwaiter_s {
  kk_uv_wake_t   wake;       // MUST be first: posted to the loop's waker
  struct kk_xwaiter_s* next; // in the variable's or semaphore's list, under its mutex
  kk_uv_waker_t* waker;
  kk_function_t  resume;     // the await's resume; loop-thread only, never shared
  kk_function_t  ready;      // thread-shared; set only when `has_ready`
  bool           has_resume;
  bool           has_ready;
  kk_box_t       value;      // set when unlinked by a put; unit for a semaphore grant
  kk_box_t       owner;      // the xlvar or xsemaphore, kept alive while waiting
  bool           is_sem;
  bool           cancelled;  // loop-thread only
} kk_xwaiter_t;

typedef struct kk_xlvar_s {
  uv_mutex_t    mutex;
  kk_box_t      value;     // thread-shared, guarded by `mutex`
  kk_xwaiter_t* waiters;   // guarded by `mutex`
} kk_xlvar_t;

typedef struct kk_xsem_s {
  uv_mutex_t    mutex;
  intptr_t      count;     // free slots, guarded by `mutex`
  kk_xwaiter_t* head;      // FIFO of waiters, guarded by `mutex`
  kk_xwaiter_t* tail;
} kk_xsem_t;

kk_unit_t kk_xsem_release(kk_box_t sbox, kk_context_t* ctx);

static kk_xwaiter_t* kk_xwaiter_new(kk_uv_waker_t* waker, kk_function_t resume, kk_box_t owner, bool is_sem, kk_context_t* ctx);
static void kk_xwaiter_free(kk_xwaiter_t* w, kk_context_t* ctx);

// Loop thread: deliver the value, or, for a waiter cancelled after a put or
// release already unlinked it, discard it -- handing a granted slot on.
static void kk_xwaiter_fire(kk_uv_wake_t* item, kk_context_t* ctx) {
  kk_xwaiter_t* w = (kk_xwaiter_t*)item;
  kk_uv_waker_release(w->waker);
  if (w->cancelled) {
    if (w->is_sem) kk_xsem_release(kk_box_dup(w->owner, ctx), ctx);
  }
  else {
    kk_function_t resume = w->resume;
    kk_box_t value = w->value;
    w->has_resume = false;
    w->value = kk_box_null();
    kk_xwaiter_free(w, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, value, ctx), ctx);
    return;
  }
  kk_xwaiter_free(w, ctx);
}

static kk_xwaiter_t* kk_xwaiter_new(kk_uv_waker_t* waker, kk_function_t resume, kk_box_t owner, bool is_sem, kk_context_t* ctx) {
  kk_xwaiter_t* w = (kk_xwaiter_t*)kk_zalloc(sizeof(kk_xwaiter_t), ctx);
  w->wake.fire = &kk_xwaiter_fire;
  w->waker = waker;
  w->resume = resume;
  w->has_resume = true;
  w->has_ready = false;
  w->value = kk_box_null();
  w->owner = owner;
  w->is_sem = is_sem;
  return w;
}

static void kk_xwaiter_free(kk_xwaiter_t* w, kk_context_t* ctx) {
  if (w->has_resume) kk_function_drop(w->resume, ctx);
  if (w->has_ready) kk_function_drop(w->ready, ctx);
  if (!kk_box_is_null(w->value)) kk_box_drop(w->value, ctx);
  kk_box_drop(w->owner, ctx);
  kk_free(w, ctx);
}

// Unlink `w` from a list; false when it is not there (a put or release took it).
static bool kk_xwaiters_unlink(kk_xwaiter_t** link, kk_xwaiter_t* w) {
  while (*link != NULL) {
    if (*link == w) { *link = w->next; return true; }
    link = &(*link)->next;
  }
  return false;
}

static void kk_xwaiter_unused_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(h); kk_unused(arg); kk_unused(ctx);
}

static bool kk_xlvar_is_ready(kk_function_t ready, kk_box_t value, kk_context_t* ctx) {
  kk_function_dup(ready, ctx);
  kk_box_dup(value, ctx);
  return (kk_function_call(int32_t, (kk_function_t, kk_box_t, kk_context_t*), ready, (ready, value, ctx), ctx) != 0);
}

// Runs on whichever thread drops the last reference (the handle is refcounted and
// thread-shared). Every waiter holds a reference, so the list is empty here.
static void kk_xlvar_free(void* p, kk_block_t* b, kk_context_t* ctx) {
  kk_unused(b);
  kk_xlvar_t* lv = (kk_xlvar_t*)p;
  kk_box_drop(lv->value, ctx);
  uv_mutex_destroy(&lv->mutex);
  kk_free(lv, ctx);
}

kk_box_t kk_xlvar_alloc(kk_box_t init, kk_context_t* ctx) {
  kk_xlvar_t* lv = (kk_xlvar_t*)kk_zalloc(sizeof(kk_xlvar_t), ctx);
  uv_mutex_init(&lv->mutex);
  kk_box_mark_shared(init, ctx);
  lv->value = init;
  lv->waiters = NULL;
  kk_box_t b = kk_cptr_raw_box(&kk_xlvar_free, lv, ctx);
  kk_box_mark_shared(b, ctx);
  return b;
}

// The current value (a snapshot; it may grow right after).
kk_box_t kk_xlvar_peek(kk_box_t lvbox, kk_context_t* ctx) {
  kk_xlvar_t* lv = (kk_xlvar_t*)kk_cptr_raw_unbox_borrowed(lvbox, ctx);
  uv_mutex_lock(&lv->mutex);
  kk_box_t v = kk_box_dup(lv->value, ctx);
  uv_mutex_unlock(&lv->mutex);
  kk_box_drop(lvbox, ctx);
  return v;
}

// Merge `x` into the value, then post every waiter the new value is ready for to
// its loop. The posts happen after the mutex is released, so the variable's lock
// is never held while taking a waker's.
kk_unit_t kk_xlvar_put(kk_box_t lvbox, kk_box_t x, kk_function_t combine, kk_context_t* ctx) {
  kk_xlvar_t* lv = (kk_xlvar_t*)kk_cptr_raw_unbox_borrowed(lvbox, ctx);
  kk_xwaiter_t* woken = NULL;
  uv_mutex_lock(&lv->mutex);
  kk_box_t v = kk_function_call(kk_box_t, (kk_function_t, kk_box_t, kk_box_t, kk_context_t*), combine, (combine, x, lv->value, ctx), ctx);
  kk_box_mark_shared(v, ctx);
  lv->value = v;
  kk_xwaiter_t** link = &lv->waiters;
  while (*link != NULL) {
    kk_xwaiter_t* w = *link;
    if (kk_xlvar_is_ready(w->ready, v, ctx)) {
      *link = w->next;
      w->value = kk_box_dup(v, ctx);
      w->next = woken; woken = w;
    }
    else link = &w->next;
  }
  uv_mutex_unlock(&lv->mutex);
  while (woken != NULL) {
    kk_xwaiter_t* next = woken->next;
    kk_uv_waker_post(woken->waker, &woken->wake);
    woken = next;
  }
  kk_box_drop(lvbox, ctx);
  return kk_Unit;
}

// Cancellation (loop thread): withdraw the waiter, or mark it so its pending
// delivery is discarded.
static void kk_xlvar_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  kk_xwaiter_t* w = (kk_xwaiter_t*)h;
  kk_xlvar_t* lv = (kk_xlvar_t*)kk_cptr_raw_unbox_borrowed(w->owner, ctx);
  uv_mutex_lock(&lv->mutex);
  bool unlinked = kk_xwaiters_unlink(&lv->waiters, w);
  uv_mutex_unlock(&lv->mutex);
  if (unlinked) { kk_uv_waker_release(w->waker); kk_xwaiter_free(w, ctx); }
  else w->cancelled = true;
}

// Await setup (loop thread): resume at once if the value is ready, otherwise
// register a waiter. The check and the registration are one critical section, so
// a put cannot slip between them.
kk_std_core_exn__error kk_xlvar_wait(kk_uv_loop_t loop, kk_box_t lvbox, kk_function_t ready, kk_function_t resume, kk_context_t* ctx) {
  kk_xlvar_t* lv = (kk_xlvar_t*)kk_cptr_raw_unbox_borrowed(lvbox, ctx);
  kk_uv_waker_t* waker = kk_uv_waker_hold(kk_uv_loop(loop, ctx), ctx);
  if (waker == NULL) { kk_function_drop(ready, ctx); kk_function_drop(resume, ctx); kk_box_drop(lvbox, ctx); return kk_error_from_uv_errno(UV_ENOMEM, ctx); }
  kk_block_mark_shared(kk_datatype_as_ptr(ready, ctx), ctx);
  kk_xwaiter_t* w = NULL;
  kk_box_t now = kk_box_null();
  uv_mutex_lock(&lv->mutex);
  if (kk_xlvar_is_ready(ready, lv->value, ctx)) now = kk_box_dup(lv->value, ctx);
  else {
    w = kk_xwaiter_new(waker, resume, lvbox, false, ctx);
    w->ready = ready;
    w->has_ready = true;
    w->next = lv->waiters;
    lv->waiters = w;
  }
  uv_mutex_unlock(&lv->mutex);
  if (w != NULL) return kk_result_uv_handle_dispose((uv_handle_t*)w, NULL, &kk_xlvar_dispose, ctx);
  kk_uv_waker_release(waker);
  kk_function_drop(ready, ctx);
  kk_box_drop(lvbox, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, now, ctx), ctx);
  return kk_result_uv_handle_dispose(NULL, NULL, &kk_xwaiter_unused_dispose, ctx);
}

// -------------------------------------------------------------------------
// xsemaphore: a THREAD-SAFE counting semaphore whose `acquire` suspends instead
// of blocking, by the same waiter mechanism as `xlvar`. Waiters are served in FIFO
// order, and `release` hands its slot directly to the oldest waiter, so a slot is
// never both counted and granted.
// -------------------------------------------------------------------------

static void kk_xsem_free(void* p, kk_block_t* b, kk_context_t* ctx) {
  kk_unused(b);
  kk_xsem_t* s = (kk_xsem_t*)p;
  uv_mutex_destroy(&s->mutex);
  kk_free(s, ctx);
}

kk_box_t kk_xsem_alloc(kk_integer_t n, kk_context_t* ctx) {
  kk_xsem_t* s = (kk_xsem_t*)kk_zalloc(sizeof(kk_xsem_t), ctx);
  uv_mutex_init(&s->mutex);
  s->count = (intptr_t)kk_integer_clamp_ssize_t(n, ctx);
  s->head = s->tail = NULL;
  kk_box_t b = kk_cptr_raw_box(&kk_xsem_free, s, ctx);
  kk_box_mark_shared(b, ctx);
  return b;
}

// Take a slot if one is free, without queueing.
bool kk_xsem_try_acquire(kk_box_t sbox, kk_context_t* ctx) {
  kk_xsem_t* s = (kk_xsem_t*)kk_cptr_raw_unbox_borrowed(sbox, ctx);
  uv_mutex_lock(&s->mutex);
  bool now = (s->count > 0);
  if (now) s->count--;
  uv_mutex_unlock(&s->mutex);
  kk_box_drop(sbox, ctx);
  return now;
}

kk_unit_t kk_xsem_release(kk_box_t sbox, kk_context_t* ctx) {
  kk_xsem_t* s = (kk_xsem_t*)kk_cptr_raw_unbox_borrowed(sbox, ctx);
  uv_mutex_lock(&s->mutex);
  kk_xwaiter_t* w = s->head;
  if (w != NULL) { s->head = w->next; if (s->head == NULL) s->tail = NULL; }
  else s->count++;
  uv_mutex_unlock(&s->mutex);
  if (w != NULL) {
    w->value = kk_unit_box(kk_Unit);
    kk_uv_waker_post(w->waker, &w->wake);
  }
  kk_box_drop(sbox, ctx);
  return kk_Unit;
}

static void kk_xsem_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  kk_xwaiter_t* w = (kk_xwaiter_t*)h;
  kk_xsem_t* s = (kk_xsem_t*)kk_cptr_raw_unbox_borrowed(w->owner, ctx);
  uv_mutex_lock(&s->mutex);
  bool unlinked = kk_xwaiters_unlink(&s->head, w);
  if (unlinked) {
    s->tail = NULL;
    for (kk_xwaiter_t* t = s->head; t != NULL; t = t->next) s->tail = t;
  }
  uv_mutex_unlock(&s->mutex);
  if (unlinked) { kk_uv_waker_release(w->waker); kk_xwaiter_free(w, ctx); }
  else w->cancelled = true;   // `kk_xwaiter_fire` gives the granted slot back
}

// Await setup (loop thread): take a free slot at once, or queue for the next one
// released.
kk_std_core_exn__error kk_xsem_acquire(kk_uv_loop_t loop, kk_box_t sbox, kk_function_t resume, kk_context_t* ctx) {
  kk_xsem_t* s = (kk_xsem_t*)kk_cptr_raw_unbox_borrowed(sbox, ctx);
  kk_uv_waker_t* waker = kk_uv_waker_hold(kk_uv_loop(loop, ctx), ctx);
  if (waker == NULL) { kk_function_drop(resume, ctx); kk_box_drop(sbox, ctx); return kk_error_from_uv_errno(UV_ENOMEM, ctx); }
  kk_xwaiter_t* w = NULL;
  uv_mutex_lock(&s->mutex);
  if (s->count > 0) s->count--;
  else {
    w = kk_xwaiter_new(waker, resume, sbox, true, ctx);
    if (s->tail != NULL) s->tail->next = w; else s->head = w;
    s->tail = w;
  }
  uv_mutex_unlock(&s->mutex);
  if (w != NULL) return kk_result_uv_handle_dispose((uv_handle_t*)w, NULL, &kk_xsem_dispose, ctx);
  kk_uv_waker_release(waker);
  kk_box_drop(sbox, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, kk_unit_box(kk_Unit), ctx), ctx);
  return kk_result_uv_handle_dispose(NULL, NULL, &kk_xwaiter_unused_dispose, ctx);
}
