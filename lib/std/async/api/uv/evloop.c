/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// for IDE
// #define __EMSCRIPTEN__
// #include <kklib.h>
// #include "evloop.h"
// #include <stdio.h>  // debug

#include <uv.h>

kk_std_core_exn__error kk_result_ok( kk_box_t val, kk_context_t* ctx ) {
  return kk_std_core_types__new_Ok(val,ctx);
}


// ---------------------------------------------------
// Handle/Request dispose
// ---------------------------------------------------

typedef void (kk_uv_dispose_fun_t)(void* p, void* arg, kk_context_t* ctx);

struct kk_uv_dispose_fun_closure_s {
  struct kk_function_s _base;
  void* p;
  void* arg;
  kk_uv_dispose_fun_t* dispose;
};

static kk_box_t kk_uv_dispose_fun(kk_function_t _fself, kk_context_t* ctx) {
  struct kk_uv_dispose_fun_closure_s* _self = kk_function_as(struct kk_uv_dispose_fun_closure_s*, _fself, ctx);
  void* p = _self->p;
  void* arg = _self->arg;
  kk_uv_dispose_fun_t* dispose = _self->dispose;
  kk_function_drop(_fself,ctx);
  dispose(p,arg,ctx);
  return kk_unit_box(kk_Unit);
}

kk_function_t kk_uv_dispose_fun_create(void* p, void* arg, kk_uv_dispose_fun_t* dispose, kk_context_t* ctx) {
  struct kk_uv_dispose_fun_closure_s* _self = kk_function_alloc_as(struct kk_uv_dispose_fun_closure_s, 1, ctx);
  _self->_base.fun = kk_kkfun_ptr_box(&kk_uv_dispose_fun, ctx);
  _self->p = p;
  _self->arg = arg;
  _self->dispose = dispose;
  return kk_datatype_from_base(&_self->_base, ctx);
}


kk_std_core_exn__error kk_result_uv_handle_dispose( uv_handle_t* handle, void* arg, kk_uv_handle_dispose_fun_t* dispose, kk_context_t* ctx ) {
  kk_function_t dispose_fun = kk_uv_dispose_fun_create((void*)handle,arg,(kk_uv_dispose_fun_t*)dispose,ctx);
  return kk_result_ok(kk_function_box(dispose_fun,ctx),ctx);
}

kk_std_core_exn__error kk_result_uv_handle_dispose0( uv_handle_t* handle, kk_context_t* ctx ) {
  return kk_result_uv_handle_dispose( handle, NULL, &kk_uv_handle_dispose, ctx);
}

kk_std_core_exn__error kk_result_uv_req_dispose( uv_req_t* req, void* arg, kk_uv_req_dispose_fun_t* dispose, kk_context_t* ctx ) {
  kk_function_t dispose_fun = kk_uv_dispose_fun_create((void*)req,arg,(kk_uv_dispose_fun_t*)dispose,ctx);
  return kk_result_ok(kk_function_box(dispose_fun,ctx),ctx);
}

kk_std_core_exn__error kk_result_uv_req_dispose0( uv_req_t* req, kk_context_t* ctx ) {
  return kk_result_uv_req_dispose( req, NULL, &kk_uv_req_dispose, ctx);
}


//---------------------------------------
// set allocator

#define KK_CUSTOM_INIT  kk_uv_alloc_init

static void* kk_malloc_ctx(size_t size) {
  return kk_malloc(size, kk_get_context());
}
static void* kk_realloc_ctx(void* p, size_t size) {
  return kk_realloc(p, size, kk_get_context());
}
static void* kk_calloc_ctx(size_t count, size_t size) {
  return kk_zalloc(count*size, kk_get_context());
}
// libuv also frees from its own process destructor (`uv_library_shutdown`), which can run
// after Koka's context is released; getting the context there would create a new one.
// `kk_free` does not use its context, so none is requested.
static void kk_free_ctx(void* p) {
  kk_free(p, NULL);
}
static void kk_uv_alloc_init(kk_context_t* _ctx){
  uv_replace_allocator(&kk_malloc_ctx, &kk_realloc_ctx, &kk_calloc_ctx, &kk_free_ctx);
}


//---------------------------------------
// utility
//---------------------------------------

kk_std_core_exn__error kk_error_from_uv_errno( int err, kk_context_t* ctx ) {
  if (err > 0) {
    return kk_error_from_errno(err,ctx);
  }
  else {
    const int syserr = -err; /* uv error codes are negative */
    const char* serr = uv_strerror(err);
    kk_string_t msg = kk_string_alloc_from_qutf8( serr, ctx );
    // kk_free(serr,ctx);
    return kk_std_core_types__new_Error( kk_std_core_exn__exception_box( kk_std_core_exn__new_Exception( msg,
                  kk_std_core_exn__new_ExnSystem(kk_reuse_null, 0, kk_integer_from_int(syserr,ctx), ctx), ctx), ctx), ctx );
  }
}


//---------------------------------------
// internal async call
//---------------------------------------

// typedef void (uv_arg_callback_t)(void* arg);

// typedef struct uv_closure_s {
//   uv_arg_callback_t* cb;
//   void*              arg;
// } uv_closure_t;

// static void uv_async_call_cb( uv_timer_t* t ) {
//   uv_closure_t* c = (uv_closure_t*)(t->data);
//   uv_arg_callback_t* cb = c->cb;
//   void* arg = c->arg;
//   kk_context_t* ctx = kk_get_context();
//   kk_free(c,ctx);
//   uv_close((uv_handle_t*)t,NULL);
//   kk_free(t,ctx);
//   cb(arg);
// }

// static void uv_async_call(uv_loop_t* loop, uv_arg_callback_t* cb, void* arg, uint64_t millisecs) {
//   kk_context_t* ctx = kk_get_context();
//   uv_timer_t* t   = kk_zalloc(sizeof(uv_timer_t),ctx);
//   uv_closure_t* c = kk_zalloc(sizeof(uv_closure_t),ctx);
//   c->cb = cb;
//   c->arg = arg;
//   uv_timer_init(loop,t);  
//   uv_timer_start(t,&uv_async_call_cb, millisecs, 0 );  
// }


//---------------------------------------
// handles
//---------------------------------------

kk_std_core_exn__error kk_result_uv_handle( uv_handle_t* h, kk_context_t* ctx ) {
  return kk_result_ok(kk_cptr_box(h,ctx),ctx);  // not freed, treat as an opaque value and free explicitly
}

int kk_uv_handle_create( size_t sz, kk_function_t cb, uv_handle_t** phandle, kk_context_t* ctx ) {
  uv_handle_t* h = *phandle = (uv_handle_t*)kk_zalloc(sz,ctx);
  if (h==NULL) {
    kk_function_drop(cb,ctx);
    return UV_ENOMEM;
  }
  else {
    h->data = kk_datatype_as_ptr(cb,ctx);
    return 0;
  }
}

void kk_uv_handle_free(uv_handle_t* h, kk_context_t* ctx) {
  if (h->data != NULL) {
    // drop the callback (just in case, should have been set NULL already in handle_close/callback)
    kk_datatype_drop( kk_datatype_from_ptr((kk_ptr_t)(h->data),ctx), ctx );
    h->data = NULL;
  }
  kk_free(h,ctx);
}

static void kk_uv_handle_close_cb(uv_handle_t* h) {
  kk_uv_handle_free(h,kk_get_context());
}

void kk_uv_handle_close(uv_handle_t* h) {
  if (h==NULL) return;
  if (uv_is_closing(h)) return;  // already closing (or closed); avoid calling `uv_close` twice
  if (h->data != NULL) {
    // drop the callback function right away
    // if a handle is disposed, uv might still schedule the callback; setting it to NULL prevents the callback still being called
    kk_context_t* ctx = kk_get_context();
    kk_function_drop( kk_datatype_from_ptr((kk_ptr_t)(h->data),ctx), ctx );
    h->data = NULL;
  }
  uv_close(h, &kk_uv_handle_close_cb);  // if uv_close is called, any in-progress request is called with UV_ECANCELED (<https://docs.libuv.org/en/v1.x/handle.html>)
}

void kk_uv_handle_dispose(uv_handle_t* handle, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  kk_unused(ctx);
  if (handle==NULL) return;
  kk_uv_handle_close((uv_handle_t*)handle);
}

void kk_uv_handle_callback(uv_handle_t* h) {
  if (h==NULL) return;
  if (h->data != NULL) {
    kk_context_t* ctx = kk_get_context();
    kk_function_t cb = kk_datatype_from_ptr((kk_ptr_t)(h->data),ctx); // the call drops the `cb`
    h->data = NULL;
    kk_function_call0(cb,ctx);
  }
  kk_uv_handle_close(h);
}

// Invoke the stored callback of a repeating handle. The stored callback is
// duplicated (the `call` drops its copy) so the original remains available for
// the next invocation, and the handle is kept open. If the handle was closed or
// disposed (its `data` is set to NULL) a pending libuv invocation is ignored.
// This may be called from inside the callback itself to dispose of the handle:
// the handle is then closed, and subsequent invocations are ignored.
// `arg` is passed opaquely to the call-site (e.g. `&status` for connection
// callbacks); repeating timers pass NULL.
void kk_uv_handle_callback_repeat(uv_handle_t* h, void* arg, kk_uv_handle_call_fun_t* call ) {
  if (h==NULL) return;
  if (h->data != NULL) {
    kk_context_t* ctx = kk_get_context();
    kk_function_t cb = kk_datatype_from_ptr((kk_ptr_t)(h->data),ctx);  // borrow the stored callback
    call(kk_datatype_dup(cb,ctx),h,arg,ctx);  // the call drops its own copy
  }
}


//---------------------------------------
// requests
//---------------------------------------

int kk_uv_req_create( size_t sz, kk_function_t cb, uv_req_t** preq, kk_context_t* ctx ) {
  uv_req_t* req = *preq = (uv_req_t*)kk_zalloc(sz,ctx);
  if (req==NULL) {
    kk_function_drop(cb,ctx);
    return UV_ENOMEM;
  }
  else {
    req->data = kk_datatype_as_ptr(cb,ctx);
    return 0;
  }
}

void kk_uv_req_free(uv_req_t* req, kk_context_t* ctx) {
  if (req == NULL) return;
  if (req->data != NULL) {
    // drop the callback (just in case, should have been set NULL already in req_close/callback)
    kk_datatype_drop( kk_datatype_from_ptr((kk_ptr_t)(req->data),ctx), ctx );
    req->data = NULL;
  }
  if (req->type == UV_FS) {
    uv_fs_req_cleanup((uv_fs_t*)req);
  }
  kk_free(req,ctx);
}

// static void kk_uv_req_close_cb(void* req) {
//   kk_uv_req_free((uv_req_t*)req,kk_get_context());
// }

void kk_uv_req_close(uv_req_t* req) {
  if (req==NULL) return;
  kk_context_t* ctx = kk_get_context();    
  if (req->data != NULL) {
    // drop the callback
    kk_datatype_drop( kk_datatype_from_ptr((kk_ptr_t)(req->data),ctx), ctx );
    req->data = NULL;
  }
  kk_uv_req_free(req,ctx);
  // uv_async_call(req->loop, (void*)req, &kk_uv_req_close_cb, 0);  // todo: can we call this right away?
}

// This is the Koka dispose functions called on cancelation
void kk_uv_req_dispose(uv_req_t* req, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  if (req==NULL) return;
  if (req->data != NULL) {
    // drop the callback so it will never be called
    kk_datatype_drop( kk_datatype_from_ptr((kk_ptr_t)(req->data),ctx), ctx );
    req->data = NULL;
  }
  uv_cancel(req);
  // if cancel succeeds, the request uv callback is called later with UV_ECANCELED (and closes the request)
  // if it fails, the uv callback will also be called (or has been called) (which closes/closed the request)
}

void kk_uv_req_callback(uv_req_t* req, kk_uv_req_call_fun_t* call ) {
  if (req==NULL) return;
  if (req->data != NULL) {
    kk_context_t* ctx = kk_get_context();
    kk_function_t cb = kk_datatype_from_ptr((kk_ptr_t)(req->data),ctx); // the call drops the `cb`
    req->data = NULL;    
    call(cb,req,ctx);  // call it
  }  
  kk_uv_req_close(req);
}

// -----------------------------------------------------
// Event Loop

kk_uv_loop_t kk_uv_loop_init(kk_context_t* ctx) {
  uv_loop_t* const uvloop = (uv_loop_t*)kk_zalloc(sizeof(uv_loop_t),ctx);
  if (uvloop != NULL) {
    uv_loop_init(uvloop);
  }
  return kk_cptr_raw_box(&kk_free_fun,uvloop,ctx);
}

uv_loop_t* kk_uv_loop(kk_uv_loop_t loop_borrowed, kk_context_t* ctx) {
  return (uv_loop_t*)kk_cptr_raw_unbox_borrowed(loop_borrowed, ctx);
}

static char* kk_uv_handle_type_str(uv_handle_t* handle) {
  switch (handle->type) {
    #define XX(code,lc) case UV_##code: return #lc;
    UV_HANDLE_TYPE_MAP(XX)
    #undef XX
    default: return "unknown";
  }
}

static void kk_uv_loop_walk_cb(uv_handle_t* handle, void* arg) {
  const char* closing_msg = uv_is_closing(handle) ? " [closing]" : "";
  const char* active_msg  = uv_is_active(handle) ? " [active]" : "";
  kk_warning_message(" - %s handle%s%s\n", kk_uv_handle_type_str(handle), active_msg, closing_msg);
}


// -----------------------------------------------------
// Cross-thread wakes

// The loop's waker lives in `uv_loop_t.data`. It is unreferenced while nobody holds
// it, so an idle waker never keeps a loop running, and it is closed when the loop
// has finished. A post can only come from a waiter that still holds the waker, so
// no thread can post to a closed one.
// The same structure holds the loop's deferred callbacks (see `kk_defer_setup`), which only the loop thread touches.
typedef struct kk_uv_deferred_s kk_uv_deferred_t;
struct kk_uv_deferred_s {
  kk_function_t     cb;
  kk_uv_deferred_t* next;
};

struct kk_uv_waker_s {
  uv_async_t    async;   // MUST be first: we alias `kk_uv_waker_t*` <-> `uv_async_t*`
  uv_mutex_t    mutex;
  kk_uv_wake_t* head;    // FIFO, guarded by `mutex`
  kk_uv_wake_t* tail;
  intptr_t      holds;   // loop thread only
  uv_check_t    check;   // runs the deferred callbacks after each poll phase while any are queued
  uv_idle_t     idle;    // active while any are queued, so the poll does not block
  kk_uv_deferred_t* dhead;   // FIFO of deferred callbacks
  kk_uv_deferred_t* dtail;
  int           open;    // handles not yet closed
};

// libuv coalesces `uv_async_send`s, so each wake drains the whole queue.
static void kk_uv_waker_cb(uv_async_t* async) {
  kk_uv_waker_t* w = (kk_uv_waker_t*)async;
  kk_context_t* ctx = kk_get_context();
  uv_mutex_lock(&w->mutex);
  kk_uv_wake_t* item = w->head; w->head = NULL; w->tail = NULL;
  uv_mutex_unlock(&w->mutex);
  while (item != NULL) {
    kk_uv_wake_t* next = item->next;   // `fire` may free the item
    item->fire(item, ctx);
    item = next;
  }
}

static void kk_uv_idle_cb(uv_idle_t* idle) {
  kk_unused(idle);
}

// Run the callbacks deferred before this pass; those they defer run after the next poll phase.
static void kk_uv_deferred_cb(uv_check_t* check) {
  kk_uv_waker_t* w = (kk_uv_waker_t*)check->data;
  kk_context_t* ctx = kk_get_context();
  kk_uv_deferred_t* item = w->dhead; w->dhead = NULL; w->dtail = NULL;
  while (item != NULL) {
    kk_uv_deferred_t* next = item->next;
    kk_function_t cb = item->cb;
    kk_free(item, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_context_t*), cb, (cb, ctx), ctx);
    item = next;
  }
  if (w->dhead == NULL) {
    uv_check_stop(&w->check);
    uv_idle_stop(&w->idle);
  }
}

// The loop's waker and deferred queue, created on first use.
static kk_uv_waker_t* kk_uv_loop_state(uv_loop_t* loop, kk_context_t* ctx) {
  kk_uv_waker_t* w = (kk_uv_waker_t*)loop->data;
  if (w == NULL) {
    w = (kk_uv_waker_t*)kk_zalloc(sizeof(kk_uv_waker_t), ctx);
    if (w == NULL) return NULL;
    if (uv_async_init(loop, &w->async, &kk_uv_waker_cb) != 0) { kk_free(w, ctx); return NULL; }
    uv_mutex_init(&w->mutex);
    uv_unref((uv_handle_t*)&w->async);
    uv_check_init(loop, &w->check);
    w->check.data = w;
    uv_idle_init(loop, &w->idle);
    w->open = 3;
    loop->data = w;
  }
  return w;
}

kk_uv_waker_t* kk_uv_waker_hold(uv_loop_t* loop, kk_context_t* ctx) {
  kk_uv_waker_t* w = kk_uv_loop_state(loop, ctx);
  if (w == NULL) return NULL;
  if (w->holds++ == 0) uv_ref((uv_handle_t*)&w->async);
  return w;
}

// Run `cb` after the poll phase of this loop iteration, after the callbacks deferred before it (as Node's `setImmediate`).
// Unlike a zero timer it allocates no handle, and callbacks deferred from I/O callbacks run in the same iteration.
bool kk_defer_setup(kk_uv_loop_t loop, kk_function_t cb, kk_context_t* ctx) {
  kk_uv_waker_t* w = kk_uv_loop_state(kk_uv_loop(loop, ctx), ctx);
  kk_uv_deferred_t* item = (w == NULL ? NULL : (kk_uv_deferred_t*)kk_malloc(sizeof(kk_uv_deferred_t), ctx));
  kk_box_drop(loop, ctx);
  if (item == NULL) { kk_function_drop(cb, ctx); return false; }
  item->cb = cb;
  item->next = NULL;
  if (w->dtail != NULL) w->dtail->next = item;
  else {
    w->dhead = item;
    uv_check_start(&w->check, &kk_uv_deferred_cb);
    uv_idle_start(&w->idle, &kk_uv_idle_cb);
  }
  w->dtail = item;
  return true;
}

void kk_uv_waker_release(kk_uv_waker_t* w) {
  if (--w->holds == 0) uv_unref((uv_handle_t*)&w->async);
}

void kk_uv_waker_post(kk_uv_waker_t* w, kk_uv_wake_t* item) {
  item->next = NULL;
  uv_mutex_lock(&w->mutex);
  if (w->tail != NULL) w->tail->next = item; else w->head = item;
  w->tail = item;
  uv_async_send(&w->async);
  uv_mutex_unlock(&w->mutex);
}

static void kk_uv_state_close_cb(uv_handle_t* h) {
  kk_uv_waker_t* w = (kk_uv_waker_t*)h->loop->data;
  if (--w->open == 0) {
    h->loop->data = NULL;
    uv_mutex_destroy(&w->mutex);
    kk_free(w, kk_get_context());
  }
}

// The loop has finished, so nobody holds the waker and nothing is deferred: close both before the loop.
static void kk_uv_waker_close(uv_loop_t* loop) {
  kk_uv_waker_t* w = (kk_uv_waker_t*)loop->data;
  if (w == NULL) return;
  uv_close((uv_handle_t*)&w->async, &kk_uv_state_close_cb);
  uv_close((uv_handle_t*)&w->check, &kk_uv_state_close_cb);
  uv_close((uv_handle_t*)&w->idle, &kk_uv_state_close_cb);
  uv_run(loop, UV_RUN_NOWAIT);   // runs the close callbacks
}

void kk_uv_loop_close(kk_uv_loop_t loop, kk_context_t* ctx) {
  uv_loop_t* const uvloop = kk_uv_loop(loop,ctx);
  kk_uv_waker_close(uvloop);
  int ret = uv_loop_close(uvloop);
  if (ret != 0) {
    if (ret == UV_EBUSY) {
      kk_warning_message("event loop closed with open child handles:\n");
      uv_walk(uvloop, kk_uv_loop_walk_cb, NULL);
    } else {
      kk_warning_message("event loop close returned error: %s\n", uv_strerror(ret));
    }
  }
  kk_box_drop(loop,ctx);
}

void kk_uv_loop_run(kk_uv_loop_t loop, kk_context_t* ctx) {
  uv_loop_t* const uvloop = kk_uv_loop(loop,ctx);
  int ret = UV_UNKNOWN_HANDLE;
  if (uvloop!=NULL) {
    ret = uv_run(uvloop,UV_RUN_DEFAULT);
  }
  if (ret!=0){
    kk_warning_message("event loop closed: %s\n", uv_strerror(ret));
  }
  kk_box_drop(loop,ctx);
}

