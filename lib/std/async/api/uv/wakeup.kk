/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Native (libuv) cross-thread wakeup for `std/async`.
module async/api/uv/wakeup

import async/api/uv/evloop  // supplies the evloop.h declarations (the loop's waker) to wakeup.c

extern import
  c[host=libc] file "wakeup.c"

// wakeup: a one-shot wake of a strand waiting on its own loop, that any thread may fire (see thread.c).
// It is consumed exactly once, by whoever removes it from the structure it waits in:
// `post` (any thread) delivers a value, and `drop` (the waiting loop's thread) withdraws it unused.
// `cancel` (the waiting loop's thread) marks one that another thread removed but has not delivered yet, so its value goes to `lost`.

pub value struct wakeup<a>( cell : any )

extern wakeup-prim( evloop : any, resume : (a) -> ioc (), lost : (a) -> ioc () ) : ioc any
  c "kk_wakeup_new"

extern wakeup-post-prim( w : any, value : a ) : ioc ()
  c "kk_wakeup_post"

extern wakeup-drop-prim( w : any ) : ioc ()
  c "kk_wakeup_drop"

extern wakeup-cancel-prim( w : any ) : ioc ()
  c "kk_wakeup_cancel"

// Create a wakeup for a strand waiting on `evloop`; it keeps the loop alive until it is consumed.
pub fun wakeup( evloop : any, resume : (a) -> ioc (), lost : (a) -> ioc () ) : ioc wakeup<a>
  Wakeup(wakeup-prim(evloop, resume, lost))

pub fun wakeup/post( w : wakeup<a>, value : a ) : ioc ()
  wakeup-post-prim(w.cell, value)

pub fun wakeup/drop( w : wakeup<a> ) : ioc ()
  wakeup-drop-prim(w.cell)

pub fun wakeup/cancel( w : wakeup<a> ) : ioc ()
  wakeup-cancel-prim(w.cell)
