/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Cooperative fallback threading backend for `std/async/thread`.
//
// Web and wasi hosts have no OS threads, so `compute` degrades to a cooperative
// strand: yield to the loop once (giving other strands a chance to run), then
// run `work` inline on the single thread. Same API as the native backend, so
// applications stay portable.
module async/api/coop/thread

import async/async

// Run `work` cooperatively: yield to other strands, then compute inline.
pub fun await-compute( work : () -> ioc a ) : <async,ioc> a
  yield()
  work()

// Accepted for API parity with the native backend; there are no OS threads to schedule.
pub type thread-priority
  Background
  Normal
  Interactive

pub fun native-threads() : bool
  False

// No OS threads here: gated out by `native-threads()`. On js/wasm hosts this is
// a TRUE no-op: the body is NOT run (not even inline -- running it inline would
// silently change concurrency semantics and can deadlock, e.g. a body that
// `xreceive`s values the caller only emits after `spawn-thread` returns).
// Deliberately inert rather than throwing, since it is never reached on a
// correctly-gated path: check `native-threads()` before relying on a worker.
pub fun spawn-thread( body : () -> <async,ioc> (), priority : thread-priority = Normal ) : ioc ()
  ()
