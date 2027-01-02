/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Native (libuv) threading backend for `std/async/thread`.
//
// Offloads a pure computation to a libuv threadpool worker thread and delivers
// the (thread-shared) result back on the owning async loop. See `thread.c` for
// the `mark_shared` discipline that keeps refcounts sound across threads.
module async/api/uv/thread

import async/api/uv/evloop  // transitively supplies the evloop.h declarations to thread.c
import async/internal
import async/async
import std/num/int32

extern import
  c[host=libc] file "thread.c"

// Primitive: queue `work` on the loop's threadpool, delivering its result to
// `resume` on the loop thread. Returns a dispose function (cancels the work).
extern compute-prim( evloop : any, work : () -> ioc a, resume : (a) -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_uv_queue_work"

// Run `work` on a worker thread and await its result on the current loop.
pub fun await-compute( work : () -> ioc a ) : <async,ioc> a
  match setup/await-error("compute", fn(evloop, resume) compute-prim(evloop, work, resume))
    Ok(x)      -> x
    Error(exn) -> impossible("async/compute: failed to queue work: " ++ exn.show)

// True on hosts with real OS worker threads (native); False on web/wasi where `spawn-thread` has no real thread.
pub fun native-threads() : bool
  True

// ----------------------------------------------------------------
// spawn-thread: a PERSISTENT worker thread running its OWN async loop.

extern spawn-thread-prim( body : () -> ioc (), priority : int32 ) : ioc ()
  c "kk_spawn_thread"

// How the OS should schedule a worker thread. A hint: a platform that cannot
// apply a level keeps its default.
pub type thread-priority
  // Work nobody is waiting on (macOS utility QoS; below-normal priority elsewhere).
  Background
  // The platform default.
  Normal
  // Latency-sensitive work such as animation or input: macOS user-interactive
  // QoS, whose timers are not coalesced; above-normal priority elsewhere (Linux
  // needs privilege for that, but always gets minimal timer slack).
  Interactive

fun priority-code( p : thread-priority ) : int32
  match p
    Background  -> 0.int32
    Normal      -> 1.int32
    Interactive -> 2.int32

// run a full async handler on THIS thread's own loop -- exactly what `async` does
// (event-loop-init + async/exn handlers + event-loop-run / uv_run). The spawned
// worker thread calls this so its body is a real async context.
fun thread-main( body : () -> <async,ioc> () ) : ioc ()
  async(body)

// Spawn a persistent OS worker thread that runs `body` under its OWN async loop.
// `body` is a real async context: it may `wait`, `spawn`, `receive`/`emit`, etc.
// The thread runs until `body`'s loop drains (no active handles), then exits.
// Cross-thread communication is via channels (`std/async/channel`), which are thread-safe.
//
// The worker is DETACHED: there is no join handle, and process exit does NOT
// wait for spawned workers -- when the main async loop drains and `main`
// returns, the process exits and any still-running workers are terminated
// mid-flight. If work must complete before exit, make the main loop wait for a
// completion message from the worker (e.g. `receive` a done-signal on a channel, as the
// bounded-channel layer does).
pub fun spawn-thread( body : () -> <async,ioc> (), priority : thread-priority = Normal ) : ioc ()
  spawn-thread-prim(fn() thread-main(body), priority.priority-code)
