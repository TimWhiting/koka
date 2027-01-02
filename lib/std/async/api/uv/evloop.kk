/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/
module uv/evloop

import std/num/int64

extern import
  c[host=libc] { vcpkg="libuv"; library="uv" }

extern import
  c[host=libc,os=windows] { syslib="user32;iphlpapi;userenv;ws2_32;dbghelp;ole32;uuid;synchronization" }

extern import
  c { header-file="evloop.h"; file="evloop.c" }

extern import
  c  file "evloop-timer.c"
  js file "evloop-timer.js"

pub extern event-loop-init() : any
  c "kk_uv_loop_init"
  js inline "null"

pub extern event-loop-run(evloop : any) : ()
  c "kk_uv_loop_run"
  js inline "$std_core_types.Unit"

// Close the loop; it is not run again after this.
pub extern event-loop-close(evloop : any) : ()
  c  "kk_uv_loop_close"
  js inline "$std_core_types.Unit"

// Whether `event-loop-run` returns only when the loop has no work left, rather than at once because the host runs the loop.
pub extern event-loop-runs-to-completion() : bool
  c  inline "true"
  js inline "false"

pub extern timer-setup( evloop : any, millisecs : int64, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  c  "kk_timer_setup"
  js "kk_timer_setup"

pub extern timer-setup-repeat( evloop : any, millisecs : int64, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  c  "kk_timer_setup_repeat"
  js "kk_timer_setup_repeat"

pub extern immediate-setup( evloop : any, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  c  "kk_immediate_setup"
  js "kk_immediate_setup"

// Run `cb` after the poll phase of this loop iteration, after the callbacks deferred before it; `False` if it cannot be queued.
// Callbacks deferred from I/O callbacks run in the same iteration, after all of that poll's I/O callbacks.
pub extern defer-setup( evloop : any, cb : () -> ioc () ) : ioc bool
  c  "kk_defer_setup"
  js "kk_defer_setup"
