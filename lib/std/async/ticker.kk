/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

/* Repeating timers.

A repeated external callback never resumes user code: it only emits into a channel, and user code receives from the channel with ordinary one-shot awaits.
The registration is a resource, so it is released exactly once when the last branch leaves its scope, and re-registered when a branch re-enters after the release.
*/
module async/ticker

import std/num/int64
import std/time/duration
import async/internal
import async/async
import async/channel
import async/resource
import async/api/evloop
  [host=libc|jsnode]    async/api/uv/evloop
  [host=jsweb|wasmweb]  async/api/web/evloop

// A registered repeating timer: each expiry emits one tick into `ticks`.
abstract struct ticker( ticks : channel<()>, dispose : ref<global,dispose-fn> )

fun ticker-open( interval : duration ) : <async,exn> ticker
  val msecs = max(1.int64, interval.milli-seconds.int64)
  val ch = channel()
  val dispose = async-st{ ref(fn() ()) }
  do-sync( fn(evloop)
    match timer-setup-repeat(evloop, msecs, fn() { val _ = ch.try-emit(()); () })
      Ok(d)      -> { dispose := d; Ok(()) }
      Error(err) -> Error(err)
  , "ticker " ++ interval.show)
  Ticker(ch, dispose)

fun ticker-close( t : ticker ) : async ()
  val d = t.dispose
  async-ioc{ (!d)() }

// Run `action` with a timer that ticks every `interval`, and unregister the timer when the last branch leaves.
// Ticks that arrive while no branch is receiving are queued.
pub fun every( interval : duration, action : (t : resource<ticker>) -> <async,exn|e> a ) : <async,exn|e> a
  with-resource({ ticker-open(interval) }, ticker-close, action)

// Wait for the next tick.
pub fun resource/tick( t : resource<ticker> ) : <async,ndet> ()
  t.current.ticks.receive.default(())
