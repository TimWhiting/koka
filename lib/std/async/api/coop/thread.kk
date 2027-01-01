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
import async/channel

// Run `work` cooperatively: yield to other strands, then compute inline.
pub fun await-compute( work : () -> ioc a ) : <async,ioc> a
  yield()
  work()

// ----------------------------------------------------------------
// thread-safe channel + spawn-thread: on a single-threaded cooperative host
// there ARE no other threads, so an `xchannel` is just a plain channel and
// `native-threads()` is False (callers gate real threading on it). The API
// matches the native backend so `std/async/thread` stays host-consistent.

pub value struct xchannel<a>( chan : channel<a> )
pub value struct xsender<a>( chan : channel<a> )

// Accepted for API parity with the native backend; there are no OS threads to schedule.
pub type thread-priority
  Background
  Normal
  Interactive

pub fun native-threads() : bool
  False

pub fun xchannel() : async xchannel<a>
  Xchannel(channel())

pub fun xchannel/sender( x : xchannel<a> ) : xsender<a>
  Xsender(x.chan)

pub fun xsender/xemit( s : xsender<a>, value : a ) : ioc ()
  s.chan.emit-io(value)

pub fun xchannel/xemit( x : xchannel<a>, value : a ) : ioc ()
  x.chan.emit-io(value)

pub fun xchannel/xreceive( x : xchannel<a> ) : <async,ndet> a
  x.chan.receive

pub fun xchannel/try-xreceive( x : xchannel<a> ) : <async,ndet> maybe<a>
  x.chan.try-receive

// No native handle to close on a cooperative host; a no-op for API parity.
// (Unlike native, emits after `close` still deliver here -- but on a correctly
// gated single-threaded host nothing emits after close anyway.)
pub fun xchannel/close( x : xchannel<a> ) : ioc ()
  ()

// No OS threads here: gated out by `native-threads()`. On js/wasm hosts this is
// a TRUE no-op: the body is NOT run (not even inline -- running it inline would
// silently change concurrency semantics and can deadlock, e.g. a body that
// `xreceive`s values the caller only emits after `spawn-thread` returns).
// Deliberately inert rather than throwing, since it is never reached on a
// correctly-gated path: check `native-threads()` before relying on a worker.
pub fun spawn-thread( body : () -> <async,ioc> (), priority : thread-priority = Normal ) : ioc ()
  ()

// One loop, no threads: a monotonic variable is a ref plus the strands waiting on it.
// Each waiter is registered with an id, and a cancelled wait withdraws its registration.
pub value struct xlvar<a>( cell : ref<global, a>, waiters : ref<global, list<(int, (a) -> bool, (a) -> ioc ())>> )

pub fun xlvar( init : a ) : ioc xlvar<a>
  Xlvar(ref(init), ref([]))

pub fun xlvar/peek( v : xlvar<a> ) : ioc a
  val cell = v.cell
  !cell

pub fun xlvar/put( v : xlvar<a>, x : a, combine : (a, a) -> a ) : ioc ()
  val cell = v.cell
  val waiters = v.waiters
  val nv = combine(x, !cell)
  cell := nv
  val (ready, waiting) = (!waiters).partition(fn((_, r, _)) r(nv))
  waiters := waiting
  ready.foreach(fn((_, _, resume)) resume(nv))

pub fun xlvar/get( v : xlvar<a>, ready : (a) -> bool ) : <async,ioc> a
  val now = v.peek
  if ready(now) then now
  else await-noexn("xlvar") fn(_evloop, resume)
    val waiters = v.waiters
    val id = unique()
    waiters := Cons((id, ready, resume), !waiters)
    fn() waiters := (!waiters).filter(fn((i, _, _)) i != id)

// Waiters are served in FIFO order; a cancelled acquire withdraws, so a release never hands its slot to it.
pub value struct xsemaphore( count : ref<global, int>, waiters : ref<global, list<(int, () -> ioc ())>> )

pub fun xsemaphore( n : int ) : ioc xsemaphore
  Xsemaphore(ref(n), ref([]))

pub fun xsemaphore/acquire( s : xsemaphore ) : <async,ioc> ()
  val count = s.count
  if !count > 0 then count := !count - 1
  else await-noexn("xsemaphore") fn(_evloop, resume)
    val waiters = s.waiters
    val id = unique()
    waiters := !waiters ++ [(id, fn() resume(()))]
    fn() waiters := (!waiters).filter(fn((i, _)) i != id)

pub fun xsemaphore/release( s : xsemaphore ) : ioc ()
  val count = s.count
  val waiters = s.waiters
  match !waiters
    Cons((_, resume), rest) ->
      waiters := rest
      resume()
    Nil -> count := !count + 1
