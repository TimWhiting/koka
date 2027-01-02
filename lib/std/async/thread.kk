/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

/* Threading for asynchronous programs.

This module offloads heavy, self-contained computations onto worker threads so
they do not block the async loop that requested them. On native (`libc`) hosts
the work runs on a libuv threadpool thread with its own Koka heap; the result is
marked _thread-shared_ (atomic refcounts) before it crosses back to the
requesting loop. On hosts without OS threads (web/wasm) `compute` degrades to a
cooperative strand with the exact same API, so applications stay portable.
Wasi should support threads, but we don't support wasi threads yet.

# Data offload

    fun main()
      val n = compute fn() heavy-pure-work()   // runs off the async loop
      println("result: " ++ n.show)

While `compute` runs, the requesting loop keeps servicing other strands (timers,
subscriptions, animation), so a UI thread stays responsive during heavy work.
*/
module async/thread

import std/core/unsafe
import std/core/exn
import async/async

// Select the host threading backend. Native uses real OS worker threads (libuv
// threadpool + uv_thread); every JavaScript/Wasm host degrades to a cooperative
// strand. `pub import` re-exports the backend's portable surface -- `spawn-thread`
// and `native-threads` -- through `std/async/thread`.
//
// Note on `spawn-thread`: workers are DETACHED -- there is no join handle and
// process exit does NOT wait for spawned workers; signal completion through a
// channel if work must finish before the main loop drains. On hosts without
// OS threads (js/wasm) `spawn-thread` is a no-op (the body is not run); gate
// threaded topologies on `native-threads()`.
pub import async/api/thread
  [host=libc]                          async/api/uv/thread
  [host=jsnode|jsweb|wasmweb] async/api/coop/thread
import async/api/wakeup
  [host=libc]                  async/api/uv/wakeup
  [host=jsnode|jsweb|wasmweb]  async/api/coop/wakeup

// Offload the pure computation `work` onto a worker thread (native) or a
// cooperative strand (web/wasm), and await its result on the current async loop
// without blocking it. Other strands (timers, subscriptions, animations) keep
// running while `work` executes.  Its result is marked thread-shared before it crosses back.
pub fun compute( work : () -> ioc a ) : <async,ioc> a
  await-compute(work)

// Run `action` holding a slot of `s`.
// A slot is held per branch, not shared: branches of a multi-shot continuation may run concurrently, and each is a holder.
// So a branch that re-enters takes a slot of its own (waiting if none is free), and every branch gives back its own slot when it leaves.
pub fun xsemaphore/with-slot( s : xsemaphore, action : () -> <async,ioc|e> a ) : <async,ioc|e> a
  s.acquire
  with finally
    s.release
  with initially fn(i)
    if i > 0 then s.acquire
  action()

// ----------------------------------------------------------------
// Cross-thread waits.
// The state of an `xlvar` or `xsemaphore` is one reference, updated only with `update-with`.
// It is a plain reference while it stays on one thread; once it reaches another thread it is thread-shared and every update is atomic.
// A waiting strand registers a `wakeup` in the state, and whoever removes it from there consumes it:
// an update that serves it posts it, and a cancelled wait that still finds it drops it.
// A cancelled wait that no longer finds it cancels it, so its delivery goes to `lost`.

// Remove the waiter with `id`, if it is still there.
fun remove-id( xs : list<(int, b)>, id : int ) : (list<(int, b)>, bool)
  match xs
    Nil -> (Nil, False)
    Cons(x, rest) ->
      if x.fst == id then (rest, True)
      else
        val (rest', found) = remove-id(rest, id)
        (Cons(x, rest'), found)

// A cancelled wait withdraws its registration, or marks its in-flight delivery as lost.
fun withdraw( r : ref<global,b>, id : int, w : wakeup<c>, remove : (b, int) -> (b, bool) ) : ioc ()
  if r.update-with(fn(st) remove(st, id)) then w.drop else w.cancel

// ----------------------------------------------------------------
// xlvar: a monotonic variable whose readers suspend rather than block.
// Any thread may `put`; `get` is an await on the caller's own loop.
//
// The value only grows: `put` merges with `combine`, and `get` waits for a value that satisfies `ready`.
// Both must be monotone -- once `ready` holds it must keep holding as the value grows -- and total and cheap, since they run while the variable is locked, on whichever thread updates it.
// A write-once promise is `xlvar(Nothing)`, `put` keeping the first `Just`, and `get(is-just)`.

abstract value struct xlvar<a>( state : ref<global,lvstate<a>> )

value struct lvstate<a>( value : a, waiters : list<(int, lvwaiter<a>)> )

value struct lvwaiter<a>( ready : (a) -> bool, wake : wakeup<a> )

pub fun xlvar( init : a ) : ioc xlvar<a>
  Xlvar(ref(Lvstate(init, [])))

// The current value: a snapshot, which may grow right after.
pub fun xlvar/peek( v : xlvar<a> ) : ioc a
  val r = v.state
  (!r).value

// Merge `x` into the value (`combine(x, current)`) and wake every reader the new value is ready for.
pub fun xlvar/put( v : xlvar<a>, x : a, combine : (a, a) -> a ) : ioc ()
  val (nv, woken) = v.state.update-with fn(st)
    val nv = combine(x, st.value)
    val (woken, waiting) = st.waiters.partition(fn((_, w)) (w.ready)(nv))
    (Lvstate(nv, waiting), (nv, woken))
  woken.foreach(fn((_, w)) w.wake.post(nv))

// Wait, without blocking the thread, until the value satisfies `ready`, and return it.
// A cancelled wait withdraws its registration.
pub fun xlvar/get( v : xlvar<a>, ready : (a) -> bool ) : <async,ioc> a
  val now = v.peek
  if ready(now) then now
  else await-noexn("xlvar") fn(evloop, resume)
    val r = v.state
    val id = unique()
    val w = wakeup(evloop, resume, fn(_) ())
    val ready-now = r.update-with fn(st)
      if ready(st.value) then (st, Just(st.value))
      else (st(waiters = Cons((id, Lvwaiter(ready, w)), st.waiters)), Nothing)
    match ready-now
      Just(x) ->
        w.drop
        resume(x)
        fn() ()
      Nothing -> fn() withdraw(r, id, w, fn(st, i) { val (ws, found) = st.waiters.remove-id(i); (st(waiters = ws), found) })

// ----------------------------------------------------------------
// xsemaphore: a counting semaphore whose `acquire` suspends rather than blocks.
// Waiters are served in FIFO order.

abstract value struct xsemaphore( state : ref<global,semstate> )

// `waiters` is oldest first, so a waiting acquire appends in O(n) time.
// TODO: a two-list queue would make that O(1); waiter lists have been short so far.
value struct semstate( free : int, waiters : list<(int, wakeup<()>)> )

// A semaphore with `n` free slots.
pub fun xsemaphore( n : int ) : ioc xsemaphore
  Xsemaphore(ref(Semstate(n, [])))

fun take-slot( st : semstate ) : (semstate, bool)
  if st.free > 0 then (st(free = st.free - 1), True) else (st, False)

// Take a slot, waiting without blocking the thread until one is free.
// A cancelled wait passes on a slot it was handed in the meantime.
pub fun xsemaphore/acquire( s : xsemaphore ) : <async,ioc> ()
  if !s.state.update-with(take-slot) then
    await-noexn("xsemaphore") fn(evloop, resume)
      val r = s.state
      val id = unique()
      val w = wakeup(evloop, fn(_) resume(()), fn(_) s.release)
      val got = r.update-with fn(st)
        if st.free > 0 then (st(free = st.free - 1), True)
        else (st(waiters = st.waiters ++ [(id, w)]), False)
      if got then
        w.drop
        resume(())
        fn() s.release   // cancelled before the resumption ran: the slot is passed on
      else fn() withdraw(r, id, w, fn(st, i) { val (ws, found) = st.waiters.remove-id(i); (st(waiters = ws), found) })

// Give back a slot: to the longest waiting strand, or to the free count.
pub fun xsemaphore/release( s : xsemaphore ) : ioc ()
  val next = s.state.update-with fn(st)
    match st.waiters
      Cons((_, w), rest) -> (st(waiters = rest), Just(w))
      Nil -> (st(free = st.free + 1), Nothing)
  match next
    Just(w) -> w.post(())
    Nothing -> ()
