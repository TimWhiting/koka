/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/


/* Asynchronous channels.

A channel carries values of type `:a` between strands, on one loop or across threads.
Create one with `with-channel`, which closes it when the last branch leaves its scope:

    with ch <- with-channel(bound = 16)
    interleaved({ list(1,100).foreach(fn(i) ch.emit(i)); ch.close },
                { consume(ch) })

- `bound = 0` is unbounded; otherwise `emit` waits while `bound` values are waiting to be received, which is the backpressure point.
- `batch` is how many places must be free before waiting emits are let in, so a full channel wakes its producers in groups rather than one value at a time.
- `receive` returns `Nothing` once the channel is closed and drained.
- `try-emit` never waits, so it is the way in for a callback from the outside world, which is not a strand and cannot wait: it returns `False` when the channel is full or closed, and the callback decides whether to pause its source, drop, or coalesce.

The state is one reference, updated only with `update-with`.
It is a plain reference while the channel stays on one thread; once the channel reaches another thread it is thread-shared and every update is atomic.
A waiting strand registers a `wakeup` in the state, and whoever removes it from there consumes it (see `std/async/thread`).
*/
module async/channel

import async/internal
import async/async
import async/api/wakeup
  [host=libc]                  async/api/uv/wakeup
  [host=jsnode|jsweb|wasmweb]  async/api/coop/wakeup

// A channel of values of type `:a`.
abstract value struct channel<a>(
  chid  : int,
  bound : int,
  batch : int,
  state : ref<global,chstate<a>>
)

// `front` holds the oldest values in order and `back` the newest in reverse, so emit and receive take amortised constant time.
// A receive waits only while no value is queued, and an emit waits only while the channel is full.
// TODO: the waiting lists append in O(n) time; a two-list queue would make that O(1).
struct chstate<a>(
  front     : list<a>,
  back      : list<a>,
  size      : int,
  receivers : list<(int, wakeup<maybe<a>>)>,
  senders   : list<(int, pending<a>)>,
  closed    : bool,
  branches  : int
)

// A waiting emit: its value, and the wakeup that tells it whether the value was sent (`True`) or the channel closed (`False`).
value struct pending<a>( value : a, wake : wakeup<bool> )

// Create a channel that is not tied to a scope: it closes only when `close` is called.
// `bound = 0` is unbounded, and `batch` is clamped to `1 .. bound`.
pub fun channel( bound : int = 0, batch : int = 1 ) : async channel<a>
  async-ioc
    Channel(unique(), max(bound, 0), batch.max(1).min(max(bound, 1)), ref(Chstate([], [], 0, [], [], False, 0)))

// Run `action` with a fresh channel that is closed when the last branch leaves the scope.
// A channel is shared by every branch of a multi-shot resumption: a branch that re-enters after it closed reopens it.
pub fun with-channel( action : (channel<a>) -> <async|e> b, bound : int = 0, batch : int = 1 ) : <async|e> b
  val ch = channel(bound, batch)
  ch.enter
  with finally
    ch.leave
  with initially fn(i)
    if i > 0 then ch.enter
  action(ch)

fun enter( ch : channel<a> ) : async ()
  async-ioc
    ch.state.update fn(st)
      if st.branches == 0 then st(branches = 1, closed = False) else st(branches = st.branches + 1)

fun leave( ch : channel<a> ) : async ()
  async-ioc
    val last = ch.state.update-with fn(st) (st(branches = st.branches - 1), st.branches == 1)
    if last then ch.close-io

// ----------------------------------------------------------------
// The state transitions; each runs inside one `update-with`.

fun push( st : chstate<a>, x : a ) : chstate<a>
  st(back = Cons(x, st.back), size = st.size + 1)

fun pop( st : chstate<a> ) : (chstate<a>, maybe<a>)
  match st.front
    Cons(x, xs) -> (st(front = xs, size = st.size - 1), Just(x))
    Nil -> match st.back.reverse
      Cons(x, xs) -> (st(front = xs, back = [], size = st.size - 1), Just(x))
      Nil -> (st, Nothing)

type sent<a>
  Sent                               // queued
  Handed( w : wakeup<maybe<a>> )     // give it to this waiting receive
  Full
  Closed

fun send( st : chstate<a>, bound : int, x : a ) : (chstate<a>, sent<a>)
  if st.closed then (st, Closed)
  else match st.receivers
    Cons((_, w), rest) -> (st(receivers = rest), Handed(w))
    Nil -> if bound > 0 && st.size >= bound then (st, Full) else (st.push(x), Sent)

type took<a>
  Took( x : a, admitted : list<wakeup<bool>> )   // the value, and the waiting emits whose values were let in
  Empty
  Ended                                          // closed and drained

// Take the oldest value, and let waiting emits in once `batch` places are free.
fun take( st : chstate<a>, bound : int, batch : int ) : (chstate<a>, took<a>)
  match st.pop
    (st1, Just(x)) ->
      val free = bound - st1.size
      if st1.senders.is-nil || free < batch then (st1, Took(x, []))
      else
        val (inn, waiting) = st1.senders.split(free)
        val st2 = inn.foldl(st1(senders = waiting), fn(s, (_, p)) s.push(p.value))
        (st2, Took(x, inn.map(fn((_, p)) p.wake)))
    (st1, Nothing) -> (st1, if st1.closed then Ended else Empty)

// ----------------------------------------------------------------
// Emitting

// Emit `value` without waiting: `False` if the channel is full or closed.
// This is the way in for a callback from the outside world, on any thread.
pub fun try-emit( ch : channel<a>, value : a ) : ioc bool
  match ch.state.update-with(fn(st) st.send(ch.bound, value))
    Sent       -> True
    Handed(w)  -> { w.post(Just(value)); True }
    Full       -> False
    Closed     -> False

// Emit `values` in order without waiting, as `try-emit` would one at a time, except that waiting receives are woken only once all of them are queued.
// A receive woken by the first value then finds the others queued and takes them without waiting.
// Values that do not fit (the channel is full or closed) are dropped: the result is whether every value was emitted.
pub fun try-emit-all( ch : channel<a>, values : list<a> ) : ioc bool
  val (handed, all) = ch.state.update-with fn(st)
    val (st1, hs, ok) = values.foldl((st, [], True)) fn((s, hs, ok), x)
      match s.send(ch.bound, x)
        (s1, Handed(w)) -> (s1, Cons((w, x), hs), ok)
        (s1, Sent)      -> (s1, hs, ok)
        (s1, _)         -> (s1, hs, False)
    (st1, (hs, ok))
  handed.reverse.foreach(fn((w, x)) w.post(Just(x)))
  all

// Emit `value`, waiting while the channel is full.
// Raises an exception if the channel is closed.
pub fun emit( ch : channel<a>, value : a ) : <async,exn> ()
  val now = async-ioc
    match ch.state.update-with(fn(st) st.send(ch.bound, value))
      Sent      -> Just(True)
      Handed(w) -> { w.post(Just(value)); Just(True) }
      Full      -> Nothing
      Closed    -> Just(False)
  val sent = match now
    Just(ok) -> ok
    Nothing  -> ch.emit-wait(value)
  if !sent then throw("emit on a closed channel (" ++ ch.chid.show ++ ")")

// Wait until the value is let in (`True`) or the channel closes (`False`).
fun emit-wait( ch : channel<a>, value : a ) : async bool
  await-noexn("emit " ++ ch.chid.show) fn(evloop, resume)
    val r = ch.state
    val id = unique()
    val w = wakeup(evloop, resume, fn(_) ())   // a value let in for a cancelled emit is still sent
    val res = r.update-with fn(st)
      match st.send(ch.bound, value)
        (st1, Full) -> (st1(senders = st1.senders ++ [(id, Pending(value, w))]), Full)
        other       -> other
    match res
      Full ->
        fn() withdraw(r, id, w, fn(st, i) { val (ws, found) = st.senders.remove-id(i); (st(senders = ws), found) })
      Sent ->
        w.drop
        resume(True)
        fn() ()
      Handed(rw) ->
        w.drop
        rw.post(Just(value))
        resume(True)
        fn() ()
      Closed ->
        w.drop
        resume(False)
        fn() ()

// ----------------------------------------------------------------
// Receiving

// Receive the oldest value, waiting while there is none: `Nothing` once the channel is closed and drained.
pub fun receive( ch : channel<a> ) : <async,ndet> maybe<a>
  val now = async-ioc
    match ch.state.update-with(fn(st) st.take(ch.bound, ch.batch))
      Took(x, admitted) -> { admitted.foreach(fn(w) w.post(True)); Just(Just(x)) }
      Ended -> Just(Nothing)
      Empty -> Nothing
  match now
    Just(m)  -> m
    Nothing  -> ch.receive-wait

fun receive-wait( ch : channel<a> ) : async maybe<a>
  await-noexn("receive " ++ ch.chid.show) fn(evloop, resume)
    val r = ch.state
    val id = unique()
    val w = wakeup(evloop, resume, fn(m) match m { Just(x) -> ch.requeue(x); Nothing -> () })
    val res = r.update-with fn(st)
      match st.take(ch.bound, ch.batch)
        (st1, Empty) -> (st1(receivers = st1.receivers ++ [(id, w)]), Empty)
        other        -> other
    match res
      Empty ->
        fn() withdraw(r, id, w, fn(st, i) { val (ws, found) = st.receivers.remove-id(i); (st(receivers = ws), found) })
      Took(x, admitted) ->
        w.drop
        admitted.foreach(fn(a) a.post(True))
        resume(Just(x))
        fn() ch.requeue(x)   // cancelled before the resumption ran: the value goes back
      Ended ->
        w.drop
        resume(Nothing)
        fn() ()

// Give a value back that a cancelled receive was handed: to the next waiting receive, or to the front of the queue.
fun requeue( ch : channel<a>, x : a ) : ioc ()
  val next = ch.state.update-with fn(st)
    match st.receivers
      Cons((_, w), rest) -> (st(receivers = rest), Just(w))
      Nil -> (st(front = Cons(x, st.front), size = st.size + 1), Nothing)
  match next
    Just(w) -> w.post(Just(x))
    Nothing -> ()

// Receive a value if one is waiting, without waiting: `Nothing` if there is none (or the channel is closed and drained).
pub fun try-receive( ch : channel<a> ) : <async,ndet> maybe<a>
  async-ioc
    match ch.state.update-with(fn(st) st.take(ch.bound, ch.batch))
      Took(x, admitted) -> { admitted.foreach(fn(w) w.post(True)); Just(x) }
      _ -> Nothing

// ----------------------------------------------------------------
// Closing

// Close the channel: waiting receives get `Nothing`, and waiting and later emits fail.
// Values already queued can still be received.
pub fun close( ch : channel<a> ) : async ()
  async-ioc
    ch.close-io

fun close-io( ch : channel<a> ) : ioc ()
  val (rs, ss) = ch.state.update-with fn(st)
    if st.closed then (st, ([], []))
    else (st(closed = True, receivers = [], senders = []), (st.receivers, st.senders))
  rs.foreach(fn((_, w)) w.post(Nothing))
  ss.foreach(fn((_, p)) p.wake.post(False))

// ----------------------------------------------------------------
// Waiter lists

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
fun withdraw( r : ref<global,s>, id : int, w : wakeup<c>, remove : (s, int) -> (s, bool) ) : ioc ()
  if r.update-with(fn(st) remove(st, id)) then w.drop else w.cancel

// ----------------------------------------------------------------
// Internal

// Treat `do-await` as `no-wait` calls, and emit the resumption eventually in the given channel.
pub fun emit-on-await(ch : channel<() -> <async|e> ()>, action : () -> <async|e> () ) : <async|e> ()
  override handle<async-await>(action)
    raw ctl do-await(setup,scope,lab)
      // turn awaits into no-awaits, allowing other strands to execute
      no-await(setup, scope, "emit-on-await " ++ ch.chid.show ++ ": " ++ lab) fn(res)
        val _ = ch.try-emit( fn() rcontext.resume(res) )   // the channel is unbounded and never closed
        ()
      ()
    fun no-await(setup,scope,l,f) no-await(setup,scope,l,f)
