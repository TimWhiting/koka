// Stress test for `xlvar` and `xsemaphore` (std/async/thread).
// Each check prints one line ending in "ok" or "FAIL".
import std/async
import std/async/thread
import std/time/duration

val n-threads = 8

fun check(label : string, good : bool) : console ()
  println(label ++ ": " ++ (if good then "ok" else "FAIL"))

// Emit from a thread body, which cannot raise: the channels here are unbounded and open, so the value is always queued.
fun put( ch : channel<a>, x : a ) : ioc ()
  val _ = ch.try-emit(x)
  ()

// Receive from a channel that is never closed while it is read.
fun take( ch : channel<a> ) : <async,ndet> a
  match ch.receive
    Just(x) -> x
    Nothing -> discontinue()

// Spawn `n` workers running `body(i)` and collect their results on this loop.
fun fan-out( n : int, body : (int) -> <async,ioc> a ) : <async,ioc> list<a>
  val results = channel()
  list(1, n).foreach fn(i)
    spawn-thread(fn() results.put(body(i)))
  val got = list(1, n).map(fn(_) results.take)
  results.close
  got

fun keep-first( x : maybe<int>, cur : maybe<int> ) : maybe<int>
  match cur
    Just -> cur
    Nothing -> x

// Many threads wait on one promise; a single put must wake every one of them.
fun test-promise() : <async,ioc> ()
  val p = xlvar(Nothing)
  val started = xlvar(0)
  val results = channel()
  list(1, n-threads).foreach fn(_)
    spawn-thread fn()
      started.put(1, fn(x, c) x + c)
      results.put(p.get(is-just).default(-1))
  // every waiter has at least started before the put
  val _ = started.get(fn(c) c >= n-threads)
  wait(10.milli-seconds)
  p.put(Just(42), keep-first)
  p.put(Just(7), keep-first)
  val got = list(1, n-threads).map(fn(_) results.take)
  results.close
  check("promise wakes all " ++ n-threads.show ++ " waiters, first put wins", got.all(fn(x) x == 42))

// Concurrent puts from many threads, while one strand of the main loop waits on
// the total and another keeps ticking: the ticks prove the wait does not block the
// loop.
fun test-counter() : <async,ioc> ()
  val total = xlvar(0)
  val per = 2000
  val target = n-threads * per
  val ticks = ref(0)
  val got = interleaved([
    { val _ = fan-out(n-threads, fn(_) { list(1, per).foreach(fn(_) total.put(1, fn(x, c) x + c)); 0 }); 0 },
    { total.get(fn(c) c >= target) },
    { while { total.peek < target } { wait(1.milli-seconds); ticks := !ticks + 1 }; 0 } ])
  check("counter reaches " ++ target.show ++ " from " ++ n-threads.show ++ " threads", got[1].default(0) == target)
  check("loop kept running during the wait", !ticks > 0)

// Get-or-create: every thread races to insert its own token under the same key;
// exactly one token wins and every thread reads the same one.
fun test-get-or-create() : <async,ioc> ()
  val m : xlvar<list<(int, int)>> = xlvar([])
  val rounds = 50
  val agreements = list(1, rounds).map fn(key)
    val winners = fan-out(n-threads) fn(i)
      m.put([(key, i)], fn(x, cur) if cur.any(fn((k, _)) k == key) then cur else x ++ cur)
      m.peek.lookup(fn(k) k == key).default(-1)
    match winners
      Cons(w, _) -> winners.all(fn(x) x == w) && w > 0
      Nil -> False
  check("get-or-create: one winner per key over " ++ rounds.show ++ " races", agreements.all(fn(b) b))

// A semaphore of width 2 never admits more than 2 holders.
fun test-semaphore() : <async,ioc> ()
  val sem = xsemaphore(2)
  // (entered, left) only grow, so this is a monotonic variable too
  val inout = xlvar((0, 0))
  fun add( d : (int, int), c : (int, int) ) : (int, int)
    (d.fst + c.fst, d.snd + c.snd)
  val peaks = fan-out(n-threads) fn(_)
    val held = list(1, 20).map fn(_)
      sem.with-slot fn()
        inout.put((1, 0), add)
        wait(1.milli-seconds)
        val (e, l) = inout.peek
        inout.put((0, 1), add)
        e - l
    held.maximum
  check("semaphore(2) peak holders = " ++ peaks.maximum.show, peaks.maximum <= 2 && peaks.maximum >= 1)

// Cancelled waits must withdraw: a timed-out `get` leaves no waiter behind, and a
// timed-out `acquire` must not swallow a slot.
fun test-cancel() : <async,ioc> ()
  val p = xlvar(Nothing)
  val r = timeout(5.milli-seconds, { p.get(is-just) })
  p.put(Just(1), keep-first)
  check("timed-out get returns Nothing, later put is harmless", r.is-nothing && p.peek == Just(1))
  val sem = xsemaphore(1)
  sem.acquire
  val a = timeout(5.milli-seconds, { sem.acquire })
  sem.release
  // the slot came back: two acquires in a row would hang if the cancelled one kept it
  val b = timeout(1.seconds, { sem.acquire })
  check("timed-out acquire gives no slot away", a.is-nothing && b.is-just)

pub fun main()
  test-promise()
  test-counter()
  test-get-or-create()
  test-semaphore()
  test-cancel()
  test-churn()

// Many waits in a row on one loop share its waker, and many channels are created
// and closed: the loop must still drain at the end (a waker still held would keep it
// running, or be reported when the loop closes).
fun test-churn() : <async,ioc> ()
  val n = 2000
  val counter = xlvar(0)
  val done = channel()
  spawn-thread fn()
    list(1, n).foreach fn(i)
      val _ = counter.get(fn(c) c >= i)
      ()
    done.put(True)
  list(1, n).foreach fn(_)
    counter.put(1, fn(x, c) x + c)
    val ch : channel<int> = channel()
    ch.close
  check("2000 waits in a row on one worker loop", done.take)
  done.close
