// Two OS threads running Koka code concurrently must not corrupt the heap. The
// memory both threads reach is the empty evidence vector (a stuck static), the
// string literals and toplevel constants in C statics (stuck at first use or
// module init), and values sent through a channel (marked thread-shared).
//
// Part 1 churns shared constants and literals from both threads (`duration.show`);
// part 2 streams boxed structs to main while the worker keeps allocating.
import std/async
import std/time/duration
import std/async/thread

struct model( ticks : int, result : maybe<int> )

fun churn( n : int, acc : int ) : ioc int
  if n <= 0 then acc else
    val s = (n.milli-seconds).show      // dup/drops shared decimal/duration constants + literals
    churn(n - 1, acc + s.count)

fun sender-loop( out : channel<model>, n : int ) : <async,ioc,exn> ()
  if n >= 200 then () else
    wait(1.milli-seconds)               // concurrent allocation on the worker heap
    out.put(Model(n, if n > 3 then Just(n) else Nothing))
    sender-loop(out, n + 1)

// Emit from a thread body, which cannot raise: the channels here are unbounded and open, so the value is always queued.
fun put( ch : channel<a>, x : a ) : ioc ()
  val _ = ch.try-emit(x)
  ()

// Receive from a channel that is never closed while it is read.
fun take( ch : channel<a> ) : <async,ndet> a
  match ch.receive
    Just(x) -> x
    Nothing -> discontinue()

fun main()
  // part 1: both threads churn the same shared constants/literals
  val c : channel<int> = channel()
  spawn-thread(fn()
    with handle/try fn(err) println("worker exn: " ++ err.show)
    c.put(churn(10000, 0))
  )
  val m = churn(10000, 0)
  val w = c.take
  println("churn: main=" ++ m.show ++ " worker=" ++ w.show ++ (if m == w then " ok" else " MISMATCH"))
  c.close
  // part 2: boxed structs cross while the worker keeps allocating
  val x : channel<model> = channel()
  spawn-thread(fn()
    with handle/try fn(err) println("worker exn: " ++ err.show)
    sender-loop(x, 0)
  )
  val got = list(1, 200).map(fn(_) x.take.ticks)
  println("stream: received " ++ got.length.show ++ ", sum=" ++ got.sum.show)
  x.close
