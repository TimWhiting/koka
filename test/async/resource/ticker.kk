// A repeating timer as a resource: callbacks only emit into a channel, and each part ends only if its timer was disposed.
import std/async
import std/time/duration

effect amb
  ctl flip() : bool

fun ticks( t, n : int, name : string ) : <async,console,ndet> ()
  for(1,n) fn(i)
    t.tick
    println(name ++ ": tick " ++ i.show)

fun main()
  // returning releases the timer
  every(10.milli-seconds) fn(t)
    ticks(t, 3, "return")
  println("return: done")

  // a timeout cancels the pending tick, and unwinding releases the timer; how many ticks fit depends on load
  val n = ref(0)
  val r = timeout(35.milli-seconds)
    every(10.milli-seconds) fn(t)
      for(1,100) fn(_)
        t.tick
        n := !n + 1
  println("timeout: " ++ (if r.is-nothing then "timed out" else "finished") ++ " after " ++ (if !n > 0 then "some ticks" else "no ticks"))

  // the second resumption enters after the first branch released the timer, so it registers a new one
  with handler
    ctl flip()
      resume(True)
      resume(False)
  every(10.milli-seconds) fn(t)
    val b = flip()
    ticks(t, 2, "branch " ++ b.show)
  println("multi-shot: done")
