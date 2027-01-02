// Canceling an interleaving from outside runs its strands' finalizers before the cancelation propagates.
import std/async
import std/time/duration

fun main()
  val r = timeout(20.milli-seconds)
    interleaved({ with finally { println("strand A: finalized") }; wait(1.seconds); 1 }, { wait(1.seconds); 2 })
  println("interleaved timed out: " ++ r.is-nothing.show)
  val r2 = timeout(20.milli-seconds)
    with finally { println("plain: finalized") }
    wait(1.seconds)
  println("plain timed out: " ++ r2.is-nothing.show)
  wait(50.milli-seconds)
  println("end")
