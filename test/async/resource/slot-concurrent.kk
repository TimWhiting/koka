// Two forks of one continuation run concurrently inside `with-slot` on a 1-slot semaphore.
import std/async
import std/async/thread
import std/time/duration

effect amb
  ctl flip() : bool

fun main()
  val sem = xsemaphore(1)
  val inside = ref(0)
  val peak = ref(0)
  with handler
    ctl flip()
      interleaved({ resume(True) }, { resume(False) })
      ()
  sem.with-slot
    val b = flip()
    inside := !inside + 1
    if !inside > !peak then peak := !inside
    wait(10.milli-seconds)
    inside := !inside - 1
    println("branch " ++ b.show ++ " done, peak holders so far " ++ (!peak).show)
