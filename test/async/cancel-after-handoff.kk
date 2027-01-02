// Strand B receives a value that strand A hands over synchronously, then A wins the `firstof`.
// B has completed its receive but not resumed when it is canceled: it resumes with the value, and its next await is canceled at once.
import std/async
import std/time/duration
import std/time/timer

fun main()
  val ch = channel()
  val (t, r) = elapsed
    timeout(3.seconds)
      firstof({ val _ = ch.receive; wait(2.seconds); "B" }, { ch.emit(1); "A" })
  println("result: " ++ r.show ++ ", took over a second: " ++ (t.milli-seconds > 1000).show)
