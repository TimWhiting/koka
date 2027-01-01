// An `initially` whose initializer awaits, run again when a multi-shot handler resumes across it.
import std/async
import std/time/duration

effect amb
  ctl flip() : bool

fun main()
  println(run())

fun run() : <async,console> string
  with handler
    ctl flip()
      val a = resume(True)
      val b = resume(False)
      a ++ " | " ++ b
  with initially fn(n)
    wait(10.milli-seconds)
    println("initially " ++ n.show)
  val b = flip()
  println("branch " ++ b.show)
  b.show
