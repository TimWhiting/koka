// An await whose callback never fires: does its `finally` run when the event loop exits?
import std/async

fun main()
  with finally
    println("finally: ran")
  println("before the await")
  await0("never") fn(_resume) Ok(fn() ())
  println("after the await")
