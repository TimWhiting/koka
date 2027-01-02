// Once a scope is canceled, ordinary code in it is canceled at its next await, but a release (`finally`) runs in the parent scope and can still await.
import std/async
import std/time/duration

fun main()
  val r = timeout(10.milli-seconds)
    with finally
      wait(5.milli-seconds)
      println("timeout: the release awaited")
    wait(1.seconds)
  println("timeout result: " ++ r.show)
  val r2 = unsafe-uncancel
    cancelation-scope
      with finally
        wait(5.milli-seconds)
        println("scope: the release awaited")
      cancel-outstanding()
      wait(5.milli-seconds)
      println("scope: the wait after cancel-outstanding was not canceled")
  println("scope canceled: " ++ r2.is-nothing.show)
