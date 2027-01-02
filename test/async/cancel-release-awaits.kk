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
  // A release reached by a normal return from a canceled scope also runs in the parent scope.
  val r3 = unsafe-uncancel
    cancelation-scope
      with finally
        wait(5.milli-seconds)
        println("normal return: the release awaited")
      cancel-outstanding()
  println("normal return result: " ++ r3.show)
  // A `firstof` loser whose receive completed before it lost resumes with the value, returns, and its release can await.
  val ch = channel()
  val r4 = firstof({ with finally { wait(5.milli-seconds); println("loser: the release awaited") }; val _ = ch.receive; "loser" }, { ch.emit(1); "winner" })
  println("firstof result: " ++ r4)
