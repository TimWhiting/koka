// Channel scopes, closing, batching and cancellation on one loop.
import std/async
import std/time/duration

effect amb
  ctl flip() : bool

// The scope closes the channel: queued values can still be received, then the stream ends, and emits fail.
fun scope-closes() : <async,io> ()
  val ch = with-channel fn(ch)
    ch.emit(1)
    ch
  println("after the scope: " ++ [ch.receive, ch.receive].show)
  println("emit after close: " ++ (try{ ch.emit(2) }).is-error.show ++ ", try-emit: " ++ ch.try-emit(2).show)

// With `batch = 3`, a producer waiting on a full channel is let in only once 3 places are free.
fun batching() : <async,io> ()
  with ch <- with-channel(bound = 3, batch = 3)
  val _ = interleaved({
    list(1, 5).foreach fn(i)
      ch.emit(i)
      println("sent " ++ i.show)
  }, {
    list(1, 5).foreach fn(_)
      wait(5.milli-seconds)
      println("received " ++ ch.receive.show)
  })
  ()

// A multi-shot resumption re-enters the scope after the first branch closed the channel: the channel reopens for the second.
fun reentry() : <async,io> ()
  with handler
    ctl flip()
      resume(True)
      resume(False)
  with ch <- with-channel
  val b = flip()
  ch.emit(if b then 1 else 2)
  println("branch " ++ b.show ++ " received " ++ ch.receive.show)

// A cancelled emit that was waiting for room leaves no value behind.
fun cancel-emit() : <async,io> ()
  with ch <- with-channel(bound = 1)
  ch.emit(1)
  val r = timeout(10.milli-seconds){ ch.emit(2) }
  println("waiting emit timed out: " ++ r.is-nothing.show ++ ", then " ++ [ch.try-receive, ch.try-receive].show)

fun main()
  scope-closes()
  batching()
  reentry()
  cancel-emit()
