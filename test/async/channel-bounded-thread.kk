// A bounded channel across threads: a worker emits far more values than the bound, so its emits wait for the main loop's receives.
// The main loop receives only after a pause, so the producer must have stopped at exactly `bound` values, and then the stream ends with the worker's `close`.
import std/async
import std/async/thread
import std/time/duration

fun main()
  with ch <- with-channel(bound = 8, batch = 4)
  val sent : ref<global,int> = ref(0)
  spawn-thread(fn()
    with handle/try fn(err) println("worker: " ++ err.show)
    list(1, 100).foreach fn(i)
      ch.emit(i)
      sent.update(fn(n) n + 1)
    ch.close
  )
  wait(50.milli-seconds)
  println("producer stopped at: " ++ (!sent).show)
  val got = list(1, 100).map(fn(_) ch.receive.default(0))
  println("received: " ++ got.length.show ++ ", in order: " ++ (got == list(1, 100)).show)
  println("end of stream: " ++ ch.receive.show)
