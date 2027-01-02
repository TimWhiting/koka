// A channel shared with a worker thread (native libuv).
//
// A `spawn-thread` worker runs its own async loop and emits values into a channel that the main loop receives from.
// Each cross-thread emit marks the value thread-shared and wakes the main loop through its waker.
import std/async
import std/time/duration
import std/async/thread

fun main()
  val x : channel<int> = channel()
  spawn-thread(fn()                         // a worker thread with its own async loop
    list(1, 5).foreach fn(i)
      val _ = x.try-emit(i * 10)           // wake the main loop from another thread
      wait(10.milli-seconds)
  , priority = Interactive)
  val got = list(1, 5).map(fn(_) x.receive.default(0))
  println("received: " ++ got.show)          // [10,20,30,40,50], in order
  println("sum: " ++ got.sum.show)           // 150
