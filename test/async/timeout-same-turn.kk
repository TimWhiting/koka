// A timeout whose timer and a read completion are handed to the strands in the same batch: the read resumes with its data, and the next read is canceled.
import std/async
import std/async/net/tcp
import std/time/duration
import std/time/timer
import std/num/float64

// Block the event loop (no await) for `ms` milliseconds.
fun busy( ms : int ) : <ndet,div> ()
  val start = ticks()
  fun go() { if (ticks() - start).milli-seconds < ms then go() }
  go()

fun main()
  with l <- tcp-listen("127.0.0.1", 0)
  val port = l.local-port
  with client <- tcp-connect("127.0.0.1", port)
  l.accept fn(c)
    client.write("x".bytes)
    val r = timeout(2.seconds)
      interleaved({
        timeout(1.milli-seconds)
          val a = c.read          // data is ready, but the loop is blocked
          val b = c.read          // no more data: only the timeout can end this
          (a ++ b).string
      }, { busy(5) })
    match r
      Nothing -> println("the inner timeout did not fire: hung until the outer one")
      Just((inner, _)) -> println("inner timeout result: " ++ inner.show)
