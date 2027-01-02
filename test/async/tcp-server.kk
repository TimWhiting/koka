// A TCP server with a task per connection: concurrent clients are served concurrently, and the server stops after a fixed number of connections.
import std/async
import std/async/net/tcp
import std/time/duration
import std/time/timer

fun read-all( c : tcp ) : <async,exn,div> string
  fun go( acc : list<bytes> )
    val b = c.read
    if b.is-empty then acc.reverse.join.string else go(Cons(b, acc))
  go([])

// Serve `n` connections, each in its own task: reply with the request upper-cased, after a delay.
fun serve( l : resource<listener>, n : int ) : <async,exn,div> ()
  task-group fn(spawn)
    list(1, n).foreach fn(_)
      val c = l.accept
      spawn
        with finally { c.close }
        val req = c.read-all
        wait(20.milli-seconds)
        c.write(req.to-upper.bytes)
        c.shutdown

fun client( port : int, i : int ) : <async,exn,div> string
  with c <- tcp-connect("127.0.0.1", port)
  c.write(("client " ++ i.show).bytes)
  c.shutdown
  c.current.read-all

fun main()
  val n = 50
  with l <- tcp-listen("127.0.0.1", 0)
  val port = l.local-port
  val (took, (_, replies)) = elapsed{ interleaved({ serve(l, n) }) { list(1, n).map(fn(i) fn() client(port, i)).interleaved } }
  println("replies: " ++ replies.length.show ++ ", all correct: " ++ replies.map-indexed(fn(i, r) r == "CLIENT " ++ (i + 1).show).all(id).show)
  // each reply waits 20ms, so serving the 50 connections one at a time would take at least 1s
  println("served concurrently: " ++ (took < 500.milli-seconds).show)
