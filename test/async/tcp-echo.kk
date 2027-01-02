// TCP over loopback: echo, end of stream, scoped listeners, a canceled accept and a refused connection.
import std/async
import std/async/net/tcp
import std/time/duration

// Read until end of stream.
fun read-all( c : tcp ) : <async,exn,div> string
  fun go( acc : list<bytes> )
    val b = c.read
    if b.is-empty then acc.reverse.join.string else go(Cons(b, acc))
  go([])

fun echo-once( l : resource<listener> ) : <async,exn,div> ()
  l.accept fn(c)
    fun go()
      val b = c.read
      if !b.is-empty then { c.write(b); go() }
    go()
    c.shutdown

fun main()
  with l <- tcp-listen("127.0.0.1", 0)
  val port = l.local-port
  println("bound a port: " ++ (port > 0).show)

  // the server echoes one connection while the client writes in three parts and half-closes
  val (_, got) = interleaved({ echo-once(l) }) {
    with c <- tcp-connect("127.0.0.1", port)
    c.write("hello ".bytes)
    c.write("tcp ".bytes)
    c.write("world".bytes)
    c.shutdown
    c.current.read-all
  }
  println("echoed: " ++ got)

  // an accept that times out takes nothing from the backlog: the next accept gets the connection
  val r = timeout(20.milli-seconds){ l.accept fn(_) () }
  println("accept timed out: " ++ r.is-nothing.show)
  val (_, again) = interleaved({ echo-once(l) }) {
    with c <- tcp-connect("127.0.0.1", port)
    c.write("again".bytes)
    c.shutdown
    c.current.read-all
  }
  println("after the timeout: " ++ again)

  // a closed listener refuses connections
  val closed-port = tcp-listen("127.0.0.1", 0) fn(l2) l2.local-port
  val refused = try{ tcp-connect("127.0.0.1", closed-port) fn(_) () }
  println("refused: " ++ refused.is-error.show)
