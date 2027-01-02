// A write larger than the socket buffer: the socket takes part of it at once and the rest is queued, and a write issued after it still arrives after it.
import std/async
import std/async/net/tcp

fun read-all( c : tcp ) : <async,exn,div> string
  fun go( acc : list<bytes> )
    val b = c.read
    if b.is-empty then acc.reverse.join.string else go(Cons(b, acc))
  go([])

// Numbered lines, so a lost, repeated or reordered piece shows as a line out of sequence.
fun lines( n : int ) : string
  list(1, n).map(fn(i) "line " ++ i.show.pad-left(7, '0') ++ "\n").join

fun in-sequence( s : string, n : int ) : bool
  val ls = s.split("\n")
  ls.length == n + 2 && ls.take(n) == list(1, n).map(fn(i) "line " ++ i.show.pad-left(7, '0')) && ls[n] == Just("tail")

fun main()
  val n = 700000   // 9.1 MB, far over the socket buffer
  val big = lines(n).bytes
  with l <- tcp-listen("127.0.0.1", 0)
  val port = l.local-port
  val (got, _) = interleaved({ l.accept fn(c) c.read-all }) {
    with c <- tcp-connect("127.0.0.1", port)
    c.write(big)
    c.write("tail\n".bytes)
    c.shutdown
  }
  println("bytes: " ++ (got.count == big.length + 5).show)
  println("in sequence: " ++ in-sequence(got, n).show)
