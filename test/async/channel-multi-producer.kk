// A bounded channel with two producer threads: each producer's values arrive in order, and none is lost or duplicated.
import std/async
import std/async/thread

fun producer( ch : channel<(int,int)>, id : int, n : int ) : <async,ioc> ()
  with handle/try fn(err) println("producer " ++ id.show ++ ": " ++ err.show)
  list(1, n).foreach fn(i)
    ch.emit((id, i))

fun main()
  with ch <- with-channel(bound = 16, batch = 8)
  spawn-thread(fn() producer(ch, 1, 1000))
  spawn-thread(fn() producer(ch, 2, 1000))
  val got = list(1, 2000).map(fn(_) ch.receive.default((0, 0)))
  val one = got.filter(fn(x) x.fst == 1).map(fn(x) x.snd)
  val two = got.filter(fn(x) x.fst == 2).map(fn(x) x.snd)
  println("p1 in order: " ++ (one == list(1, 1000)).show ++
          ", p2 in order: " ++ (two == list(1, 1000)).show)
