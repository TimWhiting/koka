// Branches enter one `with-resource` scope concurrently while its acquisition or its release is still awaiting.
import std/async
import std/time/duration

effect amb
  ctl flip() : bool

fun acquire( n : ref<global,int>, name : string ) : <async,console,st<global>> int
  n := !n + 1
  val i = !n
  println(name ++ ": acquire " ++ i.show ++ " start")
  wait(10.milli-seconds)
  println(name ++ ": acquire " ++ i.show ++ " done")
  i

fun release( name : string, h : int ) : <async,console> ()
  println(name ++ ": release " ++ h.show ++ " start")
  wait(10.milli-seconds)
  println(name ++ ": release " ++ h.show ++ " done")

// Two forks enter after the release, while the first fork's re-acquisition awaits: they must share one acquisition.
fun during-acquire() : <async,console,st<global>> ()
  val n = ref(0)
  with handler
    ctl flip()
      resume(True)
      interleaved({ resume(False) }, { resume(False) })
      ()
  with-resource({ acquire(n, "acquiring") }, fn(h) release("acquiring", h)) fn(r)
    val b = flip()
    wait(1.milli-seconds)
    println("acquiring: branch " ++ b.show ++ " uses " ++ r.current.show)

// A fork enters while the owner's release awaits: it must wait for the release, then acquire again.
fun during-release() : <async,console,st<global>> ()
  val n = ref(0)
  with handler
    ctl flip()
      interleaved({ resume(True) }, { wait(5.milli-seconds); resume(False) })
      ()
  with-resource({ acquire(n, "releasing") }, fn(h) release("releasing", h)) fn(r)
    val b = flip()
    println("releasing: branch " ++ b.show ++ " uses " ++ r.current.show)

fun main()
  during-acquire()
  during-release()
