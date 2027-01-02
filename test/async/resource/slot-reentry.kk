// A multi-shot handler outside `with-slot` resumes the continuation inside it twice: the slot is given back once per branch, and the second branch takes a new one.
import std/async
import std/async/thread
import std/time/duration

effect amb
  ctl flip() : bool

fun branches( sem : xsemaphore ) : <async,ioc> ()
  with handler
    ctl flip()
      resume(True)
      resume(False)
  sem.with-slot
    val b = flip()
    println("branch " ++ b.show ++ " inside")

// Count the slots that can be taken without waiting.
fun free( sem : xsemaphore, n : int ) : <async,ioc> int
  val r = timeout(20.milli-seconds){ sem.acquire }
  match r
    Just -> free(sem, n + 1)
    Nothing -> n

fun main()
  val sem = xsemaphore(1)
  branches(sem)
  println("free slots of a 1-slot semaphore afterwards: " ++ free(sem, 0).show)
