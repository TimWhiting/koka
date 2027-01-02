// Task groups: dynamic spawning, nested spawns, the group waiting for all tasks, and failure canceling the rest.
import std/async
import std/time/duration

fun main()
  // the group returns `action`'s result once every task, including tasks spawned by tasks, has finished
  val log : ref<global,list<string>> = ref([])
  fun say( s : string ) : <async,st<global>> ()
    log.update(fn(xs) Cons(s, xs))
  val r = task-group fn(spawn)
    spawn{ wait(30.milli-seconds); say("slow") }
    spawn
      wait(10.milli-seconds)
      say("fast")
      spawn{ wait(5.milli-seconds); say("nested") }
    say("body")
    42
  println("result: " ++ r.show ++ ", finished: " ++ (!log).reverse.show)

  // a task that raises cancels the body and the other tasks; their finalizers run, and the exception is raised
  val r2 = try
    task-group fn(spawn)
      spawn
        with finally { println("sleeper: finalized") }
        wait(1.seconds)
        println("sleeper: woke up")
      spawn{ wait(10.milli-seconds); throw("task failed") }
      wait(1.seconds)
      println("body: woke up")
  println("failure: " ++ (match r2 { Error(e) -> e.message; Ok(_) -> "none" }))

  // a timeout around the group cancels all of its tasks
  val r3 = timeout(20.milli-seconds)
    task-group fn(spawn)
      spawn{ with finally { println("task: finalized") }; wait(1.seconds) }
      "done"
  println("timed out: " ++ r3.is-nothing.show)

  // a timeout around a spawn call does not bound the task
  val r4 = task-group fn(spawn)
    val _ = timeout(5.milli-seconds){ spawn{ wait(20.milli-seconds); println("task outlived the timeout") } }
    "ok"
  println("group: " ++ r4)
