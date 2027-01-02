// `live-reentry.kk` with `with-resource` in place of `initially`/`finally`.
import std/async

effect fork
  ctl fork() : bool
  ctl again() : ()

fun main()
  var saved := Nothing
  val acq = ref(0)
  with handler
    raw ctl fork()
      saved := Just(fn(b) rcontext.resume(b))
      rcontext.resume(True)
    ctl again()
      match saved
        Just(k) -> k(False)
        Nothing -> ()
      resume(())
  with-resource({ acq := !acq + 1; println("acquire " ++ (!acq).show); !acq }, fn(h) println("release " ++ h.show)) fn(r)
    val b = fork()
    println("branch " ++ b.show ++ " inside, holding " ++ r.current.show)
    if b then again()
    println("branch " ++ b.show ++ " leaves")
