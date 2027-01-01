// A continuation captured across an `initially`/`finally` frame is resumed again while its first branch is still inside the frame.
// The frame's "resource" prints each acquisition and release.

effect fork
  ctl fork() : bool      // resumed twice, the second time from inside the first branch
  ctl again() : ()       // the first branch asks for the second resumption while it is still inside the frame

fun main()
  var saved := Nothing
  with handler
    raw ctl fork()
      saved := Just(fn(b) rcontext.resume(b))
      rcontext.resume(True)
    ctl again()
      match saved
        Just(k) -> k(False)
        Nothing -> ()
      resume(())
  with finally
    println("release")
  with initially fn(n)
    println("acquire (initially " ++ n.show ++ ")")
  val b = fork()
  println("branch " ++ b.show ++ " inside the frame")
  if b then again()
  println("branch " ++ b.show ++ " leaves the frame")
