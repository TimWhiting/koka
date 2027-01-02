// A unit-typed extern may return any JavaScript value (an assignment returns the assigned value), so matching `()` must not test it.
fun set-it( c : ref<global,int>, x : int ) : <st<global>> ()
  c := x

fun show-match( r : maybe<()> ) : string
  match r
    Just -> "Just"
    Nothing -> "Nothing"

fun main()
  val c = ref(1)
  println(show-match(Just(set-it(c, 0))))
  println(show-match(Just(set-it(c, 1))))
  println(show-match(Just(println("println returns unit"))))
  println(show-match(Nothing))
