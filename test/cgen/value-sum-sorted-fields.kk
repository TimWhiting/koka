// A value type alternative whose fields are laid out sorted by size, not in source order, is built and read back field by field.
import std/num/int32

value type step
  Start
  Keys(a : int32, b : int32)
  Narrow(lo : bool, hi : bool, j : int32)

fun show-step(s : step) : string
  match s
    Start -> "Start"
    Keys(a, b) -> "Keys(" ++ a.show ++ "," ++ b.show ++ ")"
    Narrow(lo, hi, j) -> "Narrow(" ++ lo.show ++ "," ++ hi.show ++ "," ++ j.show ++ ")"

fun next(s : step) : step
  match s
    Start -> Keys(1.int32, 2.int32)
    Keys(a, b) -> Narrow(a < b, a > b, a + b)
    Narrow(lo, hi, j) -> if lo && !hi then Narrow(False, True, j + 1.int32) else Start

fun main()
  println([Narrow(True, False, 7.int32), Narrow(False, True, 0.int32)].map(show-step).join(" "))
  println(list(1, 5).foldl([Start], fn(acc, _) match acc { Cons(s, _) -> Cons(s.next, acc); _ -> acc }).reverse.map(show-step).join(" "))
