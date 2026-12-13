// Enter the worker through both wrappers. The first takes a raw float
// before a pointer, the second takes two pointers and has no raw payload.
import std/num/float64

noinline fun step(x: float64, xs: list<int>): div int
  match xs
    Nil -> if x > 1.0 then 1 else 0
    Cons(y,ys) -> next(ys, if x > 1.0 then y else 0)

noinline fun next(xs: list<int>, n: int): div int
  match xs
    Nil -> n
    Cons(y,ys) -> step(if y > n then 1.5 else 0.5, ys)

pub fun main()
  println(step(1.5, [7]))
  println(step(0.5, [7]))
  println(next([3], 2))
  println(next([3], 4))
