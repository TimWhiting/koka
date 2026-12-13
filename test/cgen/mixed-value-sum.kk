import std/num/float64

// Both tags must survive boxing through list<a> and the mutual tail calls.
value type sample
  Reading(weight: float64, count: int)
  Missing(total: int)

noinline fun rotate(x: sample): sample
  match x
    Missing(n) -> Reading(2.0, n + 1)
    Reading(w,n) -> Missing(n + w.int)

noinline fun reverse-samples(xs: list<sample>): list<sample>
  xs.reverse

fun even-step(x: sample, n: int): div sample
  if n <= 0 then x else odd-step(n - 1, rotate(x))

fun odd-step(n: int, x: sample): div sample
  if n <= 0 then x else even-step(rotate(x), n - 1)

pub fun main()
  reverse-samples([Reading(3.0,10), Missing(20)]).foreach fn(x)
    match even-step(x,3)
      Reading(w,n) -> println(n + w.int)
      Missing(n) -> println(n)
