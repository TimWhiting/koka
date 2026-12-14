import std/num/float64

value type reading
  Reading(weight: float64, count: int)

type entry
  Entry(scale: float64, first: int, sample: reading, last: int, offset: float64)
  Empty

noinline fun score(e: entry): int
  match e
    Empty -> 0
    Entry(scale,first,sample,last,offset) ->
      val Reading(w,n) = sample
      first - last + n + (scale * w + offset).int

noinline fun reverse-readings(xs: list<reading>): list<reading>
  xs.reverse

pub fun main()
  reverse-readings([Reading(2.0,3),Reading(4.0,5)]).foreach fn(r)
    println(score(Entry(10.0,100,r,7,1.0)))
