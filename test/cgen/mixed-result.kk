import std/num/float64

value type reading
  Reading(weight: float64, count: int)

// The closure takes a pair and returns a nullable pair with a world token.
noinline fun apply-reading(x: reading, f: reading -> exn reading): exn reading
  f(x)

noinline fun measure(n: int): exn reading
  apply-reading(Reading(2.0,n)) fn(r)
    val Reading(w,m) = r
    if m < 0 then throw("negative") else Reading(w * 3.0,m + 1)

pub fun main()
  [10,-1].foreach fn(n)
    println(try(show,fn() {
      val Reading(w,m) = measure(n)
      (w.int + m).show }))
