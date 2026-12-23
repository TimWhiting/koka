// Two polymorphic functions that call each other in tail position share a worker, which renames the type parameters of one to the other's.
// Each reads inline-array slots, whose types must be renamed with the rest of the body.
import std/num/int32

type node<k>
  Node(keys : k[4])

fun walk(a : node<k>, i : int32, b : node<k>, j : int32, ^?cmp : (k,k) -> order) : div int
  if i >= a.keys.len then 1
  elif j >= b.keys.len then 0
  else match cmp(a.keys.at-unsafe(i), b.keys.at-unsafe(j))
    Lt -> 0
    Eq -> step(a, i + 1.int32, b, j + 1.int32)
    Gt -> step(a, i, b, j + 1.int32)

fun step(a : node<k>, i : int32, b : node<k>, j : int32, ^?cmp : (k,k) -> order) : div int
  if j < b.keys.len && cmp(a.keys.at-unsafe(0.int32), b.keys.at-unsafe(j)) == Gt then walk(a, i, b, j)
  else walk(a, i, b, j)

noinline fun mk(xs : list<k>) : node<k>
  xs.foldl(Node(), fn(n, x) n.keys.push(x))

fun main()
  println(walk(mk([1, 3]), 0.int32, mk([1, 2, 3, 4]), 0.int32))
  println(walk(mk([1, 5]), 0.int32, mk([1, 2, 3, 4]), 0.int32))
