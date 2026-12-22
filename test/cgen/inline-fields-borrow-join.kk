// Two slot reads out of a borrowed node stay borrowed across a join whose argument is a child or the node itself.
// The keys are tuples, so each read is unboxed, and their fields are borrowed from the node.
import std/num/int32

type tr<k>
  Leaf(keys : k[4])
  Node(keys : k[4], kids : tr<k>[5])

fun push-kid(t : tr<k>, c : tr<k>) : tr<k>
  match t
    Node(kids = ks) -> ks.push(c)
    _ -> t

fun kid-or-self(^t : tr<k>, i : int32) : tr<k>
  match t
    Node(kids = ks) -> ks.at-unsafe(i)
    _ -> t

fun go(^s : tr<(int, int)>, ^lo : (int, int), ^hi : (int, int), n : int32) : div int
  if n <= 0.int32 then lo.fst * 10 + hi.snd else
    val l = s.keys.at-unsafe(0.int32)
    val h = s.keys.at-unsafe(if n > 1.int32 then 1.int32 else 0.int32)
    go(s.kid-or-self(0.int32), l, h, n - 1.int32) + go(s, lo, hi, n - 1.int32)

// polymorphic and not inlined: an empty slot instantiated at a value type is unboxed from a null box
noinline fun mk(a : k, b : k, c : k, d : k) : tr<k>
  val leaf = Leaf().keys.push(a).keys.push(b)
  Node().keys.push(c).keys.push(d).push-kid(leaf).push-kid(leaf)

fun main()
  val t = mk((1, 2), (3, 4), (5, 6), (7, 8))
  println(go(t, (0, 0), (0, 0), 1.int32))
  println(go(t, (0, 0), (0, 0), 2.int32))
  println(go(t, (9, 9), (9, 9), 3.int32))
