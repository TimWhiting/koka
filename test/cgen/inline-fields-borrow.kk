// Slot reads keep their values however the owner is used afterwards: the owner dies first, is updated while shared or unique, or is read twice in one scope.
import std/num/int32

type node
  Node(names : string[4], kids : node[3])

fun mk(xs : list<string>) : node
  xs.foldl(Node(), fn(n, x) n.names.push(x))

// the owner's last use is the read: the slot outlives it
fun first-of(xs : list<string>) : string
  val n = mk(xs)
  val s = n.names.at-unsafe(0.int32)
  s ++ "!"

// the owner is updated after the read, in place when unique
fun read-then-set(n : node) : (string, node)
  val s = n.names.at-unsafe(1.int32)
  val n2 = n.names.set(1.int32, "new")
  (s, n2)

// two reads of the same node in one scope, one passed to an owned call
fun two-reads(^n : node) : string
  val a = n.names.at-unsafe(0.int32)
  val b = n.names.at-unsafe(2.int32)
  a ++ "+" ++ b ++ "+" ++ n.names.at-unsafe(0.int32)

fun main()
  println(first-of(["a" ++ "1", "b", "c"]))
  val n = mk(["x" ++ "0", "y" ++ "1", "z" ++ "2"])
  val (s1, n1) = read-then-set(n)
  val (s2, n2) = read-then-set(mk(["p", "q" ++ "!", "r"]))
  println(s1 ++ " " ++ n.names.at-unsafe(1.int32) ++ " " ++ n1.names.at-unsafe(1.int32))
  println(s2 ++ " " ++ n2.names.at-unsafe(1.int32))
  println(two-reads(n))
