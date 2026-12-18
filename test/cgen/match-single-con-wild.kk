// A match on the only constructor of a type has no test, so a wildcard branch after it is unreachable and gets no `else`.
import std/num/int32

type node
  Node(names : string[4])

fun push-name(t : node, s : string) : node
  match t
    Node(names = ns) -> ns.push(s)
    _ -> t

fun main()
  val t = push-name(Node(), "a" ++ "b")
  val u = t.names.push("c")
  println(u.names.len.show ++ " " ++ u.names.at-unsafe(0.int32))
