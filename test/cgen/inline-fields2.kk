// Inline array fields of a type from another module: its constructor, view and patterns go through the interface.
import inline-fields2-lib
import std/num/int32

fun main()
  val s = Stack("s").push-all(["a", "b"])
  val t = s.items.push("c").items.set(0.int32, "z")
  println(s.items.len.show ++ " " ++ t.items.len.show ++ " " ++ t.items.at-unsafe(0.int32) ++ t.items.at-unsafe(1.int32) ++ t.items.at-unsafe(2.int32) ++ " " ++ s.items.at-unsafe(0.int32))
  match t
    Stack(name, [_, y, ..]) -> println(name ++ " " ++ t.items.slice(1.int32, 3.int32).items.at-unsafe(0.int32) ++ " " ++ y)
