// Inline array fields: a constructor field `g : t[n]` stores up to `n` values in the constructor's own block.
// `t.g` is the array's view, which reads it (`len`, `at-unsafe`, `[i]`) and returns `t` updated (`set`, `insert`, `push`, `remove`, `slice`).
import std/num/int32

type node<a>
  Leaf(tag : string, items : a[4])
  Branch(tag : string, items : a[4], kids : node<a>[5])

fun show-items(t : node<int>) : string
  list(0, t.items.len.int - 1).map(fn(i) t.items.at-unsafe(i.int32).show).join(",")

fun fill(t : node<int>, xs : list<int>) : node<int>
  xs.foldl(t, fn(acc, x) acc.items.push(x))

// only `Branch` has `kids`, so there is no `t.kids`: a pattern gives its view
fun push-kid(t : node<a>, k : node<a>) : node<a>
  match t
    Branch(kids = ks) -> ks.push(k)
    _ -> t

fun nkids(t : node<a>) : int32
  match t
    Branch(kids = ks) -> ks.len
    _ -> 0.int32

fun kid(t : node<a>, i : int32) : exn node<a>
  match t
    Branch(kids = ks) -> ks[i]

fun main()
  val a = Leaf("a").fill([1, 2, 3])
  println(a.tag ++ ": " ++ a.show-items ++ " len " ++ a.items.len.show)
  // updates of a shared value leave the original unchanged
  val b = a.items.set(1.int32, 20).items.insert(0.int32, 0)
  println(a.show-items ++ " / " ++ b.show-items)
  println(b.items.remove(2.int32).show-items ++ " / " ++ b.items.slice(1.int32, 3.int32).show-items ++ " / " ++ b.show-items)
  // a unique value is updated in place, and dropping it drops only the live slots
  println(Leaf("u").fill([5, 6, 7, 8]).items.remove(0.int32).items.push(9).show-items)
  val c = Branch("c").fill([10]).push-kid(a).push-kid(b)
  println(c.nkids.show ++ " kids: " ++ c.kid(0.int32).show-items ++ " | " ++ c.kid(1.int32).show-items)
  println(a.nkids.show)
  match c
    Branch(tag) -> println("branch " ++ tag)
    Leaf(tag) -> println("leaf " ++ tag)
