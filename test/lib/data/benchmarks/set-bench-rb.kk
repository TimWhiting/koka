// The red-black tree set (rbsets.kk) on the cases of cases.txt, in the shared and the consumed mode.
// Union is split/join with a shortcut for a lone node, and intersection and difference walk one set while narrowing the other (rbsets' `s/union`, `n/intersection` and `n/difference`).
// Removal is the zipper removal of pr-rbtree.kk, on a tree with the same keys.
// Each key type has its own copy of the driver, so that every set operation is called at a concrete key type.
import std/num/int64
import rbsets
import pr = pr-rbtree
import std/os/env
import std/os/file
import std/os/path
import std/time/timer
import std/time/duration

extern import
  c header-file "cpu.h"

// The process's CPU time in nanoseconds, over the same regions as the wall clock.
extern cpu-ns() : ndet int64
  c inline "bench_cpu_ns()"

// `z` with `f` applied to it for each of `lo` to `hi` in turn: a loop, where `list(lo, hi).foldl` would first allocate the list inside the timer.
// The counter is an `int64`, as are the key arithmetic and the counts in the timed loops, so that the harness does machine arithmetic like the other languages' and only the keys are `int`.
fun fold-ints(lo : int64, hi : int64, z : a, f : (a, int64) -> <div|e> a) : <div|e> a
  if lo > hi then z else fold-ints(lo + 1.int64, hi, f(z, lo), f)

fun hash(i : int64) : int64
  (i * 7919.int64) % 10000019.int64

fun mk-int(i : int64) : int
  hash(i).int
fun num-int(k : int) : int64
  k.int64
fun mk-str(i : int64) : string
  "key" ++ hash(i).show
fun num-str(k : string) : int64
  k.count.int64
fun mk-pair(i : int64) : (int, int)
  val h = hash(i)
  ((h % 1000.int64).int, (h / 1000.int64).int)
fun num-pair(k : (int, int)) : int64
  k.fst.int64

// `ofold` is not specialized, so its accumulator is passed boxed: it sums the keys as `int`, which is a box already, through these.
fun inum-int(k : int) : int
  k
fun inum-str(k : string) : int
  k.count
fun inum-pair(k : (int, int)) : int
  k.fst


fun cases() : <fsys,exn> list<(string, int, int, int)>
  read-text-file("cases.txt".path).lines.filter(fn(l) !l.is-empty).flatmap fn(line)
    match line.split(" ").map(fn(w) w.trim)
      [op, a, b, c] -> [(op, a.parse-int.default(0), b.parse-int.default(0), c.parse-int.default(1))]
      _ -> []

// A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
// `batch` returns its checksum and the wall and CPU nanoseconds it timed; the checksum printed is the first batch's.
fun report-batches(kt : string, op : string, n1 : int, n2 : int, reps : int, batch : () -> <ndet,div> (int, int, int)) : <console,ndet,div> ()
  fun go(total : int, cpu : int, n : int, acc0 : maybe<int>) : <ndet,div> (int, int, int, int)
    if total >= 200000000 then (total, cpu, n, acc0.default(0))
    else
      val (acc, ns, cns) = batch()
      go(total + ns, cpu + cns, n + reps, if acc0.is-just then acc0 else Just(acc))
  val (total, cpu, n, acc) = go(0, 0, 0, Nothing)
  println("koka " ++ kt ++ " " ++ op ++ " " ++ n1.show ++ " " ++ n2.show ++ " " ++ (total / n).show ++ " (" ++ acc.show ++ ") cpu=" ++ (cpu / n).show)

fun report(kt : string, op : string, n1 : int, n2 : int, reps : int, f : () -> <ndet,div> int) : <console,ndet,div> ()
  report-batches(kt, op, n1, n2, reps) fn()
    val c0 = cpu-ns()
    val t0 = ticks()
    val acc = fold-ints(1.int64, reps.int64, 0, fn(acc, _) acc + f())
    val d = ticks() - t0
    val c1 = cpu-ns()
    (acc, d.nano-seconds, (c1 - c0).int)

// Each input is matched out of a unique list cell and passed on owned, so the operation receives a unique tree.
fun consume-each(ins : list<a>, acc : int, f : a -> <ndet,div> int) : <ndet,div> int
  match ins
    Cons(a, rest) -> consume-each(rest, acc + f(a), f)
    Nil -> acc

// In the `consume` mode, fresh inputs for every repetition, built by `mk-in` before each batch's clock starts; every input is freed inside the timed loop.
// In the `life` mode, each repetition builds its input, consumes it and frees it, all inside the clock.
fun report-consume-each(mode : string, kt : string, op : string, n1 : int, n2 : int, reps : int, mk-in : () -> <ndet,div> a, f : a -> <ndet,div> int) : <console,ndet,div> ()
  if mode == "life" then
    report-batches(kt, "l-" ++ op, n1, n2, reps) fn()
      val c0 = cpu-ns()
      val t0 = ticks()
      val acc = life-each(reps, 0, mk-in, f)
      val d = ticks() - t0
      val c1 = cpu-ns()
      (acc, d.nano-seconds, (c1 - c0).int)
  else
    report-batches(kt, "c-" ++ op, n1, n2, reps) fn()
      val ins = list(1, reps).map(fn(_) mk-in())
      val c0 = cpu-ns()
      val t0 = ticks()
      val acc = consume-each(ins, 0, f)
      val d = ticks() - t0
      val c1 = cpu-ns()
      (acc, d.nano-seconds, (c1 - c0).int)

fun life-each(r : int, acc : int, mk-in : () -> <ndet,div> a, f : a -> <ndet,div> int) : <ndet,div> int
  if r <= 0 then acc else life-each(r - 1, acc + f(mk-in()), mk-in, f)

// The `life` mode's `l-inputs` row: building the inputs of a case alone, and freeing them, each repetition inside the clock.
// `mk1` and `mk2` build one input each, test it for emptiness and drop it; `n2` is 0 for the operations on one set.
fun report-inputs(kt : string, n1 : int, n2 : int, reps : int, mk1 : () -> <ndet,div> int, mk2 : () -> <ndet,div> int) : <console,ndet,div> ()
  report-batches(kt, "l-inputs", n1, n2, reps) fn()
    val c0 = cpu-ns()
    val t0 = ticks()
    val acc = life-each(reps, 0, fn() (), fn(_) mk1() + (if n2 > 0 then mk2() else 0))
    val d = ticks() - t0
    val c1 = cpu-ns()
    (acc, d.nano-seconds, (c1 - c0).int)

// The input sizes of a case: `n2` is 0 for the operations on one set, and `Nothing` for the others.
fun case-shape(c : (string, int, int, int)) : maybe<(int, int)>
  match c
    (op, n1, n2, _) ->
      if ["fold", "lookup", "remove"].any(fn(o) o == op) then Just((n1, 0))
      elif ["union", "inter", "diff", "subset"].any(fn(o) o == op) then Just((n1, n2))
      else Nothing

// The input sizes of case `i`, when no earlier case has the same, so that each pair of sizes gets one `l-inputs` row.
fun new-shape(cs : list<(string, int, int, int)>, i : int) : maybe<(int, int)>
  match cs.drop(i)
    Cons(c, _) -> match case-shape(c)
      Just((a, b)) -> if cs.take(i).any(fn(d) case-shape(d) == Just((a, b))) then Nothing else Just((a, b))
      Nothing -> Nothing
    Nil -> Nothing

fun bench-int(kt : string, mode : string) : <console,ndet,div,fsys,exn> ()
  fun tbuild(lo : int, n : int)
    fold-ints(lo.int64, (lo + n - 1).int64, Leaf, fn(t, i) cmp/insert(t, mk-int(i), (), Done))
  fun pbuild(n : int)
    fold-ints(1.int64, n.int64, pr/rbtree/empty, fn(t, i) pr/insert-with(t, mk-int(i), (), fn(_, v) v))
  val cs = cases()
  cs.foreach-indexed fn(i, (op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    val m1 = n1.int64
    if mode != "" then
      if mode == "life" then match new-shape(cs, i)
        Just((m1, m2)) -> report-inputs(kt, m1, m2, reps, fn() { val t = tbuild(1, n1); if t.is-leaf then 0 else 1 }, fn() { val t = tbuild(s2, n2); if t.is-leaf then 0 else 1 })
        Nothing -> ()
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        val g : rbsets/rbtree<int,()> -> <ndet,div> int = if v == "fold" then fn(a) a.bfold(0.int64, fn(s, x) s + num-int(x)).int % 2 else fn(a) a.ofold(0, fn(s, x) s + inum-int(x)) % 2
        report-consume-each(mode, kt, v, n1, n2, reps, fn() tbuild(1, n1), g)
      elif op == "lookup" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() tbuild(1, n1)) fn(a)
          fold-ints(1.int64, m1, 0.int64, fn(c, i) if a.member(mk-int(i * 3.int64)) then c + 1.int64 else c).int
      elif op == "remove" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() pbuild(n1)) fn(a)
          if fold-ints(1.int64, m1, a, fn(t, i) pr/remove(t, mk-int(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 0 else 1
      elif ["union", "inter", "diff", "subset"].any(fn(o) o == op) then
        val g : ((rbsets/rbtree<int,()>, rbsets/rbtree<int,()>)) -> <ndet,div> int = match op
          "subset" -> fn(p) { val (a, b) = p; if p/is-subset-of(a, b) then 1 else 0 }
          "union" -> fn(p) { val (a, b) = p; s/union(a, b).bh }
          "inter" -> fn(p) { val (a, b) = p; n/intersection(a, b).bh }
          _ -> fn(p) { val (a, b) = p; n/difference(a, b).bh }
        report-consume-each(mode, kt, op, n1, n2, reps, fn() (tbuild(1, n1), tbuild(s2, n2)), g)
    else
      val t1 = tbuild(1, n1)
      val t2 = tbuild(s2, n2)
      val pt1 = if op == "remove" then pbuild(n1) else pr/rbtree/empty
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        val g : () -> <ndet,div> int = match v
          "build" -> fn() tbuild(1, n1).bh
          "lookup" -> fn() fold-ints(1.int64, m1, 0.int64, fn(c, i) if t1.member(mk-int(i * 3.int64)) then c + 1.int64 else c).int
          "remove" -> fn() if fold-ints(1.int64, m1, pt1, fn(t, i) pr/remove(t, mk-int(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 1 else 0
          "fold" -> fn() t1.bfold(0.int64, fn(s, x) s + num-int(x)).int % 2
          "fold-owned" -> fn() t1.ofold(0, fn(s, x) s + inum-int(x)) % 2
          "union" -> fn() s/union(t1, t2).bh
          "inter" -> fn() n/intersection(t1, t2).bh
          "diff" -> fn() n/difference(t1, t2).bh
          _ -> fn() if p/is-subset-of(t1, t2) then 1 else 0
        report(kt, v, n1, n2, reps, g)


fun bench-str(kt : string, mode : string) : <console,ndet,div,fsys,exn> ()
  fun tbuild(lo : int, n : int)
    fold-ints(lo.int64, (lo + n - 1).int64, Leaf, fn(t, i) cmp/insert(t, mk-str(i), (), Done))
  fun pbuild(n : int)
    fold-ints(1.int64, n.int64, pr/rbtree/empty, fn(t, i) pr/insert-with(t, mk-str(i), (), fn(_, v) v))
  val cs = cases()
  cs.foreach-indexed fn(i, (op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    val m1 = n1.int64
    if mode != "" then
      if mode == "life" then match new-shape(cs, i)
        Just((m1, m2)) -> report-inputs(kt, m1, m2, reps, fn() { val t = tbuild(1, n1); if t.is-leaf then 0 else 1 }, fn() { val t = tbuild(s2, n2); if t.is-leaf then 0 else 1 })
        Nothing -> ()
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        val g : rbsets/rbtree<string,()> -> <ndet,div> int = if v == "fold" then fn(a) a.bfold(0.int64, fn(s, x) s + num-str(x)).int % 2 else fn(a) a.ofold(0, fn(s, x) s + inum-str(x)) % 2
        report-consume-each(mode, kt, v, n1, n2, reps, fn() tbuild(1, n1), g)
      elif op == "lookup" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() tbuild(1, n1)) fn(a)
          fold-ints(1.int64, m1, 0.int64, fn(c, i) if a.member(mk-str(i * 3.int64)) then c + 1.int64 else c).int
      elif op == "remove" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() pbuild(n1)) fn(a)
          if fold-ints(1.int64, m1, a, fn(t, i) pr/remove(t, mk-str(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 0 else 1
      elif ["union", "inter", "diff", "subset"].any(fn(o) o == op) then
        val g : ((rbsets/rbtree<string,()>, rbsets/rbtree<string,()>)) -> <ndet,div> int = match op
          "subset" -> fn(p) { val (a, b) = p; if p/is-subset-of(a, b) then 1 else 0 }
          "union" -> fn(p) { val (a, b) = p; s/union(a, b).bh }
          "inter" -> fn(p) { val (a, b) = p; n/intersection(a, b).bh }
          _ -> fn(p) { val (a, b) = p; n/difference(a, b).bh }
        report-consume-each(mode, kt, op, n1, n2, reps, fn() (tbuild(1, n1), tbuild(s2, n2)), g)
    else
      val t1 = tbuild(1, n1)
      val t2 = tbuild(s2, n2)
      val pt1 = if op == "remove" then pbuild(n1) else pr/rbtree/empty
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        val g : () -> <ndet,div> int = match v
          "build" -> fn() tbuild(1, n1).bh
          "lookup" -> fn() fold-ints(1.int64, m1, 0.int64, fn(c, i) if t1.member(mk-str(i * 3.int64)) then c + 1.int64 else c).int
          "remove" -> fn() if fold-ints(1.int64, m1, pt1, fn(t, i) pr/remove(t, mk-str(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 1 else 0
          "fold" -> fn() t1.bfold(0.int64, fn(s, x) s + num-str(x)).int % 2
          "fold-owned" -> fn() t1.ofold(0, fn(s, x) s + inum-str(x)) % 2
          "union" -> fn() s/union(t1, t2).bh
          "inter" -> fn() n/intersection(t1, t2).bh
          "diff" -> fn() n/difference(t1, t2).bh
          _ -> fn() if p/is-subset-of(t1, t2) then 1 else 0
        report(kt, v, n1, n2, reps, g)


fun bench-pair(kt : string, mode : string) : <console,ndet,div,fsys,exn> ()
  fun tbuild(lo : int, n : int)
    fold-ints(lo.int64, (lo + n - 1).int64, Leaf, fn(t, i) cmp/insert(t, mk-pair(i), (), Done))
  fun pbuild(n : int)
    fold-ints(1.int64, n.int64, pr/rbtree/empty, fn(t, i) pr/insert-with(t, mk-pair(i), (), fn(_, v) v))
  val cs = cases()
  cs.foreach-indexed fn(i, (op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    val m1 = n1.int64
    if mode != "" then
      if mode == "life" then match new-shape(cs, i)
        Just((m1, m2)) -> report-inputs(kt, m1, m2, reps, fn() { val t = tbuild(1, n1); if t.is-leaf then 0 else 1 }, fn() { val t = tbuild(s2, n2); if t.is-leaf then 0 else 1 })
        Nothing -> ()
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        val g : rbsets/rbtree<(int, int),()> -> <ndet,div> int = if v == "fold" then fn(a) a.bfold(0.int64, fn(s, x) s + num-pair(x)).int % 2 else fn(a) a.ofold(0, fn(s, x) s + inum-pair(x)) % 2
        report-consume-each(mode, kt, v, n1, n2, reps, fn() tbuild(1, n1), g)
      elif op == "lookup" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() tbuild(1, n1)) fn(a)
          fold-ints(1.int64, m1, 0.int64, fn(c, i) if a.member(mk-pair(i * 3.int64)) then c + 1.int64 else c).int
      elif op == "remove" then
        report-consume-each(mode, kt, op, n1, n2, reps, fn() pbuild(n1)) fn(a)
          if fold-ints(1.int64, m1, a, fn(t, i) pr/remove(t, mk-pair(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 0 else 1
      elif ["union", "inter", "diff", "subset"].any(fn(o) o == op) then
        val g : ((rbsets/rbtree<(int, int),()>, rbsets/rbtree<(int, int),()>)) -> <ndet,div> int = match op
          "subset" -> fn(p) { val (a, b) = p; if p/is-subset-of(a, b) then 1 else 0 }
          "union" -> fn(p) { val (a, b) = p; s/union(a, b).bh }
          "inter" -> fn(p) { val (a, b) = p; n/intersection(a, b).bh }
          _ -> fn(p) { val (a, b) = p; n/difference(a, b).bh }
        report-consume-each(mode, kt, op, n1, n2, reps, fn() (tbuild(1, n1), tbuild(s2, n2)), g)
    else
      val t1 = tbuild(1, n1)
      val t2 = tbuild(s2, n2)
      val pt1 = if op == "remove" then pbuild(n1) else pr/rbtree/empty
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        val g : () -> <ndet,div> int = match v
          "build" -> fn() tbuild(1, n1).bh
          "lookup" -> fn() fold-ints(1.int64, m1, 0.int64, fn(c, i) if t1.member(mk-pair(i * 3.int64)) then c + 1.int64 else c).int
          "remove" -> fn() if fold-ints(1.int64, m1, pt1, fn(t, i) pr/remove(t, mk-pair(i * 3.int64 % m1 + 1.int64))).pr/rbtree/is-empty then 1 else 0
          "fold" -> fn() t1.bfold(0.int64, fn(s, x) s + num-pair(x)).int % 2
          "fold-owned" -> fn() t1.ofold(0, fn(s, x) s + inum-pair(x)) % 2
          "union" -> fn() s/union(t1, t2).bh
          "inter" -> fn() n/intersection(t1, t2).bh
          "diff" -> fn() n/difference(t1, t2).bh
          _ -> fn() if p/is-subset-of(t1, t2) then 1 else 0
        report(kt, v, n1, n2, reps, g)


fun main()
  match get-args()
    ["int"] -> bench-int("int", "")
    ["int", m] -> bench-int("int", m)
    ["str"] -> bench-str("str", "")
    ["str", m] -> bench-str("str", m)
    ["pair", m] -> bench-pair("pair", m)
    _ -> bench-pair("pair", "")
