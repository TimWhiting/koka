// The inline B-tree set (ibtree.kk) on the cases of cases.txt, in the shared and the consumed mode.
// The keys are `int`, `string` or `(int, int)`; the `i64` and `i32` modes use the `int` keys as machine integers and report them as `int` rows.
// Each key type has its own copy of the driver, so that every set operation is called at a concrete key type.
import std/num/int64
import std/num/int32
import ibtree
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

fun hash(i : int) : int
  (i * 7919) % 10000019

fun mk-int(i : int) : int
  hash(i)
fun num-int(k : int) : int
  k

// The same keys as `mk-int`, as machine integers.
fun mk-i64(i : int) : int64
  hash(i).int64
fun num-i64(k : int64) : int
  k.int
fun mk-i32(i : int) : int32
  hash(i).int32
fun num-i32(k : int32) : int
  k.int
fun mk-str(i : int) : string
  "key" ++ hash(i).show
fun num-str(k : string) : int
  k.count
fun mk-pair(i : int) : (int, int)
  val h = hash(i)
  (h % 1000, h / 1000)
fun num-pair(k : (int, int)) : int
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
    var acc := 0
    val c0 = cpu-ns()
    val (d, _) = elapsed
      for(1, reps) fn(_)
        acc := acc + f()
    val c1 = cpu-ns()
    (acc, d.nano-seconds, (c1 - c0).int)

// Each input is matched out of a unique list cell and passed on owned, so the operation receives a unique tree.
fun consume-each(ins : list<a>, acc : int, f : a -> <ndet,div> int) : <ndet,div> int
  match ins
    Cons(a, rest) -> consume-each(rest, acc + f(a), f)
    Nil -> acc

// Fresh inputs for every repetition, built by `mk-ins` before each batch's clock starts; every input is freed inside the timed loop.
fun report-consume-each(kt : string, op : string, n1 : int, n2 : int, reps : int, mk-ins : () -> <ndet,div> list<a>, f : a -> <ndet,div> int) : <console,ndet,div> ()
  report-batches(kt, "c-" ++ op, n1, n2, reps) fn()
    val ins = mk-ins()
    val c0 = cpu-ns()
    val t0 = ticks()
    val acc = consume-each(ins, 0, f)
    val d = ticks() - t0
    val c1 = cpu-ns()
    (acc, d.nano-seconds, (c1 - c0).int)


fun bench-int(kt : string, consume : bool) : <console,ndet,div,fsys,exn> ()
  fun bbuild(lo : int, n : int)
    list(lo, lo + n - 1).foldl(bt-empty(), fn(t, i) ibtree/insert(t, mk-int(i)))
  cases().foreach fn((op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    if consume then
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        report-consume-each(kt, v, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if v == "fold" then a.bfold(0, fn(s, x) s + num-int(x)) % 2 else a.ofold(0, fn(s, x) s + num-int(x)) % 2
      elif op == "lookup" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          list(1, n1).foldl(0, fn(c, i) if a.member(mk-int(i * 3)) then c + 1 else c)
      elif op == "remove" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if list(1, n1).foldl(a, fn(t, i) ibtree/remove(t, mk-int(i * 3 % n1 + 1))).ibtree/is-empty then 0 else 1
      elif ["union", "inter", "diff"].any(fn(o) o == op) then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) (bbuild(1, n1), bbuild(s2, n2)))) fn(p)
          match p
            (a, b) ->
              val r = match op
                "union" -> ibtree/union(a, b)
                "inter" -> ibtree/intersection(a, b)
                _ -> ibtree/difference(a, b)
              if r.ibtree/is-empty then 0 else 1
    else
      val t1 = bbuild(1, n1)
      val t2 = bbuild(s2, n2)
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        report(kt, v, n1, n2, reps) fn()
          match v
            "build" -> if bbuild(1, n1).ibtree/is-empty then 0 else 1
            "lookup" -> list(1, n1).foldl(0, fn(c, i) if t1.member(mk-int(i * 3)) then c + 1 else c)
            "remove" -> if list(1, n1).foldl(t1, fn(t, i) ibtree/remove(t, mk-int(i * 3 % n1 + 1))).ibtree/is-empty then 1 else 0
            "fold" -> t1.bfold(0, fn(s, x) s + num-int(x)) % 2
            "fold-owned" -> t1.ofold(0, fn(s, x) s + num-int(x)) % 2
            "union" -> if ibtree/union(t1, t2).ibtree/is-empty then 0 else 1
            "inter" -> if ibtree/intersection(t1, t2).ibtree/is-empty then 0 else 1
            "diff" -> if ibtree/difference(t1, t2).ibtree/is-empty then 0 else 1
            _ -> if ibtree/is-subset-of(t1, t2) then 1 else 0


fun bench-i64(kt : string, consume : bool) : <console,ndet,div,fsys,exn> ()
  fun bbuild(lo : int, n : int)
    list(lo, lo + n - 1).foldl(bt-empty(), fn(t, i) ibtree/insert(t, mk-i64(i)))
  cases().foreach fn((op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    if consume then
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        report-consume-each(kt, v, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if v == "fold" then a.bfold(0, fn(s, x) s + num-i64(x)) % 2 else a.ofold(0, fn(s, x) s + num-i64(x)) % 2
      elif op == "lookup" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          list(1, n1).foldl(0, fn(c, i) if a.member(mk-i64(i * 3)) then c + 1 else c)
      elif op == "remove" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if list(1, n1).foldl(a, fn(t, i) ibtree/remove(t, mk-i64(i * 3 % n1 + 1))).ibtree/is-empty then 0 else 1
      elif ["union", "inter", "diff"].any(fn(o) o == op) then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) (bbuild(1, n1), bbuild(s2, n2)))) fn(p)
          match p
            (a, b) ->
              val r = match op
                "union" -> ibtree/union(a, b)
                "inter" -> ibtree/intersection(a, b)
                _ -> ibtree/difference(a, b)
              if r.ibtree/is-empty then 0 else 1
    else
      val t1 = bbuild(1, n1)
      val t2 = bbuild(s2, n2)
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        report(kt, v, n1, n2, reps) fn()
          match v
            "build" -> if bbuild(1, n1).ibtree/is-empty then 0 else 1
            "lookup" -> list(1, n1).foldl(0, fn(c, i) if t1.member(mk-i64(i * 3)) then c + 1 else c)
            "remove" -> if list(1, n1).foldl(t1, fn(t, i) ibtree/remove(t, mk-i64(i * 3 % n1 + 1))).ibtree/is-empty then 1 else 0
            "fold" -> t1.bfold(0, fn(s, x) s + num-i64(x)) % 2
            "fold-owned" -> t1.ofold(0, fn(s, x) s + num-i64(x)) % 2
            "union" -> if ibtree/union(t1, t2).ibtree/is-empty then 0 else 1
            "inter" -> if ibtree/intersection(t1, t2).ibtree/is-empty then 0 else 1
            "diff" -> if ibtree/difference(t1, t2).ibtree/is-empty then 0 else 1
            _ -> if ibtree/is-subset-of(t1, t2) then 1 else 0


fun bench-i32(kt : string, consume : bool) : <console,ndet,div,fsys,exn> ()
  fun bbuild(lo : int, n : int)
    list(lo, lo + n - 1).foldl(bt-empty(), fn(t, i) ibtree/insert(t, mk-i32(i)))
  cases().foreach fn((op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    if consume then
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        report-consume-each(kt, v, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if v == "fold" then a.bfold(0, fn(s, x) s + num-i32(x)) % 2 else a.ofold(0, fn(s, x) s + num-i32(x)) % 2
      elif op == "lookup" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          list(1, n1).foldl(0, fn(c, i) if a.member(mk-i32(i * 3)) then c + 1 else c)
      elif op == "remove" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if list(1, n1).foldl(a, fn(t, i) ibtree/remove(t, mk-i32(i * 3 % n1 + 1))).ibtree/is-empty then 0 else 1
      elif ["union", "inter", "diff"].any(fn(o) o == op) then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) (bbuild(1, n1), bbuild(s2, n2)))) fn(p)
          match p
            (a, b) ->
              val r = match op
                "union" -> ibtree/union(a, b)
                "inter" -> ibtree/intersection(a, b)
                _ -> ibtree/difference(a, b)
              if r.ibtree/is-empty then 0 else 1
    else
      val t1 = bbuild(1, n1)
      val t2 = bbuild(s2, n2)
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        report(kt, v, n1, n2, reps) fn()
          match v
            "build" -> if bbuild(1, n1).ibtree/is-empty then 0 else 1
            "lookup" -> list(1, n1).foldl(0, fn(c, i) if t1.member(mk-i32(i * 3)) then c + 1 else c)
            "remove" -> if list(1, n1).foldl(t1, fn(t, i) ibtree/remove(t, mk-i32(i * 3 % n1 + 1))).ibtree/is-empty then 1 else 0
            "fold" -> t1.bfold(0, fn(s, x) s + num-i32(x)) % 2
            "fold-owned" -> t1.ofold(0, fn(s, x) s + num-i32(x)) % 2
            "union" -> if ibtree/union(t1, t2).ibtree/is-empty then 0 else 1
            "inter" -> if ibtree/intersection(t1, t2).ibtree/is-empty then 0 else 1
            "diff" -> if ibtree/difference(t1, t2).ibtree/is-empty then 0 else 1
            _ -> if ibtree/is-subset-of(t1, t2) then 1 else 0


fun bench-str(kt : string, consume : bool) : <console,ndet,div,fsys,exn> ()
  fun bbuild(lo : int, n : int)
    list(lo, lo + n - 1).foldl(bt-empty(), fn(t, i) ibtree/insert(t, mk-str(i)))
  cases().foreach fn((op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    if consume then
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        report-consume-each(kt, v, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if v == "fold" then a.bfold(0, fn(s, x) s + num-str(x)) % 2 else a.ofold(0, fn(s, x) s + num-str(x)) % 2
      elif op == "lookup" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          list(1, n1).foldl(0, fn(c, i) if a.member(mk-str(i * 3)) then c + 1 else c)
      elif op == "remove" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if list(1, n1).foldl(a, fn(t, i) ibtree/remove(t, mk-str(i * 3 % n1 + 1))).ibtree/is-empty then 0 else 1
      elif ["union", "inter", "diff"].any(fn(o) o == op) then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) (bbuild(1, n1), bbuild(s2, n2)))) fn(p)
          match p
            (a, b) ->
              val r = match op
                "union" -> ibtree/union(a, b)
                "inter" -> ibtree/intersection(a, b)
                _ -> ibtree/difference(a, b)
              if r.ibtree/is-empty then 0 else 1
    else
      val t1 = bbuild(1, n1)
      val t2 = bbuild(s2, n2)
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        report(kt, v, n1, n2, reps) fn()
          match v
            "build" -> if bbuild(1, n1).ibtree/is-empty then 0 else 1
            "lookup" -> list(1, n1).foldl(0, fn(c, i) if t1.member(mk-str(i * 3)) then c + 1 else c)
            "remove" -> if list(1, n1).foldl(t1, fn(t, i) ibtree/remove(t, mk-str(i * 3 % n1 + 1))).ibtree/is-empty then 1 else 0
            "fold" -> t1.bfold(0, fn(s, x) s + num-str(x)) % 2
            "fold-owned" -> t1.ofold(0, fn(s, x) s + num-str(x)) % 2
            "union" -> if ibtree/union(t1, t2).ibtree/is-empty then 0 else 1
            "inter" -> if ibtree/intersection(t1, t2).ibtree/is-empty then 0 else 1
            "diff" -> if ibtree/difference(t1, t2).ibtree/is-empty then 0 else 1
            _ -> if ibtree/is-subset-of(t1, t2) then 1 else 0


fun bench-pair(kt : string, consume : bool) : <console,ndet,div,fsys,exn> ()
  fun bbuild(lo : int, n : int)
    list(lo, lo + n - 1).foldl(bt-empty(), fn(t, i) ibtree/insert(t, mk-pair(i)))
  cases().foreach fn((op, n1, n2, s2))
    val reps = max(3, 2000000 / (n1 + n2))
    if consume then
      if op == "fold" then ["fold", "fold-owned"].foreach fn(v)
        report-consume-each(kt, v, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if v == "fold" then a.bfold(0, fn(s, x) s + num-pair(x)) % 2 else a.ofold(0, fn(s, x) s + num-pair(x)) % 2
      elif op == "lookup" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          list(1, n1).foldl(0, fn(c, i) if a.member(mk-pair(i * 3)) then c + 1 else c)
      elif op == "remove" then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) bbuild(1, n1))) fn(a)
          if list(1, n1).foldl(a, fn(t, i) ibtree/remove(t, mk-pair(i * 3 % n1 + 1))).ibtree/is-empty then 0 else 1
      elif ["union", "inter", "diff"].any(fn(o) o == op) then
        report-consume-each(kt, op, n1, n2, reps, fn() list(1, reps).map(fn(_) (bbuild(1, n1), bbuild(s2, n2)))) fn(p)
          match p
            (a, b) ->
              val r = match op
                "union" -> ibtree/union(a, b)
                "inter" -> ibtree/intersection(a, b)
                _ -> ibtree/difference(a, b)
              if r.ibtree/is-empty then 0 else 1
    else
      val t1 = bbuild(1, n1)
      val t2 = bbuild(s2, n2)
      val vs = if op == "fold" then ["fold", "fold-owned"] else [op]
      vs.foreach fn(v)
        report(kt, v, n1, n2, reps) fn()
          match v
            "build" -> if bbuild(1, n1).ibtree/is-empty then 0 else 1
            "lookup" -> list(1, n1).foldl(0, fn(c, i) if t1.member(mk-pair(i * 3)) then c + 1 else c)
            "remove" -> if list(1, n1).foldl(t1, fn(t, i) ibtree/remove(t, mk-pair(i * 3 % n1 + 1))).ibtree/is-empty then 1 else 0
            "fold" -> t1.bfold(0, fn(s, x) s + num-pair(x)) % 2
            "fold-owned" -> t1.ofold(0, fn(s, x) s + num-pair(x)) % 2
            "union" -> if ibtree/union(t1, t2).ibtree/is-empty then 0 else 1
            "inter" -> if ibtree/intersection(t1, t2).ibtree/is-empty then 0 else 1
            "diff" -> if ibtree/difference(t1, t2).ibtree/is-empty then 0 else 1
            _ -> if ibtree/is-subset-of(t1, t2) then 1 else 0


fun main()
  match get-args()
    ["int"] -> bench-int("int", False)
    ["int", "consume"] -> bench-int("int", True)
    ["i64"] -> bench-i64("int", False)
    ["i64", "consume"] -> bench-i64("int", True)
    ["i32"] -> bench-i32("int", False)
    ["i32", "consume"] -> bench-i32("int", True)
    ["str"] -> bench-str("str", False)
    ["str", "consume"] -> bench-str("str", True)
    ["pair", "consume"] -> bench-pair("pair", True)
    _ -> bench-pair("pair", False)
