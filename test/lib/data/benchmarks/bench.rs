// BTreeSet; binary operations through its sorted-merge iterators, collected into a fresh set (bulk-built from sorted input).
use std::collections::BTreeSet;
use std::time::Instant;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
fn hash(i: i64) -> i64 { (i * 7919) % 10000019 }
// The process's CPU time over the same regions as the wall clock, summed over the current case: it counts every thread.
// POSIX fixes CLOCKS_PER_SEC at one million.
extern "C" { fn clock() -> std::os::raw::c_ulong; }
static CPU_NS: AtomicU64 = AtomicU64::new(0);
struct Clock { w: Instant, c: u64 }
fn start() -> Clock { Clock { w: Instant::now(), c: unsafe { clock() } as u64 } }
fn stop(t: &Clock) -> u128 { CPU_NS.fetch_add((unsafe { clock() } as u64 - t.c) * 1000, Relaxed); t.w.elapsed().as_nanos() }
// A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
// `batch` adds to its checksum and returns the nanoseconds it timed; the checksum printed is the first batch's.
fn report(kt: &str, op: &str, n1: i64, n2: i64, reps: i64, mut batch: impl FnMut(&mut i64) -> u128) {
  let (mut total, mut n, mut acc0) = (0u128, 0i64, 0i64);
  CPU_NS.store(0, Relaxed);
  loop {
    let mut acc = 0i64; total += batch(&mut acc);
    if n == 0 { acc0 = acc; }
    n += reps;
    if total >= 200_000_000 { break; }
  }
  println!("rust {} {} {} {} {:.0} ({}) cpu={:.0}", kt, op, n1, n2, total as f64 / n as f64, acc0, CPU_NS.load(Relaxed) as f64 / n as f64);
}
// The operation of a case, parsed once before any clock, so that no timed loop compares strings.
#[cfg(any(consume, life))]
#[derive(Clone, Copy)]
enum Op { Fold, Lookup, Remove, Union, Inter, Diff, Subset }
#[cfg(any(consume, life))]
fn op_of(op: &str) -> Op {
  match op { "fold" => Op::Fold, "lookup" => Op::Lookup, "union" => Op::Union, "inter" => Op::Inter, "diff" => Op::Diff, "subset" => Op::Subset, _ => Op::Remove }
}
// The consuming operations: each takes its sets by value, modifies the first in place, and drops both.
// Inlined into every timed loop: called through closures, LLVM kept BTreeSet's freeing iterator step out of line, which doubled consumed fold.
#[cfg(any(consume, life))]
#[inline(always)]
fn consume_one<K: Ord, M: Fn(i64) -> K, N: Fn(&K) -> i64>(op: Op, n1: i64, mut a: BTreeSet<K>, mk: M, num: N) -> i64 {
  match op {
    Op::Fold => a.into_iter().fold(0i64, |s, x| s + num(&x)) & 1,
    Op::Lookup => (1..=n1).filter(|i| a.contains(&mk(i * 3))).count() as i64,
    _ => { for i in 1..=n1 { a.remove(&mk(i * 3 % n1 + 1)); } a.len() as i64 }
  }
}
#[cfg(any(consume, life))]
#[inline(always)]
fn consume_two<K: Ord>(op: Op, mut a: BTreeSet<K>, mut b: BTreeSet<K>) -> i64 {
  match op {
    Op::Union => { a.append(&mut b); a.len() as i64 }
    Op::Inter => { a.retain(|x| b.contains(x)); a.len() as i64 }
    Op::Diff => { a.retain(|x| !b.contains(x)); a.len() as i64 }
    _ => a.is_subset(&b) as i64,
  }
}
// `mk` and `num` are type parameters, not fn pointers, so that every call to them is static however the timed closures are inlined.
// Inputs are built by inserting one key at a time, in hash order, as in every other column.
// `collect` would sort the keys and bulk-load full nodes: a faster build, and a denser tree than any other column's.
fn build<K: Ord, M: Fn(i64) -> K + Copy>(mk: M, lo: i64, n: i64) -> BTreeSet<K> { let mut s = BTreeSet::new(); for i in lo..lo + n { s.insert(mk(i)); } s }
fn bench<K: Ord + Clone, M: Fn(i64) -> K + Copy, N: Fn(&K) -> i64 + Copy>(kt: &str, mode: &str, mk: M, num: N) {
  assert_eq!(mode, MODE, "this binary was built for mode {:?}", MODE);
  let cases = std::fs::read_to_string("cases.txt").unwrap();
  #[cfg(life)]
  let mut shapes = std::collections::HashSet::new();
  for line in cases.lines() {
    let w: Vec<&str> = line.split_whitespace().collect();
    if w.len() < 4 { continue; }
    let (op, n1, n2, s2) = (w[0], w[1].parse::<i64>().unwrap(), w[2].parse::<i64>().unwrap(), w[3].parse::<i64>().unwrap());
    let reps = std::cmp::max(3, 2000000 / (n1 + n2));
    #[cfg(consume)]
    consumed(kt, op, n1, n2, s2, reps, mk, num);
    #[cfg(life)]
    {
      let single = op == "fold" || op == "lookup" || op == "remove";
      let pair = op == "union" || op == "inter" || op == "diff" || op == "subset";
      let first = (single || pair) && shapes.insert((n1, if single { 0 } else { n2 }));
      life(kt, op, n1, n2, s2, reps, first, mk, num);
    }
    #[cfg(not(any(consume, life)))]
    shared(kt, op, n1, n2, s2, reps, mk, num);
  }
}
// Each mode is a binary of its own (`--cfg consume`, `--cfg life`, or neither for shared inputs), so that the code LLVM generates for one mode's timed loops does not depend on the others'.
// With all modes in one binary, BTreeSet's shared `is_subset` took up to 1.5 times as long and consumed fold twice as long, depending on which other code was present.
#[cfg(consume)]
const MODE: &str = "consume";
#[cfg(life)]
const MODE: &str = "life";
#[cfg(not(any(consume, life)))]
const MODE: &str = "";
#[cfg(not(any(consume, life)))]
fn shared<K: Ord + Clone, M: Fn(i64) -> K + Copy, N: Fn(&K) -> i64 + Copy>(kt: &str, op: &str, n1: i64, n2: i64, s2: i64, reps: i64, mk: M, num: N) {
  let t1 = build(mk, 1, n1); let t2 = build(mk, s2, n2);
  // The operation is chosen once per case, before any clock; `timed_loop` is generic in it, so each operation gets its own loop with the operation inlined.
  match op {
    // The clone is not timed: only the removals are.
    "remove" => report(kt, op, n1, n2, reps, |acc| {
      let mut removed = 0u128;
      for _ in 0..reps { let mut o = t1.clone(); let a = start(); for i in 1..=n1 { o.remove(&mk(i * 3 % n1 + 1)); } removed += stop(&a); *acc += o.len() as i64 }
      removed
    }),
    "fold" => timed_loop(kt, op, n1, n2, reps, || t1.iter().fold(0i64, |s, x| s + num(x)) & 1),
    "build" => timed_loop(kt, op, n1, n2, reps, || { let s: BTreeSet<K> = (1..=n1).map(mk).fold(BTreeSet::new(), |mut s, k| { s.insert(k); s }); s.len() as i64 }),
    "lookup" => timed_loop(kt, op, n1, n2, reps, || (1..=n1).filter(|i| t1.contains(&mk(i * 3))).count() as i64),
    "union" => timed_loop(kt, op, n1, n2, reps, || t1.union(&t2).cloned().collect::<BTreeSet<K>>().len() as i64),
    "inter" => timed_loop(kt, op, n1, n2, reps, || t1.intersection(&t2).cloned().collect::<BTreeSet<K>>().len() as i64),
    "diff" => timed_loop(kt, op, n1, n2, reps, || t1.difference(&t2).cloned().collect::<BTreeSet<K>>().len() as i64),
    _ => timed_loop(kt, op, n1, n2, reps, || t1.is_subset(&t2) as i64),
  }
}
// A shared-input case's timed loop, generic in the operation so that the operation inlines into it.
#[cfg(not(any(consume, life)))]
fn timed_loop(kt: &str, op: &str, n1: i64, n2: i64, reps: i64, mut f: impl FnMut() -> i64) {
  report(kt, op, n1, n2, reps, |acc| { let t0 = start(); for _ in 0..reps { *acc += f(); } stop(&t0) });
}
#[cfg(consume)]
fn consumed<K: Ord + Clone, M: Fn(i64) -> K + Copy, N: Fn(&K) -> i64 + Copy>(kt: &str, op: &str, n1: i64, n2: i64, s2: i64, reps: i64, mk: M, num: N) {
  let o = op_of(op);
  // Fresh inputs for every repetition, built before the clock starts; both sets are dropped inside the timed loop.
  if op == "fold" || op == "lookup" || op == "remove" {
    report(kt, &format!("c-{}", op), n1, n2, reps, |acc| {
      let ins: Vec<BTreeSet<K>> = (0..reps).map(|_| build(mk, 1, n1)).collect();
      let t0 = start();
      for a in ins { *acc += consume_one(o, n1, a, mk, num); }
      stop(&t0)
    });
  } else if op == "union" || op == "inter" || op == "diff" || op == "subset" {
    report(kt, &format!("c-{}", op), n1, n2, reps, |acc| {
      let ins: Vec<(BTreeSet<K>, BTreeSet<K>)> = (0..reps).map(|_| (build(mk, 1, n1), build(mk, s2, n2))).collect();
      let t0 = start();
      for (a, b) in ins { *acc += consume_two(o, a, b); }
      stop(&t0)
    });
  }
}
// Each repetition builds its inputs, consumes them and drops them, all inside the clock; `l-inputs` builds and drops the same inputs alone, for the `first` case with its sizes.
#[cfg(life)]
fn life<K: Ord + Clone, M: Fn(i64) -> K + Copy, N: Fn(&K) -> i64 + Copy>(kt: &str, op: &str, n1: i64, n2: i64, s2: i64, reps: i64, first: bool, mk: M, num: N) {
  let o = op_of(op);
  let single = op == "fold" || op == "lookup" || op == "remove";
  let pair = op == "union" || op == "inter" || op == "diff" || op == "subset";
  let m2 = if single { 0 } else { n2 };
  if (single || pair) && first {
    report(kt, "l-inputs", n1, m2, reps, |acc| {
      let t0 = start();
      for _ in 0..reps {
        let a = build(mk, 1, n1);
        *acc += !a.is_empty() as i64;
        if m2 > 0 { let b = build(mk, s2, n2); *acc += !b.is_empty() as i64; }
      }
      stop(&t0)
    });
  }
  if single { report(kt, &format!("l-{}", op), n1, n2, reps, |acc| { let t0 = start(); for _ in 0..reps { *acc += consume_one(o, n1, build(mk, 1, n1), mk, num); } stop(&t0) }); }
  else if pair { report(kt, &format!("l-{}", op), n1, n2, reps, |acc| { let t0 = start(); for _ in 0..reps { *acc += consume_two(o, build(mk, 1, n1), build(mk, s2, n2)); } stop(&t0) }); }
}
fn main() {
  // The mode is the second argument: none (shared inputs), `consume` or `life`.
  let mode = std::env::args().nth(2).unwrap_or_default();
  let mode = mode.as_str();
  match std::env::args().nth(1).unwrap().as_str() {
    "int" => bench("int", mode, hash, |k| *k),
    "str" => bench("str", mode, |i| format!("key{}", hash(i)), |k| k.chars().count() as i64),
    _ => bench("pair", mode, |i| { let h = hash(i); (h % 1000, h / 1000) }, |k| k.0),
  }
}
