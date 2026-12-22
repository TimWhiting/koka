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
// `mk` and `num` are type parameters, not fn pointers, so that every call to them is static however the timed closures are inlined.
fn bench<K: Ord + Clone, M: Fn(i64) -> K + Copy, N: Fn(&K) -> i64 + Copy>(kt: &str, consume: bool, mk: M, num: N) {
  let build = |lo: i64, n: i64| -> BTreeSet<K> { (lo..lo + n).map(mk).collect() };
  let cases = std::fs::read_to_string("cases.txt").unwrap();
  for line in cases.lines() {
    let w: Vec<&str> = line.split_whitespace().collect();
    if w.len() < 4 { continue; }
    let (op, n1, n2, s2) = (w[0], w[1].parse::<i64>().unwrap(), w[2].parse::<i64>().unwrap(), w[3].parse::<i64>().unwrap());
    let reps = std::cmp::max(3, 2000000 / (n1 + n2));
    if consume {
      // Fresh inputs for every repetition; each operation modifies its first set in place and both sets are dropped inside the timed loop.
      if op == "fold" || op == "lookup" || op == "remove" {
        report(kt, &format!("c-{}", op), n1, n2, reps, |acc| {
          let ins: Vec<BTreeSet<K>> = (0..reps).map(|_| build(1, n1)).collect();
          let t0 = start();
          for mut a in ins {
            *acc += match op {
              "fold" => a.into_iter().fold(0i64, |s, x| s + num(&x)) & 1,
              "lookup" => (1..=n1).filter(|i| a.contains(&mk(i * 3))).count() as i64,
              _ => { for i in 1..=n1 { a.remove(&mk(i * 3 % n1 + 1)); } a.len() as i64 }
            };
          }
          stop(&t0)
        });
        continue;
      }
      if op != "union" && op != "inter" && op != "diff" { continue; }
      report(kt, &format!("c-{}", op), n1, n2, reps, |acc| {
        let ins: Vec<(BTreeSet<K>, BTreeSet<K>)> = (0..reps).map(|_| (build(1, n1), build(s2, n2))).collect();
        let t0 = start();
        for (mut a, mut b) in ins {
          match op {
            "union" => a.append(&mut b),
            "inter" => a.retain(|x| b.contains(x)),
            _ => a.retain(|x| !b.contains(x)),
          }
          *acc += a.len() as i64;
        }
        stop(&t0)
      });
      continue;
    }
    let t1 = build(1, n1); let t2 = build(s2, n2);
    report(kt, op, n1, n2, reps, |acc| {
      let mut removed = 0u128;
      let t0 = start();
      for _ in 0..reps {
        *acc += match op {
          // The clone is not timed: only the removals are.
          "remove" => { let mut o = t1.clone(); let a = start(); for i in 1..=n1 { o.remove(&mk(i * 3 % n1 + 1)); } removed += stop(&a); o.len() as i64 }
          "fold" => t1.iter().fold(0i64, |s, x| s + num(x)) & 1,
          "build" => { let s: BTreeSet<K> = (1..=n1).map(mk).fold(BTreeSet::new(), |mut s, k| { s.insert(k); s }); s.len() as i64 }
          "lookup" => (1..=n1).filter(|i| t1.contains(&mk(i * 3))).count() as i64,
          "union" => t1.union(&t2).cloned().collect::<BTreeSet<K>>().len() as i64,
          "inter" => t1.intersection(&t2).cloned().collect::<BTreeSet<K>>().len() as i64,
          "diff" => t1.difference(&t2).cloned().collect::<BTreeSet<K>>().len() as i64,
          _ => t1.is_subset(&t2) as i64,
        };
      }
      if op == "remove" { removed } else { stop(&t0) }
    });
  }
}
fn main() {
  let consume = std::env::args().nth(2).as_deref() == Some("consume");
  match std::env::args().nth(1).unwrap().as_str() {
    "int" => bench("int", consume, hash, |k| *k),
    "str" => bench("str", consume, |i| format!("key{}", hash(i)), |k| k.chars().count() as i64),
    _ => bench("pair", consume, |i| { let h = hash(i); (h % 1000, h / 1000) }, |k| k.0),
  }
}
