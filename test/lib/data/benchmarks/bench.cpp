// std::set (red-black tree); binary operations through the <algorithm> sorted-range merges into a fresh set.
#include <set>
#include <algorithm>
#include <iterator>
#include <chrono>
#include <ctime>
#include <cstdio>
#include <fstream>
#include <string>
#include <utility>
#include <vector>
typedef long long i64;
typedef std::chrono::steady_clock clk;
static double since(clk::time_point t) { return std::chrono::duration<double, std::nano>(clk::now() - t).count(); }
// The process's CPU time over the same regions as the wall clock, summed over the current case: it counts every thread.
static double cpu_ns;
struct Clock { clk::time_point w = clk::now(); std::clock_t c = std::clock(); };
static double stop(const Clock& t) { cpu_ns += double(std::clock() - t.c) * 1e9 / CLOCKS_PER_SEC; return since(t.w); }
static i64 hash_(i64 i) { return (i * 7919) % 10000019; }
template <class K> struct Key;
template <> struct Key<i64> { static i64 mk(i64 i) { return hash_(i); } static i64 num(const i64& k) { return k; } };
template <> struct Key<std::string> { static std::string mk(i64 i) { return "key" + std::to_string(hash_(i)); } static i64 num(const std::string& k) { i64 n = 0; for (unsigned char c : k) n += ((c & 0xC0) != 0x80); return n; } };
template <> struct Key<std::pair<i64,i64>> { static std::pair<i64,i64> mk(i64 i) { i64 h = hash_(i); return {h % 1000, h / 1000}; } static i64 num(const std::pair<i64,i64>& k) { return k.first; } };
template <class K> static std::set<K> build(i64 lo, i64 n) { std::set<K> s; for (i64 i = lo; i < lo + n; i++) s.insert(Key<K>::mk(i)); return s; }
// A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
// `batch` adds to its checksum and returns the nanoseconds it timed; the checksum printed is the first batch's.
template <class F> static void report(const char* kt, const std::string& op, i64 n1, i64 n2, i64 reps, F batch) {
  double total = 0; i64 n = 0, acc0 = 0;
  cpu_ns = 0;
  do { i64 acc = 0; total += batch(acc); if (n == 0) acc0 = acc; n += reps; } while (total < 2e8);
  printf("c++ %s %s %lld %lld %.0f (%lld) cpu=%.0f\n", kt, op.c_str(), n1, n2, total / n, acc0, cpu_ns / n);
}
template <class K> static void bench(const char* kt, const std::string& mode) {
  std::ifstream in("cases.txt"); std::string op; i64 n1, n2, s2;
  std::set<std::pair<i64, i64>> shapes;
  while (in >> op >> n1 >> n2 >> s2) {
    i64 reps = std::max<i64>(3, 2000000 / (n1 + n2));
    // The consuming operations: each takes its sets by value, modifies the first in place, and destroys both.
    auto one = [&](std::set<K> a) -> i64 {
      if (op == "fold") { i64 s = 0; for (const K& x : a) s += Key<K>::num(x); return s & 1; }
      if (op == "lookup") { i64 c = 0; for (i64 i = 1; i <= n1; i++) c += a.count(Key<K>::mk(i * 3)); return c; }
      for (i64 i = 1; i <= n1; i++) a.erase(Key<K>::mk(i * 3 % n1 + 1));
      return a.size();
    };
    auto two = [&](std::set<K> a, std::set<K> b) -> i64 {
      if (op == "subset") return std::includes(b.begin(), b.end(), a.begin(), a.end()) ? 1 : 0;
      if (op == "union") a.merge(b);
      else if (op == "inter") std::erase_if(a, [&](const K& x) { return !b.count(x); });
      else std::erase_if(a, [&](const K& x) { return b.count(x) > 0; });
      return a.size();
    };
    bool single = op == "fold" || op == "lookup" || op == "remove";
    bool pair = op == "union" || op == "inter" || op == "diff" || op == "subset";
    if (mode == "consume") {
      // Fresh inputs for every repetition, built before the clock starts; both sets are destroyed inside the timed loop.
      if (single)
        report(kt, "c-" + op, n1, n2, reps, [&](i64& acc) {
          std::vector<std::set<K>> ins; ins.reserve(reps);
          for (i64 r = 0; r < reps; r++) ins.push_back(build<K>(1, n1));
          Clock c0;
          for (auto& p : ins) acc += one(std::move(p));
          return stop(c0);
        });
      else if (pair)
        report(kt, "c-" + op, n1, n2, reps, [&](i64& acc) {
          std::vector<std::pair<std::set<K>, std::set<K>>> ins; ins.reserve(reps);
          for (i64 r = 0; r < reps; r++) ins.emplace_back(build<K>(1, n1), build<K>(s2, n2));
          Clock c0;
          for (auto& p : ins) acc += two(std::move(p.first), std::move(p.second));
          return stop(c0);
        });
      continue;
    }
    if (mode == "life") {
      // Each repetition builds its inputs, consumes them and destroys them, all inside the clock; `l-inputs` builds and destroys the same inputs alone, once per pair of sizes.
      i64 m2 = single ? 0 : n2;
      if ((single || pair) && shapes.insert({n1, m2}).second)
        report(kt, "l-inputs", n1, m2, reps, [&](i64& acc) {
          Clock c0;
          for (i64 r = 0; r < reps; r++) {
            std::set<K> a = build<K>(1, n1); acc += !a.empty();
            if (m2 > 0) { std::set<K> b = build<K>(s2, n2); acc += !b.empty(); }
          }
          return stop(c0);
        });
      if (single) report(kt, "l-" + op, n1, n2, reps, [&](i64& acc) { Clock c0; for (i64 r = 0; r < reps; r++) acc += one(build<K>(1, n1)); return stop(c0); });
      else if (pair) report(kt, "l-" + op, n1, n2, reps, [&](i64& acc) { Clock c0; for (i64 r = 0; r < reps; r++) acc += two(build<K>(1, n1), build<K>(s2, n2)); return stop(c0); });
      continue;
    }
    std::set<K> t1 = build<K>(1, n1), t2 = build<K>(s2, n2);
    report(kt, op, n1, n2, reps, [&](i64& acc) {
      double removed = 0;
      Clock t0;
      for (i64 r = 0; r < reps; r++) {
        // The copy is not timed: only the removals are.
        if (op == "remove") { std::set<K> o = t1; Clock a; for (i64 i = 1; i <= n1; i++) o.erase(Key<K>::mk(i * 3 % n1 + 1)); removed += stop(a); acc += o.size(); }
        else if (op == "fold") { i64 s = 0; for (const K& x : t1) s += Key<K>::num(x); acc += s & 1; }
        else if (op == "build") acc += build<K>(1, n1).size();
        else if (op == "lookup") { for (i64 i = 1; i <= n1; i++) acc += t1.count(Key<K>::mk(i * 3)); }
        else if (op == "union") { std::set<K> o; std::set_union(t1.begin(), t1.end(), t2.begin(), t2.end(), std::inserter(o, o.end())); acc += o.size(); }
        else if (op == "inter") { std::set<K> o; std::set_intersection(t1.begin(), t1.end(), t2.begin(), t2.end(), std::inserter(o, o.end())); acc += o.size(); }
        else if (op == "diff") { std::set<K> o; std::set_difference(t1.begin(), t1.end(), t2.begin(), t2.end(), std::inserter(o, o.end())); acc += o.size(); }
        else acc += std::includes(t2.begin(), t2.end(), t1.begin(), t1.end());
      }
      return op == "remove" ? removed : stop(t0);
    });
  }
}
int main(int argc, char** argv) {
  // The mode is the second argument: none (shared inputs), `consume` or `life`.
  std::string kt = argv[1], mode = argc > 2 ? argv[2] : "";
  if (kt == "int") bench<i64>("int", mode); else if (kt == "str") bench<std::string>("str", mode); else bench<std::pair<i64,i64>>("pair", mode);
}
