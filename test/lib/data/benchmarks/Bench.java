// TreeSet (red-black tree); binary operations by copying t1 and applying addAll/retainAll/removeAll, subset by containsAll.
import java.util.*; import java.nio.file.*; import java.util.function.*; import java.lang.management.ManagementFactory;
public class Bench {
  record Pair(long a, long b) implements Comparable<Pair> {
    public int compareTo(Pair o) { int c = Long.compare(a, o.a); return c != 0 ? c : Long.compare(b, o.b); }
  }
  static long hash(long i) { return (i * 7919) % 10000019; }
  interface Batch { long run(long[] acc); }
  // A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
  // A batch adds to its checksum and returns the nanoseconds it timed; the checksum printed is the first batch's.
  // Every case runs twice and only the second, warmed-up round is printed.
  // `gcNs` sums the nanoseconds the case spent in forced collections, which the consumed mode reports as gc=.
  static long gcNs;
  // The process's CPU time over the same regions as the wall clock, summed over the current case: it counts every thread, the collector's and the JIT compiler's included.
  static long cpuNs;
  static final com.sun.management.OperatingSystemMXBean OS = (com.sun.management.OperatingSystemMXBean) ManagementFactory.getOperatingSystemMXBean();
  static long[] start() { return new long[] {System.nanoTime(), OS.getProcessCpuTime()}; }
  static long stop(long[] t) { cpuNs += OS.getProcessCpuTime() - t[1]; return System.nanoTime() - t[0]; }
  static void report(int round, String kt, String op, long n1, long n2, long reps, Batch batch) {
    long total = 0, n = 0, acc0 = 0;
    gcNs = 0; cpuNs = 0;
    do { long[] acc = {0}; total += batch.run(acc); if (n == 0) acc0 = acc[0]; n += reps; } while (total < 200_000_000L);
    if (round == 1) System.out.printf("java %s %s %d %d %.0f (%d) cpu=%.0f%s%n", kt, op, n1, n2, total / (double) n, acc0, cpuNs / (double) n, gcNs > 0 ? String.format(" gc=%.0f", gcNs / (double) n) : "");
  }
  // The consumed mode times one full, stop-the-world collection (System.gc() under G1) after its loop, so that its time includes reclaiming what the loop dropped.
  // Another full collection, before the clock starts, reclaims the garbage left by building the inputs.
  static long collect(long[] c0) { long g = System.nanoTime(); System.gc(); gcNs += System.nanoTime() - g; return stop(c0); }
  static <K extends Comparable<K>> TreeSet<K> build(LongFunction<K> mk, long lo, long n) { TreeSet<K> s = new TreeSet<>(); for (long i = lo; i < lo + n; i++) s.add(mk.apply(i)); return s; }
  // The operation of a case as an int, parsed once before any clock, so that no timed loop compares strings; the timed loops switch on it, which keeps every call in them direct for the JIT.
  static final int FOLD = 0, LOOKUP = 1, REMOVE = 2, BUILD = 3, UNION = 4, INTER = 5, DIFF = 6, SUBSET = 7;
  static int code(String op) {
    switch (op) { case "fold": return FOLD; case "lookup": return LOOKUP; case "remove": return REMOVE; case "build": return BUILD; case "union": return UNION; case "inter": return INTER; case "diff": return DIFF; default: return SUBSET; }
  }
  // The consuming operations: each modifies its first set in place, after which both sets are garbage.
  static <K extends Comparable<K>> long one(int op, TreeSet<K> a, long n1, LongFunction<K> mk, ToLongFunction<K> num) {
    switch (op) {
      case FOLD: { long s = 0; for (K x : a) s += num.applyAsLong(x); return s & 1; }
      case LOOKUP: { long c = 0; for (long i = 1; i <= n1; i++) if (a.contains(mk.apply(i * 3))) c++; return c; }
      default: for (long i = 1; i <= n1; i++) a.remove(mk.apply(i * 3 % n1 + 1)); return a.size();
    }
  }
  static <K extends Comparable<K>> long two(int op, TreeSet<K> a, TreeSet<K> b) {
    switch (op) {
      case UNION: a.addAll(b); return a.size();
      case INTER: a.retainAll(b); return a.size();
      case DIFF: a.removeAll(b); return a.size();
      default: return b.containsAll(a) ? 1 : 0;
    }
  }
  static <K extends Comparable<K>> void bench(String kt, String mode, LongFunction<K> mk, ToLongFunction<K> num) throws Exception {
    List<String> cases = Files.readAllLines(Paths.get("cases.txt"));
    for (int round = 0; round < 2; round++) {
    Set<String> shapes = new HashSet<>();
    for (String line : cases) {
      String[] w = line.trim().split("\\s+"); if (w.length < 4) continue; String op = w[0];
      long n1 = Long.parseLong(w[1]), n2 = Long.parseLong(w[2]), s2 = Long.parseLong(w[3]);
      long reps = Math.max(3, 2000000 / (n1 + n2));
      int opc = code(op);
      boolean single = op.equals("fold") || op.equals("lookup") || op.equals("remove");
      boolean pair = op.equals("union") || op.equals("inter") || op.equals("diff") || op.equals("subset");
      if (mode.equals("consume")) {
        // Fresh inputs for every repetition, built before the clock starts; each operation modifies its first set in place, and both become garbage inside the timed loop, which collects them at its end.
        if (single)
          report(round, kt, "c-" + op, n1, n2, reps, acc -> {
            List<TreeSet<K>> as = new ArrayList<>();
            for (long r = 0; r < reps; r++) as.add(build(mk, 1, n1));
            System.gc();
            long[] c0 = start();
            for (int r = 0; r < reps; r++) acc[0] += one(opc, as.set(r, null), n1, mk, num);
            return collect(c0);
          });
        else if (pair)
          report(round, kt, "c-" + op, n1, n2, reps, acc -> {
            List<TreeSet<K>> as = new ArrayList<>(), bs = new ArrayList<>();
            for (long r = 0; r < reps; r++) { as.add(build(mk, 1, n1)); bs.add(build(mk, s2, n2)); }
            System.gc();
            long[] c0 = start();
            for (int r = 0; r < reps; r++) acc[0] += two(opc, as.set(r, null), bs.set(r, null));
            return collect(c0);
          });
        continue;
      }
      if (mode.equals("life")) {
        // Each repetition builds its inputs and consumes them, all inside the clock, with the collector on its own schedule; `l-inputs` builds the same inputs alone, once per pair of sizes.
        long m2 = single ? 0 : n2;
        if ((single || pair) && shapes.add(n1 + "/" + m2))
          report(round, kt, "l-inputs", n1, m2, reps, acc -> {
            long[] c0 = start();
            for (long r = 0; r < reps; r++) {
              acc[0] += build(mk, 1, n1).isEmpty() ? 0 : 1;
              if (m2 > 0) acc[0] += build(mk, s2, n2).isEmpty() ? 0 : 1;
            }
            return stop(c0);
          });
        if (single) report(round, kt, "l-" + op, n1, n2, reps, acc -> { long[] c0 = start(); for (long r = 0; r < reps; r++) acc[0] += one(opc, build(mk, 1, n1), n1, mk, num); return stop(c0); });
        else if (pair) report(round, kt, "l-" + op, n1, n2, reps, acc -> { long[] c0 = start(); for (long r = 0; r < reps; r++) acc[0] += two(opc, build(mk, 1, n1), build(mk, s2, n2)); return stop(c0); });
        continue;
      }
      TreeSet<K> t1 = build(mk, 1, n1), t2 = build(mk, s2, n2);
      report(round, kt, op, n1, n2, reps, acc -> {
        long removed = 0;
        long[] t0 = start();
        for (long r = 0; r < reps; r++) {
          switch (opc) {
            // The copy is not timed: only the removals are.
            case REMOVE: { TreeSet<K> o = new TreeSet<>(t1); long[] b = start(); for (long i = 1; i <= n1; i++) o.remove(mk.apply(i * 3 % n1 + 1)); removed += stop(b); acc[0] += o.size(); break; }
            case FOLD: { long s = 0; for (K x : t1) s += num.applyAsLong(x); acc[0] += s & 1; break; }
            case BUILD: acc[0] += build(mk, 1, n1).size(); break;
            case LOOKUP: for (long i = 1; i <= n1; i++) if (t1.contains(mk.apply(i * 3))) acc[0]++; break;
            case UNION: { TreeSet<K> o = new TreeSet<>(t1); o.addAll(t2); acc[0] += o.size(); break; }
            case INTER: { TreeSet<K> o = new TreeSet<>(t1); o.retainAll(t2); acc[0] += o.size(); break; }
            case DIFF: { TreeSet<K> o = new TreeSet<>(t1); o.removeAll(t2); acc[0] += o.size(); break; }
            default: acc[0] += t2.containsAll(t1) ? 1 : 0;
          }
        }
        return opc == REMOVE ? removed : stop(t0);
      });
    }
    }
  }
  public static void main(String[] a) throws Exception {
    // The mode is the second argument: none (shared inputs), `consume` or `life`.
    String mode = a.length > 1 ? a[1] : "";
    switch (a[0]) {
      case "int": bench("int", mode, i -> hash(i), k -> k); break;
      case "str": bench("str", mode, i -> "key" + hash(i), k -> k.codePointCount(0, k.length())); break;
      default: bench("pair", mode, i -> { long h = hash(i); return new Pair(h % 1000, h / 1000); }, k -> k.a());
    }
  }
}
