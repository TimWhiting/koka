# Ordered-set benchmarks

These programs compare Koka's inline B-tree set (`ibtree.kk`) and a red-black tree set (`rbsets.kk`) with the ordered sets of other languages' standard libraries.
They have no `.out` files, so the test suite does not run them.
The results are shown in the heat map at https://claude.ai/artifact/1zdeUECRUnBhLas9vpEfkK.

| File | Contents |
| --- | --- |
| `ibtree.kk` | The B-tree set: up to 15 keys and 16 children stored inline in each node |
| `set-bench.kk` | The Koka driver for the B-tree |
| `rbsets.kk`, `pr-rbtree.kk` | A red-black tree set: split/join union, narrowing intersection and difference, and the zipper removal of `pr-rbtree.kk` |
| `set-bench-rb.kk` | The Koka driver for the red-black tree, which needs no language or runtime extension |
| `bench.rs`, `bench-mi.rs` | Rust `BTreeSet`; `bench-mi.rs` makes mimalloc the global allocator |
| `bench.cpp` | C++ `std::set` |
| `bench.ml` | OCaml `Set` (AVL trees, split/join) |
| `bench.hs` | Haskell `Data.Set` (weight-balanced trees, split/link) |
| `Bench.java` | Java `TreeSet` |
| `bench.scala` | Scala `immutable.TreeSet`, built for Scala Native and for the JVM |
| `cpu-native.scala`, `cpu-jvm.scala` | Scala's process CPU clock on each platform |
| `cpu.h` | The Koka driver's process CPU clock |
| `cases.txt` | One case per line: `<op> <n1> <n2> <first key index of the second set>` |
| `run.sh` | Builds every column and runs them all |

## Running

From the root of a Koka checkout built with `stack build`:

```sh
test/lib/data/benchmarks/run.sh <out> [column...]
```

It needs clang, rustc, OCaml with `ocamlfind`, GHC, a JDK and `scala-cli`.
Binaries already in `<out>` are reused, so delete them after changing a source or a compiler.
`MODES` picks the modes to run, from `shared`, `consume` and `life` (all three by default), and `CASES` names another case list.
Each line of `<out>/results.txt` is `<column> <key> <op> <n1> <n2> <ns per operation> (<checksum>) cpu=<ns per operation> [gc=<ns per operation>]`.
`<out>/sizes.txt` holds each column's binary size in bytes, as built and stripped.

## Method

- Keys are `int`, `string` (`"key" ++ hash(i)`) or a pair of ints, built from `hash(i) = i * 7919 % 10000019`, so insertion order is scrambled.
- Every program runs every case with the same keys, and computes the same checksum, except that OCaml's set operations only test for emptiness, because `S.cardinal` walks the whole set.
- A case runs in batches of `max(3, 2000000 / (n1 + n2))` repetitions until 200 ms have been timed.
  The time reported is the timed total divided by the repetitions; the checksum is the first batch's.
  A fixed repetition count left some cases with a timed total of 2 µs, near the clock's resolution.
- In the shared mode the inputs are built once, and each repetition reads them; `remove` times only the removals, not the copy that the mutable sets need first.
- In the consumed mode (`c-` operations) each repetition gets fresh inputs, built before its batch's clock starts, and the operation may destroy them.
  Mutable sets update their first input in place; `c-subset` only reads both inputs, which are then freed.
- In the life mode (`l-` operations) each repetition builds its inputs, runs the consuming operation and frees everything, all inside the clock, with no forced collection.
  `l-inputs` builds and frees the inputs alone, once per pair of sizes, for reference.
  Every program calls the same operation function in the consumed and life modes.
- `cpu=` is the process's CPU time over the same regions as the wall time, summed over all its threads, so it exceeds the wall time when a runtime works on other threads, as the JVM's collector and JIT compiler do.
- `fold-owned` (Koka only) folds through the owned variant, which frees each node as it goes.
- `subset 1000 1000` is not a subset after the first few keys, so it measures how early an implementation can give up, not a traversal.

## Fairness

- Rust and C++ allocate through the same mimalloc that Koka links, and Rust is built with fat LTO; both are at `-O3`, the level Koka's `-O2` passes to clang.
- Every harness builds its sets by inserting one key at a time, in hash order. Rust's `collect` would sort and bulk-load full nodes, giving a denser tree than any other column's.
- Rust is built as one binary per mode (`--cfg consume`, `--cfg life`): in one binary with all three, LLVM's inlining of `BTreeSet` depended on the other modes' code, and shared `is_subset` took up to 1.5 times as long.
- OCaml 5 has no flambda here, so its `-O3` is ignored; its GC keeps the default settings.
- Haskell keys strings as `Data.Text`, and is built with `-fno-full-laziness -fno-cse` so that one repetition's result cannot be shared with the next.
- Java and Scala on the JVM run every case twice and report the second, warmed-up round.
- In the consumed mode Koka, Rust and C++ free every input inside the timed region.
  So that the garbage-collected languages pay the same, each consumed batch ends with one full, stop-the-world collection inside the timed region (`System.gc()` on the JVM and in Scala Native, `Gc.full_major` in OCaml, `performMajorGC` in GHC), reported separately as `gc=`.
  Another full collection before the clock starts clears the garbage left by building the inputs.
  A forced collection is not what these runtimes would do on their own, which is to spread the work over later, often concurrent, collections; and OCaml's `Gc.full_major` may complete two major cycles.
  Building every input before the clock also keeps them live across minor collections, so the collectors reclaim them from the old generation, where it costs the most: OCaml sweeps about 20 ns per dead node.
  `gc=` is therefore an upper bound on what a collector pays, and `ns - gc` a lower bound; the life mode lets every collector run on its own schedule instead.
- The JVM runs its collector and JIT compiler on other threads, which the wall time does not see; `cpu=` does.
- Haskell uses GHC's non-threaded runtime, whose collector is single-threaded.
- Binary sizes compare the programs as shipped: the JVM columns count only their classes or jar, not the JVM, and Haskell's includes its statically linked runtime.
