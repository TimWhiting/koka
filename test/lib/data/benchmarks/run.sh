#!/bin/zsh
# Builds every column of the ordered-set benchmark into <out> (skipping binaries already there) and runs them all, one process at a time.
# Usage: run.sh <out> [column...]; results go to <out>/results.txt as `<column> <key> <op> <n1> <n2> <ns> (<checksum>) cpu=<ns> [gc=<ns>]`, and binary sizes to <out>/sizes.txt.
# MODES selects the modes to run, from `shared`, `consume` and `life` (all three by default); CASES names a case list other than cases.txt.
# Run it from the root of a Koka checkout that has been built with `stack build`.
set -e
export LANG=C
B=${0:A:h}; O=${1:?usage: run.sh <out> [column...]}; shift
mkdir -p $O; O=${O:A}
K=$PWD
# scala-cli compiles with the JDK that runs the JVM columns, the one `java` starts, whatever JAVA_HOME says.
JH=${$(readlink -f $(command -v java)):h:h}
modes=(${=${MODES:-shared consume life}})
MI=$K/kklib/mimalloc
cols=($@); (( $#cols )) || cols=(koka-ibtree-typed koka-ibtree-boxfix koka-ibtree-i32 koka-rbtree-typed koka-rbtree-boxfix rust c++ ocaml haskell java scala scala-jvm)

[[ -e $O/mi.o ]] || clang -O3 -DNDEBUG -DMI_DEBUG=0 -I$MI/include -c $MI/src/static.c -o $O/mi.o
[[ -e $O/libmimalloc.a ]] || ar rcs $O/libmimalloc.a $O/mi.o
# Koka at -O2 (clang -O3) with link-time optimization, on both backends: the inline B-tree (koka-*) and the red-black tree (koka-rb-*).
for d in koka:set-bench koka-rb:set-bench-rb; do for v in boxfix typed; do
  [[ -x $O/${d%%:*}-$v ]] && continue
  f=(); [[ $v == typed ]] && f=(--typedc)
  nice stack exec koka -- -O2 $f --ccopts=-flto --cclinkopts=-flto --builddir=$O/b-${d%%:*}-$v -i$B -o $O/${d%%:*}-$v $B/${d#*:}.kk < /dev/null > $O/build-${d%%:*}-$v.log 2>&1
done; done
# Rust and C++ allocate through the same mimalloc as Koka; Rust also gets fat LTO, and a binary per mode (see bench.rs).
for m in shared consume life; do
  f=bench-rs; c=(); [[ $m != shared ]] && { f=bench-rs-$m; c=(--cfg $m) }
  [[ -x $O/$f ]] || ( cd $B && nice rustc -C opt-level=3 -C lto=fat -C codegen-units=1 --check-cfg 'cfg(consume, life)' $c -L $O -l static=mimalloc -o $O/$f bench-mi.rs )
done
[[ -x $O/bench-cpp ]] || nice clang++ -O3 -std=c++20 -I$MI/include -include mimalloc-new-delete.h -o $O/bench-cpp $B/bench.cpp $O/mi.o
# OCaml 5 has no flambda here, so -O3 is accepted and ignored; the GC keeps its default settings.
[[ -x $O/bench-ml ]] || ( mkdir -p $O/ml && cp $B/bench.ml $O/ml/ && cd $O/ml && ocamlfind ocamlopt -O3 -package unix -linkpkg bench.ml -o $O/bench-ml 2> /dev/null )
# Full laziness and CSE off, so that GHC cannot share one repetition's result with the next.
[[ -x $O/bench-hs ]] || nice ghc -O2 -fno-full-laziness -fno-cse -outputdir $O/hs -o $O/bench-hs $B/bench.hs > /dev/null
[[ -e $O/Bench.class ]] || javac -d $O $B/Bench.java
mkdir -p $O/scala && cp $B/bench.scala $B/cpu-jvm.scala $B/cpu-native.scala $O/scala/
[[ -x $O/bench-scala ]] || ( cd $O/scala && nice scala-cli --power package --native --native-mode release-full -f --java-home $JH --server=false -o $O/bench-scala . > /dev/null )
[[ -e $O/bench-jvm.jar ]] || ( cd $O/scala && nice scala-cli --power package --assembly -f --java-home $JH --server=false -o $O/bench-jvm.jar . > /dev/null )

# Sizes in bytes, as built and stripped; the JVM columns count their classes or jar (with the Scala library) but not the JVM.
{
  for c f in koka-ibtree-typed koka-typed koka-ibtree-boxfix koka-boxfix koka-rbtree-typed koka-rb-typed koka-rbtree-boxfix koka-rb-boxfix rust bench-rs c++ bench-cpp ocaml bench-ml haskell bench-hs scala bench-scala; do
    strip -o $O/stripped $O/$f
    echo "$c $(stat -f %z $O/$f) $(stat -f %z $O/stripped)"
  done
  echo "java $(cat $O/Bench*.class | wc -c | tr -d ' ') -"
  echo "scala-jvm $(stat -f %z $O/bench-jvm.jar) -"
  rm -f $O/stripped
} > $O/sizes.txt

typeset -A cmd
cmd=(koka-ibtree-typed "$O/koka-typed" koka-ibtree-boxfix "$O/koka-boxfix" koka-rbtree-typed "$O/koka-rb-typed" koka-rbtree-boxfix "$O/koka-rb-boxfix" rust "$O/bench-rs" c++ "$O/bench-cpp" ocaml "$O/bench-ml" haskell "$O/bench-hs"
     java "java -cp $O Bench" scala "$O/bench-scala" scala-jvm "java -Dbench.label=scala-jvm -jar $O/bench-jvm.jar" koka-ibtree-i32 "$O/koka-boxfix")
# The int32 column is the C-backend B-tree with `int32` keys, and has only `int` rows.
typeset -A keys
keys=(koka-ibtree-i32 i32)
cp ${CASES:-$B/cases.txt} $O/cases.txt
cd $O
touch $O/results.txt
for c in $cols; do
  [[ -n ${cmd[$c]} ]] || { echo "unknown column: $c" >&2; exit 1; }
  before=$(wc -l < $O/results.txt)
  for k in ${=${keys[$c]:-int str pair}}; do for m in $modes; do
    [[ $m == shared ]] && m=
    run=(${=cmd[$c]})
    # A column with a binary per mode has it next to the shared one, named with the mode.
    [[ -n $m && -x $run[1]-$m ]] && run[1]=$run[1]-$m
    nice $run $k $m | awk -v c=$c '{ $1 = c; print }' >> $O/results.txt
  done; done
  (( $(wc -l < $O/results.txt) > before )) || { echo "no results from $c" >&2; exit 1; }
done
echo "done: $(wc -l < $O/results.txt) lines in $O/results.txt"
