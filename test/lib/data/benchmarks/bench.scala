//> using scala 3.6.3

// immutable.TreeSet (persistent red-black tree; union, intersect and diff through its join-based bulk operations).
// run.sh builds it twice, with cpu-native.scala or cpu-jvm.scala: with Scala Native (`scala`) and for the JVM (`scala-jvm`, selected by -Dbench.label=scala-jvm).
import scala.collection.immutable.TreeSet
import java.nio.file.{Files, Paths}
import scala.jdk.CollectionConverters.*

object Bench:
  def hash(i: Long): Long = (i * 7919) % 10000019
  val label = Option(System.getProperty("bench.label")).getOrElse("scala")
  // The JVM runs every case twice and prints only the second, warmed-up round, as for Java.
  val rounds = if label == "scala-jvm" then 2 else 1

  // A case runs in batches of `reps` repetitions until 200 ms have been timed, so that its time is far above the clock's resolution.
  // `batch` returns its checksum and the nanoseconds it timed; the checksum printed is the first batch's.
  // `gcNs` sums the nanoseconds the case spent in forced collections, which the consumed mode reports as gc=.
  var gcNs = 0L
  // The process's CPU time over the same regions as the wall clock, summed over the current case.
  var cpuNs = 0L
  def start(): (Long, Long) = (System.nanoTime(), Cpu.nanos())
  def stop(t: (Long, Long)): Long =
    cpuNs += Cpu.nanos() - t._2
    System.nanoTime() - t._1
  def report(round: Int, kt: String, op: String, n1: Long, n2: Long, reps: Int)(batch: () => (Long, Long)): Unit =
    var total = 0L; var n = 0L; var acc0 = 0L
    gcNs = 0; cpuNs = 0
    while total < 200000000L do
      val (acc, ns) = batch()
      if n == 0 then acc0 = acc
      total += ns; n += reps
    val gc = if gcNs > 0 then f" gc=${gcNs.toDouble / n}%.0f" else ""
    if round == rounds - 1 then println(f"$label $kt $op $n1 $n2 ${total.toDouble / n}%.0f ($acc0) cpu=${cpuNs.toDouble / n}%.0f$gc")

  // The consumed mode times one full, stop-the-world collection (System.gc()) after its loop, so that its time includes reclaiming what the loop dropped.
  // Another full collection, before the clock starts, reclaims the garbage left by building the inputs.
  def collect(t0: (Long, Long)): Long =
    val g = System.nanoTime(); System.gc(); gcNs += System.nanoTime() - g
    stop(t0)

  def bench[K](round: Int, kt: String, consume: Boolean, mk: Long => K, num: K => Long)(using ord: Ordering[K]): Unit =
    def build(lo: Long, n: Long): TreeSet[K] =
      var s = TreeSet.empty[K]
      var i = lo
      while i < lo + n do { s = s + mk(i); i += 1 }
      s
    val cases = Files.readAllLines(Paths.get("cases.txt")).asScala.map(_.trim).filter(_.nonEmpty)
    for line <- cases do
      val w = line.split("\\s+")
      val op = w(0); val n1 = w(1).toLong; val n2 = w(2).toLong; val s2 = w(3).toLong
      val reps = math.max(3L, 2000000L / (n1 + n2)).toInt
      def removeAll(t: TreeSet[K]): Long =
        var o = t; var i = 1L
        while i <= n1 do { o = o - mk(i * 3 % n1 + 1); i += 1 }
        o.size.toLong
      def lookups(t: TreeSet[K]): Long =
        var c = 0L; var i = 1L
        while i <= n1 do { if t.contains(mk(i * 3)) then c += 1; i += 1 }
        c
      def fold(t: TreeSet[K]): Long = t.foldLeft(0L)((s, x) => s + num(x)) & 1
      if consume then
        // Fresh inputs for every repetition; the sets are persistent, so they only become garbage inside the timed loop, and are collected at its end.
        if op == "fold" || op == "lookup" || op == "remove" then report(round, kt, "c-" + op, n1, n2, reps) { () =>
          val ins = Array.fill(reps)(build(1, n1))
          var acc = 0L
          System.gc()
          val t0 = start()
          var r = 0
          while r < reps do
            val a = ins(r); ins(r) = null
            acc += (op match
              case "fold" => fold(a)
              case "lookup" => lookups(a)
              case _ => removeAll(a))
            r += 1
          (acc, collect(t0))
        }
        else if op == "union" || op == "inter" || op == "diff" then report(round, kt, "c-" + op, n1, n2, reps) { () =>
          val as = Array.fill(reps)(build(1, n1))
          val bs = Array.fill(reps)(build(s2, n2))
          var acc = 0L
          System.gc()
          val t0 = start()
          var r = 0
          while r < reps do
            val a = as(r); val b = bs(r); as(r) = null; bs(r) = null
            val o = op match
              case "union" => a.union(b)
              case "inter" => a.intersect(b)
              case _ => a.diff(b)
            acc += o.size.toLong
            r += 1
          (acc, collect(t0))
        }
      else
        val t1 = build(1, n1); val t2 = build(s2, n2)
        report(round, kt, op, n1, n2, reps) { () =>
          var acc = 0L
          val t0 = start()
          var r = 0
          while r < reps do
            acc += (op match
              case "remove" => removeAll(t1)
              case "fold" => fold(t1)
              case "build" => build(1, n1).size.toLong
              case "lookup" => lookups(t1)
              case "union" => t1.union(t2).size.toLong
              case "inter" => t1.intersect(t2).size.toLong
              case "diff" => t1.diff(t2).size.toLong
              case _ => if t1.subsetOf(t2) then 1L else 0L)
            r += 1
          (acc, stop(t0))
        }

  def main(args: Array[String]): Unit =
    val consume = args.length > 1 && args(1) == "consume"
    for round <- 0 until rounds do
      args(0) match
        case "int" => bench[Long](round, "int", consume, hash, k => k)
        case "str" => bench[String](round, "str", consume, i => "key" + hash(i), k => k.codePointCount(0, k.length).toLong)
        case _ => bench[(Long, Long)](round, "pair", consume, i => { val h = hash(i); (h % 1000, h / 1000) }, k => k._1)
