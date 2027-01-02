// `ref/update` and `ref/update-with` on a reference shared by worker threads are atomic:
// no increment is lost, and every ticket is handed out exactly once.
import std/async
import std/async/thread

val workers = 4
val rounds  = 20000

fun bump( r : ref<global,int>, n : int ) : ioc ()
  if n > 0 then
    r.update(fn(x) x + 1)
    bump(r, n - 1)

fun take( r : ref<global,int>, n : int, acc : int ) : ioc int
  if n <= 0 then acc else take(r, n - 1, acc + r.update-with(fn(x) (x + 1, x)))

fun main()
  val count : ref<global,int> = ref(0)
  val tickets : ref<global,int> = ref(0)
  val sums = list(1, workers).map(fn(_) fn() await-compute(fn() { bump(count, rounds); take(tickets, rounds, 0) })).interleaved
  val n = workers * rounds
  println("count: " ++ (if !count == n then "ok" else "lost " ++ (n - !count).show))
  println("tickets: " ++ (if sums.sum == n * (n - 1) / 2 && !tickets == n then "ok" else "wrong"))
  // a unique value is updated in place
  val xs : ref<global,list<int>> = ref([])
  xs.update(fn(l) Cons(1, l))
  xs.update(fn(l) l.map(fn(x) x + 1))
  println("list: " ++ (!xs).show)
