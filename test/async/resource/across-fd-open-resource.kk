// `across-fd-open.kk` with the file opened through `with-resource`.
import std/async
import std/async/os/file
import std/os/path
import sfile = std/os/file

effect amb
  ctl flip() : bool

fun main()
  val p = ".koka/across-fd-open.txt".path
  sfile/write-text-file(p, "abcdefghijkl")
  println(both(p))

fun both( p : path ) : <async,exn,ndet,fsys,console> string
  with handler
    ctl flip()
      val a = resume(True)
      val b = resume(False)
      a ++ " | " ++ b
  with-resource({ println("open"); fd-open(p, Read) }, fn(fd) { println("close"); fd-close(fd) }) fn(r)
    val first = fd-read(r.current, 4).string
    val b = flip()
    val rest = match try({ fd-read(r.current, 4).string })
      Ok(s) -> s
      Error(e) -> "error: " ++ e.message
    println("branch " ++ b.show ++ ": first=" ++ first ++ " rest=" ++ rest)
    b.show
