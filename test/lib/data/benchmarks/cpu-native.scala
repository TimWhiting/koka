//> using target.platform native

import scala.scalanative.unsafe.*

@extern object CClock:
  def clock(): CLong = extern

// The process's CPU time in nanoseconds, counting every thread; POSIX fixes CLOCKS_PER_SEC at one million.
object Cpu:
  def nanos(): Long = CClock.clock().toLong * 1000
