//> using target.platform jvm

// The process's CPU time in nanoseconds, counting every thread, the collector's and the JIT compiler's included.
object Cpu:
  private val os = java.lang.management.ManagementFactory.getOperatingSystemMXBean.asInstanceOf[com.sun.management.OperatingSystemMXBean]
  def nanos(): Long = os.getProcessCpuTime
