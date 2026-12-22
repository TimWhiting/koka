// The process's CPU time in nanoseconds, counting every thread; POSIX fixes CLOCKS_PER_SEC at one million.
#include <time.h>
static inline int64_t bench_cpu_ns(void) { return (int64_t)clock() * 1000; }
