// bench.rs with mimalloc, the allocator Koka links, as Rust's global allocator.
use std::alloc::{GlobalAlloc, Layout};
extern "C" {
    fn mi_malloc_aligned(size: usize, align: usize) -> *mut u8;
    fn mi_zalloc_aligned(size: usize, align: usize) -> *mut u8;
    fn mi_realloc_aligned(p: *mut u8, newsize: usize, align: usize) -> *mut u8;
    fn mi_free(p: *mut u8);
}
struct Mi;
unsafe impl GlobalAlloc for Mi {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { mi_malloc_aligned(l.size(), l.align()) }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 { mi_zalloc_aligned(l.size(), l.align()) }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 { mi_realloc_aligned(p, n, l.align()) }
    unsafe fn dealloc(&self, p: *mut u8, _l: Layout) { mi_free(p) }
}
#[global_allocator]
static GLOBAL: Mi = Mi;
include!("bench.rs");
