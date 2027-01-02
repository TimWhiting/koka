/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// libuv TCP for `std/async/net/tcp`, in the style of the other `std/async/api/uv` primitives (`evloop.h`).
//
// A connection or listener is a uv handle whose `data` holds the Koka callback
// of the one operation waiting on it: a read or an accept. The operation sets
// it and starts libuv; the uv callback takes it, stops libuv again, and calls
// it once; the dispose function (cancelation) stops libuv and drops it. So
// nothing is delivered that no one waits for: unread data stays in the kernel,
// and an incoming connection that no one accepts stays in the listen backlog
// (libuv stops polling the listener until `uv_accept`).
//
// Connect, write, shutdown and name resolution are uv requests
// (`kk_uv_req_create`, `kk_uv_req_callback`, `kk_result_uv_req_dispose*`).
//
// Lifetime: the Koka value boxes an owner block that points to the handle.
// `close`, or dropping the value, clears that pointer and closes the handle;
// the close callback fails a waiting read or accept, then frees the handle.
// Operations on a closed value fail with UV_EBADF without touching libuv.

// for IDE
// #include <kklib.h>
// #include "evloop.h"

#include <uv.h>

// size of the buffer of one read
#define KK_NET_READ_CHUNK (64*1024)

typedef struct kk_net_owner_s {
  uv_handle_t* h;          // NULL once closed
} kk_net_owner_t;

// A listener: whether a connection arrived while no `accept` was waiting.
typedef struct kk_net_listener_s {
  uv_tcp_t tcp;            // must be first: aliases `uv_handle_t*` and `uv_stream_t*`
  bool     pending;
} kk_net_listener_t;


//---------------------------------------
// handles and owners
//---------------------------------------

static kk_function_t kk_net_take_callback(uv_handle_t* h, kk_context_t* ctx) {
  kk_function_t cb = kk_datatype_from_ptr((kk_ptr_t)h->data, ctx);
  h->data = NULL;
  return cb;
}

static void kk_net_close_cb(uv_handle_t* h) {
  if (h->data != NULL) {
    kk_context_t* ctx = kk_get_context();
    kk_function_call_error(kk_net_take_callback(h, ctx), kk_error_from_uv_errno(UV_ECANCELED, ctx), ctx);
  }
  kk_free(h, kk_get_context());
}

static void kk_net_handle_close(uv_handle_t* h) {
  if (!uv_is_closing(h)) uv_close(h, &kk_net_close_cb);
}

static void kk_net_owner_free(void* p, kk_block_t* block, kk_context_t* ctx) {
  kk_unused(block);
  kk_net_owner_t* o = (kk_net_owner_t*)p;
  if (o == NULL) return;
  if (o->h != NULL) kk_net_handle_close(o->h);
  kk_free(o, ctx);
}

static kk_box_t kk_net_owner_box(uv_handle_t* h, kk_context_t* ctx) {
  kk_net_owner_t* o = (kk_net_owner_t*)kk_zalloc(sizeof(kk_net_owner_t), ctx);
  o->h = h;
  return kk_cptr_raw_box(&kk_net_owner_free, o, ctx);
}

// The handle, or NULL if the value was closed.
static uv_handle_t* kk_net_handle(kk_box_t owner, kk_context_t* ctx) {
  return ((kk_net_owner_t*)kk_cptr_raw_unbox_borrowed(owner, ctx))->h;
}

static int kk_net_tcp_alloc(uv_loop_t* loop, size_t size, uv_tcp_t** pt, kk_context_t* ctx) {
  uv_tcp_t* t = *pt = (uv_tcp_t*)kk_zalloc(size, ctx);
  if (t == NULL) return UV_ENOMEM;
  int err = uv_tcp_init(loop, t);
  if (err != 0) { kk_free(t, ctx); *pt = NULL; }
  return err;
}

void kk_net_close(kk_box_t owner, kk_context_t* ctx) {
  kk_net_owner_t* o = (kk_net_owner_t*)kk_cptr_raw_unbox_borrowed(owner, ctx);
  if (o->h != NULL) {
    kk_net_handle_close(o->h);
    o->h = NULL;
  }
}

bool kk_net_is_closed(kk_box_t owner, kk_context_t* ctx) {
  return (kk_net_handle(owner, ctx) == NULL);
}

static void kk_net_nothing_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(h); kk_unused(arg); kk_unused(ctx);
}

// A waiting operation is canceled: stop libuv (if it is a read) and drop the callback.
static void kk_net_wait_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  if (h->data == NULL) return;
  if (h->type == UV_TCP && !uv_is_closing(h)) uv_read_stop((uv_stream_t*)h);
  kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)h->data, ctx), ctx);
  h->data = NULL;
}


//---------------------------------------
// addresses
//---------------------------------------

// Parse a numeric IPv4 or IPv6 address.
static int kk_net_parse_addr(kk_string_t ip, int32_t port, struct sockaddr_storage* addr, kk_context_t* ctx) {
  int err = 0;
  kk_with_string_as_qutf8_borrow(ip, cip, ctx) {
    err = uv_ip4_addr(cip, port, (struct sockaddr_in*)addr);
    if (err != 0) err = uv_ip6_addr(cip, port, (struct sockaddr_in6*)addr);
  }
  kk_string_drop(ip, ctx);
  return err;
}

static void kk_net_addr_name(const struct sockaddr* sa, char* buf, size_t len) {
  char ip[64];
  ip[0] = 0;
  if (sa->sa_family == AF_INET6) {
    const struct sockaddr_in6* a = (const struct sockaddr_in6*)sa;
    uv_ip6_name(a, ip, sizeof(ip));
    snprintf(buf, len, "[%s]:%d", ip, ntohs(a->sin6_port));
  }
  else {
    const struct sockaddr_in* a = (const struct sockaddr_in*)sa;
    uv_ip4_name(a, ip, sizeof(ip));
    snprintf(buf, len, "%s:%d", ip, ntohs(a->sin_port));
  }
}

// "ip:port" of the local (`peer == false`) or remote end, or "?" if unavailable.
kk_string_t kk_net_name(kk_box_t owner, bool peer, kk_context_t* ctx) {
  uv_tcp_t* t = (uv_tcp_t*)kk_net_handle(owner, ctx);
  struct sockaddr_storage addr;
  int len = (int)sizeof(addr);
  int err = UV_EBADF;
  if (t != NULL) err = (peer ? uv_tcp_getpeername(t, (struct sockaddr*)&addr, &len)
                             : uv_tcp_getsockname(t, (struct sockaddr*)&addr, &len));
  char name[96];
  if (err != 0) strcpy(name, "?");
  else kk_net_addr_name((const struct sockaddr*)&addr, name, sizeof(name));
  return kk_string_alloc_from_qutf8(name, ctx);
}

int32_t kk_net_local_port(kk_box_t owner, kk_context_t* ctx) {
  uv_tcp_t* t = (uv_tcp_t*)kk_net_handle(owner, ctx);
  struct sockaddr_storage addr;
  int len = (int)sizeof(addr);
  if (t == NULL || uv_tcp_getsockname(t, (struct sockaddr*)&addr, &len) != 0) return -1;
  if (addr.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6*)&addr)->sin6_port);
  return ntohs(((struct sockaddr_in*)&addr)->sin_port);
}


//---------------------------------------
// requests
//---------------------------------------

// A request of any kind we issue, with what its uv callback reports.
typedef struct kk_net_req_s {
  union {
    uv_req_t         req;
    uv_write_t       write;
    uv_connect_t     connect;
    uv_shutdown_t    shutdown;
    uv_getaddrinfo_t getaddrinfo;
  } u;                     // must be first: aliases `uv_req_t*`
  int              status;
  kk_bytes_t       buf;    // write: the bytes being written, alive until the write callback
  uv_tcp_t*        tcp;    // connect: the handle being connected
  struct addrinfo* ai;     // getaddrinfo: the result, freed by the uv callback
} kk_net_req_t;

static int kk_net_req_create(kk_function_t cb, kk_net_req_t** pr, kk_context_t* ctx) {
  int err = kk_uv_req_create(sizeof(kk_net_req_t), cb, (uv_req_t**)pr, ctx);
  if (err == 0) (*pr)->buf = kk_bytes_empty();
  return err;
}

// Free a request that libuv never accepted.
static void kk_net_req_free(kk_net_req_t* r, kk_context_t* ctx) {
  kk_bytes_drop(r->buf, ctx);
  kk_uv_req_free((uv_req_t*)r, ctx);
}

static void kk_net_status_call(kk_function_t cb, uv_req_t* req, kk_context_t* ctx) {
  int status = ((kk_net_req_t*)req)->status;
  kk_function_call_error(cb, (status < 0 ? kk_error_from_uv_errno(status, ctx) : kk_result_ok(kk_unit_box(kk_Unit), ctx)), ctx);
}


//---------------------------------------
// name resolution
//---------------------------------------

// The resolved addresses as numeric strings, in the resolver's order.
static void kk_net_resolve_call(kk_function_t cb, uv_req_t* req, kk_context_t* ctx) {
  kk_net_req_t* r = (kk_net_req_t*)req;
  if (r->status < 0) {
    kk_function_call_error(cb, kk_error_from_uv_errno(r->status, ctx), ctx);
    return;
  }
  size_t n = 0;
  for (struct addrinfo* ai = r->ai; ai != NULL; ai = ai->ai_next) n++;
  char (*ips)[64] = (char(*)[64])kk_malloc((kk_ssize_t)(n == 0 ? 1 : n) * 64, ctx);
  size_t k = 0;
  for (struct addrinfo* ai = r->ai; ai != NULL; ai = ai->ai_next) {
    if (ai->ai_family == AF_INET) uv_ip4_name((const struct sockaddr_in*)ai->ai_addr, ips[k++], 64);
    else if (ai->ai_family == AF_INET6) uv_ip6_name((const struct sockaddr_in6*)ai->ai_addr, ips[k++], 64);
  }
  kk_std_core_types__list xs = kk_std_core_types__new_Nil(ctx);
  while (k > 0) {
    k--;
    xs = kk_std_core_types__new_Cons(kk_reuse_null, 0, kk_string_box(kk_string_alloc_from_qutf8(ips[k], ctx)), xs, ctx);
  }
  kk_free(ips, ctx);
  kk_function_call_error(cb, kk_result_ok(kk_std_core_types__list_box(xs, ctx), ctx), ctx);
}

static void kk_net_resolve_cb(uv_getaddrinfo_t* req, int status, struct addrinfo* res) {
  kk_net_req_t* r = (kk_net_req_t*)req;
  r->status = status;
  r->ai = res;
  kk_uv_req_callback((uv_req_t*)req, &kk_net_resolve_call);   // frees `req`
  uv_freeaddrinfo(res);                                        // also when the request was disposed
}

kk_std_core_exn__error kk_net_resolve(kk_uv_loop_t loop, kk_string_t host, bool passive, kk_function_t cb, kk_context_t* ctx) {
  kk_net_req_t* r;
  int err = kk_net_req_create(cb, &r, ctx);
  if (err != 0) { kk_string_drop(host, ctx); return kk_error_from_uv_errno(err, ctx); }
  struct addrinfo hints;
  memset(&hints, 0, sizeof(hints));
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;
  if (passive) hints.ai_flags = AI_PASSIVE;
  kk_with_string_as_qutf8_borrow(host, chost, ctx) {
    err = uv_getaddrinfo(kk_uv_loop(loop, ctx), &r->u.getaddrinfo, &kk_net_resolve_cb,
                         (chost[0] == 0 ? NULL : chost), NULL, &hints);
  }
  kk_string_drop(host, ctx);
  if (err != 0) { kk_net_req_free(r, ctx); return kk_error_from_uv_errno(err, ctx); }
  return kk_result_uv_req_dispose0((uv_req_t*)r, ctx);   // uv_cancel works for getaddrinfo
}


//---------------------------------------
// connect
//---------------------------------------

static void kk_net_connect_call(kk_function_t cb, uv_req_t* req, kk_context_t* ctx) {
  kk_net_req_t* r = (kk_net_req_t*)req;
  if (r->status < 0) {
    kk_net_handle_close((uv_handle_t*)r->tcp);
    kk_function_call_error(cb, kk_error_from_uv_errno(r->status, ctx), ctx);
  }
  else {
    uv_tcp_nodelay(r->tcp, 1);
    kk_function_call_error(cb, kk_result_ok(kk_net_owner_box((uv_handle_t*)r->tcp, ctx), ctx), ctx);
  }
}

static void kk_net_connect_cb(uv_connect_t* req, int status) {
  kk_net_req_t* r = (kk_net_req_t*)req;
  r->status = status;
  kk_uv_req_callback((uv_req_t*)req, &kk_net_connect_call);
}

// On cancelation: drop the callback and close the handle, which completes the connect request
// with UV_ECANCELED (and so frees it).
static void kk_net_connect_dispose(uv_req_t* req, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  if (req->data != NULL) {
    kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)req->data, ctx), ctx);
    req->data = NULL;
  }
  kk_net_handle_close((uv_handle_t*)((kk_net_req_t*)req)->tcp);
}

kk_std_core_exn__error kk_net_connect(kk_uv_loop_t loop, kk_string_t ip, int32_t port, kk_function_t cb, kk_context_t* ctx) {
  struct sockaddr_storage addr;
  int err = kk_net_parse_addr(ip, port, &addr, ctx);
  if (err != 0) { kk_function_drop(cb, ctx); return kk_error_from_uv_errno(err, ctx); }
  uv_tcp_t* t;
  err = kk_net_tcp_alloc(kk_uv_loop(loop, ctx), sizeof(uv_tcp_t), &t, ctx);
  if (err != 0) { kk_function_drop(cb, ctx); return kk_error_from_uv_errno(err, ctx); }
  kk_net_req_t* r;
  err = kk_net_req_create(cb, &r, ctx);
  if (err != 0) { kk_net_handle_close((uv_handle_t*)t); return kk_error_from_uv_errno(err, ctx); }
  r->tcp = t;
  err = uv_tcp_connect(&r->u.connect, t, (const struct sockaddr*)&addr, &kk_net_connect_cb);
  if (err != 0) {
    kk_net_req_free(r, ctx);
    kk_net_handle_close((uv_handle_t*)t);
    return kk_error_from_uv_errno(err, ctx);
  }
  return kk_result_uv_req_dispose((uv_req_t*)r, NULL, &kk_net_connect_dispose, ctx);
}


//---------------------------------------
// reading
//---------------------------------------

static void kk_net_alloc_cb(uv_handle_t* h, size_t suggested, uv_buf_t* buf) {
  kk_unused(h);
  kk_unused(suggested);
  char* base = (char*)kk_malloc(KK_NET_READ_CHUNK, kk_get_context());
  // a zero-length buffer makes libuv report UV_ENOBUFS to the read callback
  *buf = uv_buf_init(base, (base == NULL ? 0 : KK_NET_READ_CHUNK));
}

static void kk_net_read_cb(uv_stream_t* s, ssize_t nread, const uv_buf_t* buf) {
  kk_context_t* ctx = kk_get_context();
  uv_handle_t* h = (uv_handle_t*)s;
  if (nread == 0 || h->data == NULL) {   // EAGAIN, or no one waits (cannot happen: reading stops with the wait)
    if (buf->base != NULL) kk_free(buf->base, ctx);
    return;
  }
  uv_read_stop(s);
  kk_std_core_exn__error arg;
  if (nread > 0) arg = kk_result_ok(kk_bytes_box(kk_bytes_alloc_dupn(nread, (const uint8_t*)buf->base, ctx)), ctx);
  else if (nread == UV_EOF) arg = kk_result_ok(kk_bytes_box(kk_bytes_empty()), ctx);
  else arg = kk_error_from_uv_errno((int)nread, ctx);
  if (buf->base != NULL) kk_free(buf->base, ctx);
  kk_function_call_error(kk_net_take_callback(h, ctx), arg, ctx);
}

// Read the next chunk: `cb` receives it, empty bytes at end of stream, or the error.
kk_std_core_exn__error kk_net_read(kk_box_t owner, kk_function_t cb, kk_context_t* ctx) {
  uv_handle_t* h = kk_net_handle(owner, ctx);
  int err = (h == NULL ? UV_EBADF : (h->data != NULL ? UV_EBUSY : 0));
  if (err == 0) {
    h->data = kk_datatype_as_ptr(cb, ctx);
    err = uv_read_start((uv_stream_t*)h, &kk_net_alloc_cb, &kk_net_read_cb);
    if (err != 0) {
      h->data = NULL;
      kk_function_drop(cb, ctx);
      return kk_error_from_uv_errno(err, ctx);
    }
    return kk_result_uv_handle_dispose(h, NULL, &kk_net_wait_dispose, ctx);
  }
  kk_function_drop(cb, ctx);
  return kk_error_from_uv_errno(err, ctx);
}


//---------------------------------------
// write, shutdown
//---------------------------------------

static void kk_net_write_cb(uv_write_t* req, int status) {
  kk_net_req_t* r = (kk_net_req_t*)req;
  r->status = status;
  kk_bytes_drop(r->buf, kk_get_context());
  r->buf = kk_bytes_empty();
  kk_uv_req_callback((uv_req_t*)req, &kk_net_status_call);
}

// Write as much of `buf` as the socket takes now, without waiting; the number of bytes written.
// Nothing is written while earlier writes are queued (libuv answers UV_EAGAIN), so writes keep their order.
// An error writes nothing here: the queued write that follows reports it.
kk_integer_t kk_net_try_write(kk_box_t owner, kk_bytes_t buf, kk_context_t* ctx) {
  uv_handle_t* h = kk_net_handle(owner, ctx);
  if (h == NULL) return kk_integer_zero;
  kk_ssize_t len = 0;
  const uint8_t* base = kk_bytes_buf_borrow(buf, &len, ctx);
  uv_buf_t bufs[1];
  bufs[0] = uv_buf_init((char*)base, (unsigned int)len);
  int n = uv_try_write((uv_stream_t*)h, bufs, 1);
  return kk_integer_from_int(n < 0 ? 0 : n, ctx);
}

// Write all of `buf` from `offset`. The request holds `buf` until the write callback, which libuv always calls
// (with UV_ECANCELED if the handle is closed first); cancelation only detaches the Koka callback.
kk_std_core_exn__error kk_net_write(kk_box_t owner, kk_bytes_t buf, kk_integer_t offset, kk_function_t cb, kk_context_t* ctx) {
  uv_handle_t* h = kk_net_handle(owner, ctx);
  if (h == NULL) {
    kk_bytes_drop(buf, ctx);
    kk_function_drop(cb, ctx);
    return kk_error_from_uv_errno(UV_EBADF, ctx);
  }
  kk_net_req_t* r;
  int err = kk_net_req_create(cb, &r, ctx);
  if (err != 0) { kk_bytes_drop(buf, ctx); return kk_error_from_uv_errno(err, ctx); }
  r->buf = buf;
  kk_ssize_t len = 0;
  const uint8_t* base = kk_bytes_buf_borrow(r->buf, &len, ctx);
  kk_ssize_t skip = kk_integer_clamp_ssize_t(offset, ctx);
  if (skip < 0 || skip > len) skip = len;
  uv_buf_t bufs[1];
  bufs[0] = uv_buf_init((char*)base + skip, (unsigned int)(len - skip));
  err = uv_write(&r->u.write, (uv_stream_t*)h, bufs, 1, &kk_net_write_cb);
  if (err != 0) { kk_net_req_free(r, ctx); return kk_error_from_uv_errno(err, ctx); }
  return kk_result_uv_req_dispose0((uv_req_t*)r, ctx);
}

static void kk_net_shutdown_cb(uv_shutdown_t* req, int status) {
  ((kk_net_req_t*)req)->status = status;
  kk_uv_req_callback((uv_req_t*)req, &kk_net_status_call);
}

kk_std_core_exn__error kk_net_shutdown(kk_box_t owner, kk_function_t cb, kk_context_t* ctx) {
  uv_handle_t* h = kk_net_handle(owner, ctx);
  if (h == NULL) { kk_function_drop(cb, ctx); return kk_error_from_uv_errno(UV_EBADF, ctx); }
  kk_net_req_t* r;
  int err = kk_net_req_create(cb, &r, ctx);
  if (err != 0) return kk_error_from_uv_errno(err, ctx);
  err = uv_shutdown(&r->u.shutdown, (uv_stream_t*)h, &kk_net_shutdown_cb);
  if (err != 0) { kk_net_req_free(r, ctx); return kk_error_from_uv_errno(err, ctx); }
  return kk_result_uv_req_dispose0((uv_req_t*)r, ctx);
}


//---------------------------------------
// listen and accept
//---------------------------------------

// Accept the connection libuv has ready on `server`.
static kk_std_core_exn__error kk_net_accept_now(uv_stream_t* server, kk_context_t* ctx) {
  uv_tcp_t* c;
  int err = kk_net_tcp_alloc(server->loop, sizeof(uv_tcp_t), &c, ctx);
  if (err == 0) {
    err = uv_accept(server, (uv_stream_t*)c);
    if (err != 0) kk_net_handle_close((uv_handle_t*)c);
  }
  if (err != 0) return kk_error_from_uv_errno(err, ctx);
  uv_tcp_nodelay(c, 1);
  return kk_result_ok(kk_net_owner_box((uv_handle_t*)c, ctx), ctx);
}

static void kk_net_connection_cb(uv_stream_t* server, int status) {
  kk_net_listener_t* l = (kk_net_listener_t*)server;
  uv_handle_t* h = (uv_handle_t*)server;
  kk_context_t* ctx = kk_get_context();
  if (h->data == NULL) {
    if (status == 0) l->pending = true;   // accepted by the next `accept`
    return;
  }
  kk_std_core_exn__error arg = (status < 0 ? kk_error_from_uv_errno(status, ctx) : kk_net_accept_now(server, ctx));
  kk_function_call_error(kk_net_take_callback(h, ctx), arg, ctx);
}

// Bind to a numeric address and listen; the result is the listener.
kk_std_core_exn__error kk_net_listen(kk_uv_loop_t loop, kk_string_t ip, int32_t port, int32_t backlog, kk_context_t* ctx) {
  struct sockaddr_storage addr;
  int err = kk_net_parse_addr(ip, port, &addr, ctx);
  if (err != 0) return kk_error_from_uv_errno(err, ctx);
  uv_tcp_t* t;
  err = kk_net_tcp_alloc(kk_uv_loop(loop, ctx), sizeof(kk_net_listener_t), &t, ctx);
  if (err != 0) return kk_error_from_uv_errno(err, ctx);
  err = uv_tcp_bind(t, (const struct sockaddr*)&addr, 0);
  if (err == 0) err = uv_listen((uv_stream_t*)t, backlog, &kk_net_connection_cb);
  if (err != 0) { kk_net_handle_close((uv_handle_t*)t); return kk_error_from_uv_errno(err, ctx); }
  return kk_result_ok(kk_net_owner_box((uv_handle_t*)t, ctx), ctx);
}

// Accept the next connection: at once if one is pending, otherwise when it arrives.
kk_std_core_exn__error kk_net_accept(kk_box_t owner, kk_function_t cb, kk_context_t* ctx) {
  uv_handle_t* h = kk_net_handle(owner, ctx);
  int err = (h == NULL ? UV_EBADF : (h->data != NULL ? UV_EBUSY : 0));
  if (err != 0) { kk_function_drop(cb, ctx); return kk_error_from_uv_errno(err, ctx); }
  kk_net_listener_t* l = (kk_net_listener_t*)h;
  if (l->pending) {
    l->pending = false;
    kk_function_call_error(cb, kk_net_accept_now((uv_stream_t*)h, ctx), ctx);
    return kk_result_uv_handle_dispose(h, NULL, &kk_net_nothing_dispose, ctx);   // done: nothing to cancel
  }
  h->data = kk_datatype_as_ptr(cb, ctx);
  return kk_result_uv_handle_dispose(h, NULL, &kk_net_wait_dispose, ctx);
}
