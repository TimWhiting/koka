/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// libuv TCP primitives for `std/async/net/tcp` (see `tcp.c`).
//
// A connection or listener is an opaque owner value; `close` (or dropping it) closes the
// handle. Operations that wait take a callback and return a dispose function, as the
// `std/async` primitives do.
module uv/tcp

import std/num/int32
import uv/evloop   // supplies the declarations of `evloop.h` to `tcp.c`

extern import
  c file "tcp.c"

pub extern resolve-setup( ^evloop : any, host : string, passive : bool, cb : error<list<string>> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_resolve"

pub extern connect-setup( ^evloop : any, ip : string, port : int32, cb : error<any> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_connect"

// The next chunk read; empty bytes at end of stream.
pub extern read-setup( ^h : any, cb : error<bytes> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_read"

// As much of `b` as the socket takes without waiting: the number of bytes written.
pub extern try-write( ^h : any, ^b : bytes ) : ioc int
  c "kk_net_try_write"

// Write `b` from `offset`.
pub extern write-setup( ^h : any, b : bytes, offset : int, cb : error<()> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_write"

pub extern shutdown-setup( ^h : any, cb : error<()> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_shutdown"

pub extern listen( ^evloop : any, ip : string, port : int32, backlog : int32 ) : ioc error<any>
  c "kk_net_listen"

pub extern accept-setup( ^h : any, cb : error<any> -> ioc () ) : ioc error<() -> ioc ()>
  c "kk_net_accept"

pub extern close( ^h : any ) : ioc ()
  c "kk_net_close"

pub extern is-closed( ^h : any ) : ioc bool
  c "kk_net_is_closed"

// "ip:port" of the local end, or of the peer.
pub extern name( ^h : any, peer : bool ) : ioc string
  c "kk_net_name"

pub extern local-port( ^h : any ) : ioc int32
  c "kk_net_local_port"
