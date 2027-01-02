/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

/* Asynchronous TCP.

Every operation is at most one await: `read` waits for the next chunk, `accept` for the next connection, and `connect`, `write` and `shutdown` for their request; a write the socket takes at once does not wait.
Nothing is buffered on our side: data no one reads stays in the kernel, which holds back the peer, and connections no one accepts stay in the listen backlog.
A canceled `read` or `accept` loses nothing.

Listeners and connections are resources: `scoped/tcp-listen`, `scoped/tcp-connect` and `scoped/accept` close them when the last branch leaves the scope.
The unscoped operations return values that must be closed with `close`; dropping one also closes it, but that is a safety net, not the way to release it.

Currently only supported on the C backend with libuv.
*/
module async/net/tcp

import std/core/undiv
import std/num/int32
import async/internal
import async/async
import async/resource

import async/api/tcp
  [host=libc] async/api/uv/tcp

// A TCP connection.
abstract struct tcp
  h : any
  ended : ref<global,bool>   // `read` returned end of stream
  local : string
  peer : string

// A listening TCP socket.
abstract struct listener
  h : any
  port : int

// Diagnostic description: local and remote address.
pub fun tcp/show( c : tcp ) : string
  "tcp " ++ c.local ++ " -> " ++ c.peer

pub fun listener/show( l : listener ) : string
  "tcp listener on port " ++ l.port.show

// The local address of a connection, as `ip:port`.
pub fun tcp/local-address( c : tcp ) : string
  c.local

// The peer's address, as `ip:port`.
pub fun tcp/peer-address( c : tcp ) : string
  c.peer

//-----------------------------------
// connections
//-----------------------------------

// Resolve `host` to numeric IPv4 and IPv6 addresses, in the resolver's order of preference.
// An empty `host` with `passive` resolves to the wildcard addresses.
pub fun resolve( host : string, passive : bool = False ) : <async,exn> list<string>
  await("tcp-resolve " ++ host) fn(evloop, resume)
    resolve-setup(evloop, host, passive, resume)

fun wrap( h : any ) : async tcp
  async-ioc
    Tcp(h, ref(False), name(h, False), name(h, True))

fun connect-ip( ip : string, port : int ) : <async,exn> tcp
  val h = await("tcp-connect " ++ ip) fn(evloop, resume)
    connect-setup(evloop, ip, port.int32, resume)
  wrap(h)

// Try each address in turn; raise the last address's error if none accepts.
fun connect-first( ips : list<string>, port : int ) : <async,exn> tcp
  match ips
    Nil -> throw("no address")
    Cons(ip, Nil) -> connect-ip(ip, port)
    Cons(ip, rest) ->
      val attempt = try{ connect-ip(ip, port) }
      match attempt
        Ok(c) -> c
        Error(_) -> connect-first(rest, port)

// Connect to `host` (a name or a numeric address) on `port`.
pub fun tcp-connect( host : string, port : int ) : <async,exn> tcp
  with try-exn-prepend("tcp-connect " ++ host ++ ":" ++ port.show)
  connect-first(resolve(host), port)

// Connect to `host` on `port` and pass the connection to `action` as a resource.
// The connection is closed when the last branch of `action` leaves; a branch that re-enters after the close connects again.
pub fun scoped/tcp-connect( host : string, port : int, action : (c : resource<tcp>) -> <async,exn|e> a ) : <async,exn|e> a
  with-resource({ tcp-connect(host, port) }, fn(c) c.close, action)

// Read the next chunk of data as it arrives; returns empty bytes at end of stream (after the peer's `shutdown` or close), and again on every later read.
// Raises on a connection error or if the connection was closed locally.
// Only one strand may read a connection at a time.
pub fun tcp/read( c : tcp ) : <async,exn> bytes
  if async-st(fn() !c.ended) then return bytes/empty
  val r = setup/await-error1("tcp-read") fn(_evloop, resume)
    read-setup(c.h, resume)
  match r
    Ok(b) ->
      if b.is-empty then async-st{ set(c.ended, True) }
      b
    Error(e) ->
      if async-ioc(fn() is-closed(c.h)) then throw("tcp read: connection closed")
      else throw-exn(e)

// Write all of `b`; returns once libuv has handed the data to the operating system.
// Concurrent writes are sent in the order they were issued.
// A write the socket takes at once (a small response, usually) needs no await.
pub fun tcp/write( c : tcp, b : bytes ) : <async,exn> ()
  val n = async-ioc{ try-write(c.h, b) }
  if n < b.length then
    await("tcp-write") fn(_evloop, resume)
      write-setup(c.h, b, n, resume)

// Half-close: send end of stream to the peer after pending writes; reading continues.
pub fun tcp/shutdown( c : tcp ) : <async,exn> ()
  await("tcp-shutdown") fn(_evloop, resume)
    shutdown-setup(c.h, resume)

// Close the connection. Pending writes and a pending `read` raise an exception. Closing twice is allowed.
pub fun tcp/close( c : tcp ) : async ()
  async-ioc{ close(c.h) }

pub fun resource/read( c : resource<tcp> ) : <async,exn> bytes
  c.current.read

pub fun resource/write( c : resource<tcp>, b : bytes ) : <async,exn> ()
  c.current.write(b)

pub fun resource/shutdown( c : resource<tcp> ) : <async,exn> ()
  c.current.shutdown

//-----------------------------------
// listeners
//-----------------------------------

// Connections the kernel queues for a listener before `accept` takes them.
// It is not a parameter: an optional one would make `tcp-listen` and `scoped/tcp-listen` overlap at three arguments, so the listener's type in `with l <- tcp-listen(..)` could not be inferred.
val listen-backlog = 511

// Listen on `host` (a name or a numeric address; empty for all interfaces) and `port` (0 picks a free port, see `local-port`).
pub fun tcp-listen( host : string, port : int ) : <async,exn> listener
  with try-exn-prepend("tcp-listen " ++ host ++ ":" ++ port.show)
  val ip = match resolve(host, True)
    Cons(a, _) -> a
    Nil -> throw("no address")
  val h = await("tcp-listen") fn(evloop, resume)
    // binding is synchronous: complete the await right away
    resume(listen(evloop, ip, port.int32, listen-backlog.int32))
    Ok(fn() ())
  val bound = async-ioc{ tcp/local-port(h) }
  Listener(h, bound.int)

// Listen on `host` and `port` and pass the listener to `action` as a resource.
// The listener is closed when the last branch of `action` leaves; a branch that re-enters after the close listens again, on the port it was first bound to.
pub fun scoped/tcp-listen( host : string, port : int, action : (l : resource<listener>) -> <async,exn|e> a ) : <async,exn|e> a
  val bound : ref<global,int> = async-st{ ref(port) }
  fun listen-again()
    val l = tcp-listen(host, async-st{ !bound })
    async-st{ bound := l.local-port }
    l
  with-resource(listen-again, fn(l) l.close, action)

// The port the listener is bound to.
pub fun listener/local-port( l : listener ) : int
  l.port

pub fun resource/local-port( l : resource<listener> ) : int
  l.current.port

// Wait for the next incoming connection. Raises if the listener is closed.
pub fun listener/accept( l : listener ) : <async,exn> tcp
  val r = setup/await-error1("tcp-accept") fn(_evloop, resume)
    accept-setup(l.h, resume)
  match r
    Ok(h) -> wrap(h)
    Error(e) ->
      if async-ioc(fn() is-closed(l.h)) then throw("tcp accept: listener closed")
      else throw-exn(e)

pub fun resource/accept( l : resource<listener> ) : <async,exn> tcp
  l.current.accept

// Accept the next connection and run `action` with it; the connection is closed when `action` returns, raises or is finalized.
// An accepted connection cannot be made again, so it is not a `resource`: a continuation resumed into `action` after the close sees a closed connection, whose operations raise.
pub fun scoped/accept( l : resource<listener>, action : (c : tcp) -> <async,exn|e> a ) : <async,exn|e> a
  val c = l.accept
  with finally { c.close }
  action(c)

// Stop listening. A pending `accept` raises; connections already accepted stay open.
pub fun listener/close( l : listener ) : async ()
  async-ioc{ close(l.h) }
