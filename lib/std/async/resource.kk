/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

/* Resource scopes that are safe under multi-shot resumptions and concurrent strands.

A `with-resource` scope holds at most one live acquisition, shared by every branch inside it.
A branch enters the scope when a continuation captured inside it is resumed a second or later time,
and leaves it by returning, by raising, or by being finalized without being resumed.
The first branch to enter after a release acquires again; the last branch to leave releases.
*/
module async/resource

import std/core/undiv
import std/core/unsafe
import async/async
import async/promise

// The protocol state of a scope, shared by every branch in it.
// A branch that enters while an acquisition or a release is in flight waits for it to complete, then retries;
// without the waiting states two strands entering while an acquisition awaits would both acquire.
type scope-state
  Closed
  Opening( done : promise<()> )
  Open( live : int )
  Closing( done : promise<()> )

// The current acquisition of a `with-resource` scope.
// A continuation captured before a release and resumed after it sees the acquisition made when it re-entered, not the released one.
abstract value struct resource<h>( current-ref : ref<global,h> )

// The acquisition that is live in the resource's scope.
pub fun resource/current( r : resource<h> ) : h
  val cur = r.current-ref
  unsafe-total{ !cur }

// Acquire a resource with `acquire`, run `action` with it, and `release` it when the last branch leaves the scope.
// Acquisitions and releases alternate, and at most one acquisition is live:
// a branch that enters while an acquisition is live shares it, and one that enters after the release acquires again.
// The state and the acquisition are `ref`s rather than `var`s, since a `var` is restored to its captured value on each resumption and every branch must see the same ones.
// `acquire` and `release` perform no user effects: a multi-shot handler outside the scope could resume a continuation captured inside them twice, and both copies would finish the same acquisition or release.
// Only the event loop resumes their awaits, and it resumes each at most once.
pub fun with-resource( acquire : () -> <async,io> h, release : h -> <async,io> (), action : (r : resource<h>) -> <async,io|e> a ) : <async,io|e> a
  val h0  = acquire()
  val cur = unsafe-total{ ref(h0) }
  val st  = unsafe-total{ ref(Open(1)) }
  with finally
    leave(st, cur, release)
  with initially fn(i)
    if i > 0 then enter(st, cur, acquire)
  action(Resource(cur))

fun state( st : ref<global,scope-state> ) : scope-state
  unsafe-total{ !st }

fun set-state( st : ref<global,scope-state>, s : scope-state ) : ()
  unsafe-total{ st := s }

fun enter( st : ref<global,scope-state>, cur : ref<global,h>, acquire : () -> <async,io> h ) : <async,io> ()
  match state(st)
    Open(n) -> set-state(st, Open(n + 1))
    Closed  ->
      val done = promise()
      set-state(st, Opening(done))
      with finally
        // a failed acquisition leaves the scope closed; waiters retry either way
        match state(st)
          Opening -> set-state(st, Closed)
          _       -> ()
        done.try-resolve(()).ignore
      val h = acquire()
      unsafe-total{ cur := h }
      set-state(st, Open(1))
    Opening(done) ->
      done.await
      enter(pretend-decreasing(st), cur, acquire)
    Closing(done) ->
      done.await
      enter(pretend-decreasing(st), cur, acquire)

fun leave( st : ref<global,scope-state>, cur : ref<global,h>, release : h -> <async,io> () ) : <async,io> ()
  match state(st)
    Open(n) | n > 1 -> set-state(st, Open(n - 1))
    _ ->
      val done = promise()
      set-state(st, Closing(done))
      with finally
        // a release that raises still counts as released
        set-state(st, Closed)
        done.try-resolve(()).ignore
      release(unsafe-total{ !cur })
