/*---------------------------------------------------------------------------
  Copyright 2018-2026, Tim Whiting, Microsoft Research, Daan Leijen

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

/* Asynchronous primitives.

This module is based closely on [@Leijen:async] and aims to have robust and composable asynchronous
primitives. In particular, any outstanding asynchronous operation can be canceled (through `cancel-outstanding`)
within a certain cancelation scope which allows for composable primitives like `timeout` and `interleave`.

# Cancelation

When calling `cancel-outstanding`, it cancels any outstanding async operations
in the current cancelation scope and any of its child scopes.
Some reasons for cancelation:
 - returning normally, cancelation prevents dangling callbacks
 - returning abnormally (e.g. an exception), we cancel any pending callbacks
 - within a `firstof`, we have decided to cancel all remaining strands after
   the first is one completes

After `cancel-outstanding` is called, the caller continues as normal -
calling `cancel-oustanding` simply returns `()`.

The way that cancelation is observed is that all outstanding async operaions in
the cancelation scope receive a `Cancel` result instead of a `Result` (or `Exception`).
Aside from low-level code, a user won't observe this as the abstractions
awaiting a result automatically use `discontinue()` when `Cancel` a result
is given.

We use a separate effect `:discontinue` instead of an exception since it
is intended that a `discontinue` is never handled and always discontinues
a stsrand. Of course, `finally` blocks still execute so external resources
can be released properly.

# References

~ Bibliography { caption:"0" }
~~ BibItem { #Leijen:async; bibitem-label:"[1]"; searchterm:"Leijen+Daan+Structured+Asynchrony+with+Algebraic+Effects" }
Daan Leijen.
_Structured Asynchrony with Algebraic Effects_.
Microsoft Research technical report MSR-TR-2017-21, May 2017.
[pdf](https://www.microsoft.com/en-us/research/wp-content/uploads/2017/05/asynceffects-msr-tr-2017-21.pdf)
~~
~
\/
*/
module async/async

import std/num/int64
import std/core/undiv
import std/core/unsafe
import std/num/float64
import std/time/duration
import std/data/imap
import async/internal

import async/api/evloop
  [host=libc|jsnode]    async/api/uv/evloop        // libuv for C or node for javascript
  [host=jsweb|wasmweb]  async/api/web/evloop       // javascript or wasm (emscripten) in a browser
  // todo: wasm standalone using wasi


pub effect discontinue
  // Internal: The current strand of execution is canceled
  final ctl discontinue() : a

// The asynchronous effect is composed of four primitive effects.
// `:async-await` allows awaiting asynchronous operations,
// `:async-cancel` allows cancelation of outstanding asynchronous operations,
// `:async-ioc` allows execution of linear I/O (`:ioc`) at the handler scope,
// and `:discontinue` discontinues any running strand (using `final ctl`).
pub alias async = <async-await,async-ioc,async-cancel,discontinue>

// Cancel the current cancelation scope (see `cancelation-scope`): its outstanding operations, including those of interleaved strands, and every later await in it.
pub fun cancel-outstanding()
  cancel-scope(async-scope)

// Is the current cancelation canceled?
pub fun is-canceled()
  is-scope-canceled(async-scope)

// Perform a stateful operation in the outer async handler.
pub fun async-st(action: () -> st<global> a): async a
  async-ioc(action)

// Show an await result
pub fun await-result/show(r: await-result<a>, ?show : a -> string) : string
  match r
    Cancel         -> "Cancel"
    Exception(exn) -> "Exception(" ++ exn/show(exn) ++ ")"
    Result(x)      -> "Result(" ++ x.show ++ ")"


// ----------------------------------------------------------------------------
// Asynchronous timeout and waiting
// ----------------------------------------------------------------------------

// Wait (asynchronously) for `secs` seconds as a `:double`.
// Use `yield()` to yield to other asynchronous operations.
pub fun float/wait( secs : float64 ) : async ()
  wait(secs.duration)

// Wait (asynchronously) for optional `secs` seconds `:duration` (`= 0.seconds` or `100.milli-seconds`).
// Use `yield()` to yield generally to other asynchronous operations.
pub fun duration/wait( secs : duration = zero ) : async ()
  val msecs = max(zero:int64,secs.milli-seconds.int64)
  await-error("wait " ++ secs.show) fn(evloop,resume)                   // ignore errors; we assume timeouts always work
    timer-setup(evloop,msecs,fn() resume(()))
  ()

// Yield to other asynchronous operations. Same as `wait(0)`.
pub fun yield() : async ()
  duration/wait()


// ----------------------------------------------------------------------------
// Await wrappers
// ----------------------------------------------------------------------------

// Convenience function for awaiting a zero argument callback that never fails
fun await0-noexn( label : string = "", setup : (resume : () -> ioc () ) -> ioc () ) : async ()
  await1-noexn(label) fn(resume) setup(fn() resume(()))

// Convenience function for awaiting a single argument callback that never fails
pub fun await1-noexn( label : string = "", setup : (resume : (a) -> ioc () ) -> ioc () ) : async a
  await-noexn(label) fn(_evloop,resume){ setup(resume); (fn() {}) }

// Convenience function for async functions where the setup cannot fail. In that case
// the result will never be an error.
pub fun await-noexn( label : string = "", setup : (evloop : event-loop, resume : (a) -> ioc ()) -> ioc dispose-fn ) : async a
  val res = setup/await-error( label, fn(evloop,resume) setup(evloop,resume).Ok )
  match res
    Ok(x)      -> x
    Error(exn) -> impossible("unexpected exception returned from async await: " ++ show(exn))


// Await a zero argument callback.
pub fun await0( label : string = "", setup : (resume : () -> ioc () ) -> ioc error<dispose-fn> ) : <async,exn> ()
  await1(label) fn(resume) setup(fn() resume(()))

// Await a single argument callback.
pub fun await1( label : string = "", setup : (resume : (a) -> ioc () ) -> ioc error<dispose-fn> ) : <async,exn> a
  setup/await(label) fn(_evloop,resume) setup(fn(x) resume(Ok(x)))

// Await with the exception effect
pub fun setup/await( label : string = "", setup : (evloop : event-loop, resume : error<a> -> ioc ()) -> ioc error<dispose-fn> ) : <async,exn> a
  await-error1(label,setup).untry

// Primitive await: call `setup` to set up an asynchronous callback with the host platform.
// The setup is passed the eventloop of the async handler, and a `resume` function
// that takes an `:await-result`: a cancelation, exception, or regular result.
// The `setup` function returns either an error, or a `dispose` funcion that is invoked on cancellation
// to dispose of any resources (see the implementation of `wait`).
// The `resume` is invoked exactly once (either on the async completion callback, or on cancelation)
pub fun setup/await-error( label : string, setup : (evloop : event-loop, resume : (a) -> ioc ()) -> ioc error<dispose-fn> ) : async error<a>
  val res = checked-await(fn(evloop,resume) { setup(evloop, fn(res) resume(Result(res),True)) }, label)
  res.error


pub fun setup/await-error1( label : string, setup : (evloop : event-loop, resume : error<a> -> ioc ()) -> ioc error<dispose-fn> ) : async error<a>
  val res = checked-await(fn(evloop,resume) { setup(evloop, fn(eres) resume(eres.await-result,True)) }, label)
  res.error

// An await in a canceled scope returns `Cancel` without starting its request.
fun checked-await( setup : await-setup<a>, label : string ) : <async-await,async-cancel> await-result<a>
  if is-canceled() then Cancel else do-await(setup, async-scope, label)

fun error/await-result( res : error<a> ) : await-result<a>
  match res
    Error(exn)     -> Exception(exn)
    Ok(value)      -> Result(value)

fun await-result/error( res : await-result<a>, ?label : string ) : <async-cancel,discontinue> error<a>
  match res
    Result(value)  -> Ok(value)
    Exception(exn) -> Error(exn)
    Cancel         -> deliver-cancel()

// Deliver a cancelation: the rest of the strand in its canceled scopes is release code, which runs in their parent scopes.
pub fun deliver-cancel() : <async-cancel,discontinue> a
  release-scope(async-scope)
  discontinue()

extend type exception-info
  ExnSync

pub fun do-sync( action : (evloop : event-loop) -> ioc error<()>, label : string = "" ) : <exn,async> ()
  val res = checked-await(fn(evloop,resume) {
                        match action(evloop)
                          Error(err) -> Error(err)
                          Ok(_)      -> Error(Exception("do-sync",ExnSync))
                    }, label)
  match res
    Exception(Exception(_,ExnSync)) -> ()
    _ -> res.error.untry




// ----------------------------------------------------------------------------
// Default async handler
// ----------------------------------------------------------------------------

fun noop(): ()
   ()

// The main async handler keeps the outstanding "callbacks" as `:await-resumption`s.
// This is used for cancelation and debugging. The scope of any await resumption
// is always a unique (child) scope so can be used to uniquely identify an specific resumption.
type await-resumption
  AwaitResumption<a>( scope : async-scope, label : string, resume : (await-result<a>,bool) -> ioc () )

fun await-resumption/show( AwaitResumption(scope,label,_) ) : string
  label ++ " at " ++ scope.show

// The outer `:async` effect handler. This is automatically applied by the compiler
// around the `main` function if it has an `:async` effect.
// Returns a function that cancels every outstanding await and returns how many there were.
fun async-evloop(evloop : event-loop, action : () -> <async,ioc> () ) : ioc (() -> ioc int)
  // Outstanding async requests, keyed by a unique id in order of creation.
  // A server keeps one outstanding read per connection, so completing an await must not cost O(outstanding).
  val outstanding : ref<global,imap<await-resumption>> = ref(imap/empty)

  // Has the root async-scope been canceled?
  val canceled : ref<global,bool> = ref(False)

  // Schedule an async call for the next evloop iteration (uv_check_t / setImmediate)
  fun schedule( f : () -> ioc () ) : ioc ()
    match immediate-setup(evloop,f)
      Ok    -> ()   // scheduled f to be called
      Error -> f()  // if setup fails we call it immediately

  // Setup a new async await request with a given callback `resume`
  fun setup-await( setup : await-setup<a>, scope : async-scope, label : string, resume : (await-result<a>) -> ioc ()) : ioc ()
    // Each callback gets its own async-scope so we can tell when a given
    // callback can be removed from `outstanding`
    val cscope = new-child-scope-ioc(scope)
    val key = unique()

    // `disposer` holds the dispose function (that releases resources on cancelation)
    val disposer : ref<global,dispose-fn> = ref(noop)

    // True while `setup` runs: a callback invoked synchronously from inside
    // `setup` must not resume yet (that would run the rest of the strand
    // nested inside this `do-await` clause, which loses the continuation when
    // the strand is part of an `interleaved` or `firstof`).
    val in-setup : ref<global,bool> = ref(True)

    // Set once the request is done (or canceled): later callbacks are ignored.
    val finished : ref<global,bool> = ref(False)

    // The resumption callback that is invoked when the async request completes (or on cancelation)
    fun resume-cb( res : await-result<_>, is-done : bool ): ioc ()
      if !finished then ()                                 // late callback after completion or cancelation
      elif !in-setup then schedule(fn() resume-cb(res, is-done))   // completed synchronously: resume from the event loop
      else
        if is-done then
          finished := True
          // `swap` leaves the map unique, so the removal is in place
          outstanding := outstanding.swap(imap/empty).remove(key)
          val dispose = disposer.swap(noop)  // unreference early
          if res.is-cancel then dispose()
        resume(res)

    outstanding := outstanding.swap(imap/empty).insert(key, AwaitResumption(cscope,label,resume-cb))
    val setup-result = setup(evloop,resume-cb)       // primitive setup: registers `resume-cb` as the callback for an async request
    in-setup := False
    match setup-result
      Ok(dispose) -> disposer := dispose
      Error(exn)  -> resume-cb(Exception(exn),True)  // if setup fails, we resume immediately with an exception result

  // Cancel all outstanding async requests that are in `scope`
  // Cancelation runs newest first, and over a snapshot: each canceled await removes itself from `outstanding`.
  fun cancel-outstanding-in-scope( scope : async-scope ) : ioc ()
    val newest-first = (!outstanding).fold([], fn(acc, _, r) Cons(r, acc))
    newest-first.foreach fn(AwaitResumption(await-scope,_label,resume-cb))
      if await-scope <= scope then
        // trace("cancel: " ++ label ++ " at " ++ scope.show)
        resume-cb(Cancel,True)
      // else
      // trace("no cancel: " ++ label ++ " at " ++ scope.show)

  fun run-action()
    with handler<async-await>
      raw ctl do-await(setup,scope,lab)   setup-await(setup, scope, lab, fn(x) rcontext.resume(x) )
      fun no-await(setup,scope,lab,cb)    setup-await(setup, scope, lab, cb )

    with handler<async-ioc>
      fun async-ioc(f)                    f()
      fun async-schedule-ioc(f)           schedule(f)

    with handler<async-cancel>
      val async-scope = root-scope
      fun is-scope-canceled(scope)        (scope==root-scope && !canceled)
      fun release-scope(_scope)           ()
      fun cancel-scope(scope)
        // trace("cancel-scope: " ++ scope.show)
        if scope == root-scope then canceled := True
        cancel-outstanding-in-scope(scope)

    with handler<discontinue>
      final ctl discontinue()
        cancel-outstanding-in-scope(root-scope)
        // trace("discontinue occurred at the toplevel async-scope")

    action()

  run-action()
  fn()
    val n = (!outstanding).size
    cancel-outstanding-in-scope(root-scope)
    n

// The main `:async` handler. Uses "libuv" for the C backend,
// (with a libuv emscripten wrapper for the Wasm Web backend).
// Uses the standard async calls for Javascript (web or Node).
pub fun async( action : () -> <async,ioc> () ) : ioc ()
  val evloop = event-loop-init()
  val cancel-outstanding = async-evloop(evloop,action)
  event-loop-run(evloop)
  if event-loop-runs-to-completion() then drain(evloop,cancel-outstanding)
  event-loop-close(evloop)

// The loop can stop while awaits are outstanding (a callback that never fires); their continuations would then never run, nor would their `finally` clauses.
// Each round resumes every outstanding await with `Cancel` and runs the loop again, since cleanup may itself await; an await started in a round is canceled in the next.
// The drain ends when nothing is outstanding, so it terminates whenever the cleanup code terminates under cancellation.
fun drain( evloop : event-loop, cancel-outstanding : () -> ioc int ) : ioc ()
  if cancel-outstanding() > 0 then
    event-loop-run(evloop)
    drain(evloop,cancel-outstanding)

// The default async handler called from `main`.
pub fun @default-async( action : () -> <async,ioc> () ) : ioc ()
  async(action)


// ----------------------------------------------------------------------------
// Cancelation async-scope
// ----------------------------------------------------------------------------

// A cancelation scope: its identity, and whether it was canceled.
// The flag is a `ref` because every strand of an interleaving carries its own copy of the frame that enters the scope, and all of them must see one cancelation.
abstract value type scope-state
  Scope-state( scope-id : async-scope, canceled : ref<global,bool> )

// Internal: a new child scope of the current scope.
pub fun new-scope-state() : async scope-state
  Scope-state(new-child-scope(async-scope), unsafe-total{ ref(False) })

// Internal: run `action` in the scope `s`.
// Once `s` is canceled, code in it sees the cancelation and its awaits return `Cancel`,
// except release code (after a cancelation was delivered to this frame), which runs in the parent scope so that a `finally` can still await.
// The release flag is a `var`, not part of `s`: it belongs to one strand's frame, while `s` is shared by every strand of an interleaving.
pub fun in-scope( s : scope-state, action : () -> <async|e> a ) : <async|e> a
  var releasing := False
  override handle<async-cancel>(action)
    val async-scope = s.scope-id
    fun is-scope-canceled(scope)
      val canceled = s.canceled
      if scope <= s.scope-id && (unsafe-total{ !canceled }) then
        if releasing then is-scope-canceled(s.scope-id.parent) else True
      else is-scope-canceled(scope)
    fun cancel-scope(scope)
      val canceled = s.canceled
      if scope == s.scope-id then unsafe-total{ canceled := True }
      cancel-scope(scope)
    fun release-scope(scope)
      val canceled = s.canceled
      if scope <= s.scope-id && (unsafe-total{ !canceled }) then releasing := True
      release-scope(scope)

// Set up a new cancelation scope
pub fun cancelation-scope( action : () -> <async|e> a) : <async|e> a
  in-scope(new-scope-state(), action)

// Run an `action` as if it is part of the parent scope
// (so it will be canceled only if the parent scope is canceled)
pub fun in-parent-scope( action : () -> <async|e> a ) : <async|e> a
  override handle<async-cancel>(action)
    val async-scope = async-scope.parent
    fun is-scope-canceled(scope)  is-scope-canceled(scope)
    fun cancel-scope(scope)       cancel-scope(scope)
    fun release-scope(scope)      release-scope(scope)

// Catch a discontinue as a `:maybe`.
// Use with care as cancelation should not be ignored.
pub fun unsafe-uncancel( action : () -> <async|e> a): <async|e> maybe<a>
  override handle(action)
    return(x)               Just(x)
    final ctl discontinue() Nothing



