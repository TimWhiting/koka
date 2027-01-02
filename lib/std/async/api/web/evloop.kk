module web/evloop

import std/num/int64

extern import
  c  file "evloop.c"
  js file "evloop.js"

pub extern event-loop-init() : any 
  c "kk_event_loop_init"
  js inline "null" 

pub extern event-loop-run(evloop : any) : ()
  c  "kk_event_loop_run"
  js inline "$std_core_types.Unit"

// Close the loop; it is not run again after this.
pub extern event-loop-close(evloop : any) : ()
  c  inline "kk_box_drop(#1,kk_context())"
  js inline "$std_core_types.Unit"

// Whether `event-loop-run` returns only when the loop has no work left, rather than at once because the host runs the loop.
pub extern event-loop-runs-to-completion() : bool
  c  inline "false"
  js inline "false"

pub extern timer-setup( evloop : any, millisecs : int64, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  c  "kk_timer_setup"
  js "kk_timer_setup" 

// A repeating timer built from one-shot timers: each tick re-arms the next one.
// Disposing cancels the armed timer, and a tick that already fired does not re-arm, so no callback follows the dispose.
pub fun timer-setup-repeat( evloop : any, millisecs : int64, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  val live   = ref(True)
  val armed  = ref(fn() ())
  fun arm() : ioc error<()>
    match timer-setup(evloop, millisecs, fn(){ if !live then { cb(); if !live then arm().ignore } })
      Ok(dispose) -> { armed := dispose; Ok(()) }
      Error(err)  -> Error(err)
  match arm()
    Ok(_)      -> Ok(fn(){ live := False; (!armed)() })
    Error(err) -> Error(err)

pub extern immediate-setup( evloop : any, cb : () -> ioc () ) : ioc error<() -> ioc ()>
  c  "kk_immediate_setup"
  js "kk_immediate_setup"

// Run `cb` soon, after the callbacks deferred before it; `False` if it cannot be queued.
pub extern defer-setup( evloop : any, cb : () -> ioc () ) : ioc bool
  c  "kk_defer_setup"
  js "kk_defer_setup"