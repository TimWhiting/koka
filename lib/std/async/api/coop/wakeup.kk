/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Cooperative (single-threaded) wakeup for `std/async`.
module async/api/coop/wakeup

// One loop, no threads: a wakeup is delivered at once.
// A single strand step both removes a wakeup and posts it, so a cancelled waiter never has one in flight, and `cancel` has nothing to do.
pub value struct wakeup<a>( resume : (a) -> ioc () )

pub fun wakeup( evloop : any, resume : (a) -> ioc (), lost : (a) -> ioc () ) : ioc wakeup<a>
  Wakeup(resume)

pub fun wakeup/post( w : wakeup<a>, value : a ) : ioc ()
  (w.resume)(value)

pub fun wakeup/drop( w : wakeup<a> ) : ioc ()
  ()

pub fun wakeup/cancel( w : wakeup<a> ) : ioc ()
  ()
