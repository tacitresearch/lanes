/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The bindings of `native/loop.c`: non-blocking sockets and their readiness, for a loop a thread
runs itself. A socket and a loop are the operating system's numbers for them. -/

namespace PerCore.Sys

/-- What a call that gives a socket or a loop answers when it could not. -/
def failed : UInt32 := 0xFFFFFFFF

/-- What `write` answers for a broken socket. -/
def broken : UInt64 := 0xFFFFFFFFFFFFFFFF

inductive Read where
  | bytes (bytes : ByteArray)
  | again
  | ended
  | broken
  deriving Inhabited

@[extern "lanes_loop_new"]
opaque newLoop : BaseIO UInt32

/-- Run the calling thread on the `index`th CPU the process is allowed. -/
@[extern "lanes_loop_pin"]
opaque pin (index : UInt32) : BaseIO Bool

@[extern "lanes_loop_listen"]
opaque listen (ipv4 : UInt32) (port : UInt16) (backlog : UInt32) : BaseIO UInt32

/-- The next connection waiting, or `failed` when none is. -/
@[extern "lanes_loop_accept"]
opaque accept (listener : UInt32) : BaseIO UInt32

/-- Blocks until connected. -/
@[extern "lanes_loop_connect"]
opaque connect (ipv4 : UInt32) (port : UInt16) : BaseIO UInt32

/-- From now on `wait` reports each time the socket becomes readable or writable. -/
@[extern "lanes_loop_add"]
opaque add (loop socket : UInt32) : BaseIO Bool

@[extern "lanes_loop_close"]
opaque close (socket : UInt32) : BaseIO Unit

/-- Wait at most `timeout_ms` for sockets to become ready; `events` is written over. -/
@[extern "lanes_loop_wait"]
opaque wait (loop : UInt32) (events : ByteArray) (timeout_ms : UInt32) : BaseIO ByteArray

/-- Event `index` of what `wait` gave: the socket's number shifted left by 8, over 1 if it is
readable and 2 if it is writable. -/
@[extern "lanes_loop_event"]
opaque event (events : @& ByteArray) (index : USize) : UInt64

@[extern "lanes_loop_read"]
opaque read (socket : UInt32) (max : USize) : BaseIO Read

/-- How many bytes of `bytes` from `start` the socket took, `0` when it takes none now, or
`broken`. -/
@[extern "lanes_loop_write"]
opaque write (socket : UInt32) (bytes : @& ByteArray) (start : USize) : BaseIO UInt64

/-- Who counts the references to `a`: 0 nobody, for a constant; 1 one thread; 2 threads that
share it, each count then an atomic operation; 3 when `a` is a scalar. -/
@[extern "lanes_loop_owner"]
opaque owner (a : @& NonScalar) : UInt8

end PerCore.Sys
