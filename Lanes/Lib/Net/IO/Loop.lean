/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.System.IO
public import Lanes.Lib.Time.IO.Clock

/-!
The bindings of `native/loop.c`: non-blocking TCP sockets and their readiness, for a loop a
thread runs itself, and a pipe one thread gives sockets to another through. A socket and a loop
are the operating system's numbers for them. No call here waits but `wait`, and none allocates
but `read`, `peer` and `wait`'s first.
-/

@[expose] public section

namespace Lanes.Loop

/-- What a call that gives a socket or a loop answers when it could not. -/
def failed : UInt32 := 0xFFFFFFFF

/-- What `receive` answers when no socket waits and the pipe's writing end is closed. -/
def ended : UInt32 := 0xFFFFFFFD

/-- What `write` and `pipe` answer for a broken socket and for no pipe. -/
def broken : UInt64 := 0xFFFFFFFFFFFFFFFF

inductive Read where
  | bytes (bytes : ByteArray)
  /-- Nothing is there to read yet. -/
  | again
  /-- The peer sends no more. -/
  | ended
  | broken
  deriving Inhabited

@[extern "lanes_loop_new"]
opaque new : BaseIO UInt32

/-- The CPUs the process may run on, whichever thread asks. -/
@[extern "lanes_loop_cpus"]
opaque cpus : BaseIO UInt32

/-- The CPUs the calling thread may run on: one on a thread `pin` pinned. -/
@[extern "lanes_loop_thread_cpus"]
opaque threadCpus : BaseIO UInt32

/-- Let the calling thread run on every CPU the process may. A thread inherits the CPUs of the
thread that started it, so one a pinned core starts calls this first. -/
@[extern "lanes_loop_unpin"]
opaque unpin : BaseIO Unit

/-- Raise the process's limit of open files to the most it may have. -/
@[extern "lanes_loop_files"]
opaque files : BaseIO Unit

/-- Run the calling thread on the `index`th CPU the process is allowed, counted round. -/
@[extern "lanes_loop_pin"]
opaque pin (index : UInt32) : BaseIO Bool

/-- A listening IPv4 socket. -/
@[extern "lanes_loop_listen"]
opaque listen (ipv4 : UInt32) (port : UInt16) (backlog : UInt32) : BaseIO UInt32

/-- Whether this platform supports `SO_REUSEPORT` (true on Linux/macOS/BSD, false on Windows). -/
@[extern "lanes_loop_supports_reuseport"]
opaque supportsReusePort : BaseIO Bool

/-- A listening IPv4 socket with `SO_REUSEPORT`; returns `failed` on platforms without it. -/
@[extern "lanes_loop_listen_reuseport"]
opaque listenReusePort (ipv4 : UInt32) (port : UInt16) (backlog : UInt32) : BaseIO UInt32

/-- A listening socket on a 4-byte IPv4 or 16-byte IPv6 address (dual-stack on IPv6). -/
@[extern "lanes_loop_listen_addr"]
opaque listenAddr (address : @& ByteArray) (port : UInt16) (backlog : UInt32) : BaseIO UInt32

@[extern "lanes_loop_port"]
opaque port (socket : UInt32) : BaseIO UInt16

/-- The peer's address: 4 bytes, 16 for IPv6, none if it cannot be told. -/
@[extern "lanes_loop_peer"]
opaque peer (socket : UInt32) : BaseIO ByteArray

/-- What `accept` answers when the system could not give a connection. -/
def unaccepted : UInt32 := 0xFFFFFFFE

/-- The next connection waiting, `failed` when none is, or `unaccepted`. -/
@[extern "lanes_loop_accept"]
opaque accept (listener : UInt32) : BaseIO UInt32

/-- A pipe: its reading end in the low 32 bits and its writing end above, or `broken`. -/
@[extern "lanes_loop_pipe"]
opaque pipe : BaseIO UInt64

/-- Whether the pipe, by its writing end, took `socket`. -/
@[extern "lanes_loop_give"]
opaque give (pipe socket : UInt32) : BaseIO Bool

/-- The next socket given through the pipe, by its reading end: `failed` when none waits, or
`ended`. -/
@[extern "lanes_loop_receive"]
opaque receive (pipe : UInt32) : BaseIO UInt32

/-- Start connecting to an address of 4 bytes, or 16 for IPv6. The socket is writable once it is
connected; a write before that may say it is broken. -/
@[extern "lanes_loop_connect"]
opaque connect (address : @& ByteArray) (port : UInt16) : BaseIO UInt32

/-- From now on `wait` reports each time the socket becomes readable or writable. -/
@[extern "lanes_loop_add"]
opaque add (loop socket : UInt32) : BaseIO Bool

/-- Write no more: the peer reads the end after what was written. -/
@[extern "lanes_loop_shutdown"]
opaque shutdown (socket : UInt32) : BaseIO Unit

@[extern "lanes_loop_close"]
opaque close (socket : UInt32) : BaseIO Unit

/-- Wait at most `timeout_ms` for sockets to become ready; `events` is written over. -/
@[extern "lanes_loop_wait"]
opaque wait (loop : UInt32) (events : ByteArray) (timeout_ms : UInt32) : BaseIO ByteArray

/-- Event `index` of what `wait` gave: the socket's number shifted left by 8, over 1 if it is
readable, 2 if it is writable, and 4 if it failed or its peer sends no more. One that hung up
is readable too: a read finds its end after what is left. -/
@[extern "lanes_loop_event"]
opaque event (events : @& ByteArray) (index : USize) : UInt64

@[extern "lanes_loop_read"]
opaque read (socket : UInt32) (max : USize) : BaseIO Read

/-- How many bytes of `bytes` from `start` the socket took, `0` when it takes none now, or
`broken`. -/
@[extern "lanes_loop_write"]
opaque write (socket : UInt32) (bytes : @& ByteArray) (start : USize) : BaseIO UInt64

/-- Event loop, non-blocking socket, pipe, and clock operations used by the serving path.
`Ops.real` binds the OS calls (`native/loop.c`, `IO.monoMsNow`, `Clock.wallMs`); deterministic
simulation tests supply a virtual in-memory implementation. -/
structure Ops where
  new : BaseIO UInt32
  pin : UInt32 → BaseIO Bool
  add : UInt32 → UInt32 → BaseIO Bool
  wait : UInt32 → ByteArray → UInt32 → BaseIO ByteArray
  event : ByteArray → USize → UInt64
  read : UInt32 → USize → BaseIO Read
  write : UInt32 → ByteArray → USize → BaseIO UInt64
  shutdown : UInt32 → BaseIO Unit
  close : UInt32 → BaseIO Unit
  connect : ByteArray → UInt16 → BaseIO UInt32
  accept : UInt32 → BaseIO UInt32
  peer : UInt32 → BaseIO ByteArray
  pipe : BaseIO UInt64
  give : UInt32 → UInt32 → BaseIO Bool
  receive : UInt32 → BaseIO UInt32
  monoMsNow : BaseIO Nat
  wallMs : IO Nat

def Ops.real : Ops := {
  new := Loop.new
  pin := Loop.pin
  add := Loop.add
  wait := Loop.wait
  event := Loop.event
  read := Loop.read
  write := Loop.write
  shutdown := Loop.shutdown
  close := Loop.close
  connect := Loop.connect
  accept := Loop.accept
  peer := Loop.peer
  pipe := Loop.pipe
  give := Loop.give
  receive := Loop.receive
  monoMsNow := IO.monoMsNow
  wallMs := Lanes.Clock.wallMs
}

end Lanes.Loop
