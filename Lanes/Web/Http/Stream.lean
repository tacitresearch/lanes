/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.ReadRequest
public import Lanes.Web.Http.WireSpec
public import Lanes.Web.Http.Sse

/-!
Streamed responses: the system is asked for each part of its response (`Conn.Action.pull`) and
answers with a typed `Stream.Part` (`.data`, `.event`, `.nothing`, `.finish`, or `.cut`).
-/

@[expose] public section

namespace Lanes.Http

namespace Stream

/-- How the parts of a streamed response are written: as the bytes of a body, or as events
(`Lanes.Web.Http.Sse`). -/
inductive Mode where
  | bytes
  | events
  deriving DecidableEq, Repr

/-- How the system answers a pull. -/
inductive Part where
  | data (bytes : ByteArray)
  | event (e : Sse.Event)
  | nothing
  | finish
  | cut
  deriving DecidableEq, Repr

/-- Whether an answer opens a streamed response, and how:
`Transfer-Encoding: chunked` among its headers, with `Content-Type: text/event-stream` for
events. -/
def mode? (r : Response) : Option Mode :=
  if (headerValues r.headers "transfer-encoding").any (·.toLower == "chunked") then
    some (if (headerValues r.headers "content-type").any (·.toLower.startsWith "text/event-stream")
      then .events else .bytes)
  else none

end Stream

namespace Response

/-- The head of a response whose body comes in parts, each the answer to a pull. -/
def stream (status : Nat := 200) (headers : List (String × String) := []) : Response :=
  { status, headers := ("Transfer-Encoding", "chunked") :: headers }

/-- The head of a stream of events (Server-Sent Events). -/
def events (headers : List (String × String) := []) : Response :=
  stream 200 (("Content-Type", "text/event-stream") :: ("Cache-Control", "no-cache") :: headers)

end Response

end Lanes.Http
