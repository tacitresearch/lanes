/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.ReadRequest
public import Lanes.Web.Http.WireSpec

/-!
Streamed bodies: the system is handed a request that streams by its head, then each piece of its
body, and is asked for each part of its response (`Conn.Action.piece`, `Conn.Action.pull`).

- A **piece** is answered to say the system has taken it: `503` asks for it again later, any
  other status of 300 or more refuses the rest of the body.
- A **pull** is answered with a part (`Response.part`), with nothing yet (`Response.nothing`), or
  with the end (`Response.finished`).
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
  /-- Nothing yet: the connection asks again after `poll_ms`. -/
  | nothing
  | finish
  /-- The response cannot go on: the connection closes without its last chunk, so the client
  sees it cut short. -/
  | cut
  deriving DecidableEq, Repr

/-- Whether a pull response carries SSE event metadata (`event`, `event-id`, `retry`, or
`content-type: text/event-stream`), distinguishing an empty-data or retry-only event from
`Response.nothing`. -/
private def hasEventMeta (r : Response) : Bool :=
  (r.header? "event").isSome || (r.header? "event-id").isSome || (r.header? "retry").isSome
    || (r.header? "content-type").any (·.toLower.startsWith "text/event-stream")

@[no_expose] def part (r : Response) : Part :=
  if r.status == 204 then .finish
  else if r.status == 503 || r.status == 504 then .nothing
  else if 200 ≤ r.status && r.status < 300 then
    if r.body.isEmpty && !hasEventMeta r then .nothing else .data r.body
  else .cut

/-- Whether an answer to a request that streams opens a streamed response, and how:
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

/-- An answer to a pull: the next part. -/
def part (bytes : ByteArray) : Response := { body := bytes }

/-- An answer to a pull: nothing yet. -/
def nothing : Response := {}

/-- An answer to a pull: the response ends. -/
def finished : Response := { status := 204 }

/-- An answer to a piece: taken. -/
def taken : Response := { status := 204 }

end Response

end Lanes.Http
