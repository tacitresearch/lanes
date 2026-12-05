/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.S3
import LanesTests.Live

/-!
Fakes of HTTP services, such as the metadata service, on the test kit's server
(`Testing.serve`): each request is read whole and handed to a function, whose answer is written
before the connection is closed; `none` answers nothing and holds the connection open, as a
service that does not answer.
-/

namespace Checks.Fake

open Lanes Lanes.Http Std Std.Async

/-- The time in RFC 3339, to the second, as AWS writes an expiration. -/
def rfc3339 (seconds : Nat) : String :=
  let t := Civil.DateTime.ofUnix seconds
  String.ofList (TimeFormat.d4 t.date.year.toNat ++ '-' :: TimeFormat.d2 t.date.month ++ '-' ::
    TimeFormat.d2 t.date.day ++ 'T' :: TimeFormat.clock t.time ++ ['Z'])

def json (status : Nat) (body : String) (headers : List (String × String) := []) : Response :=
  { status, headers := ("Content-Type", "application/json") :: headers, body := body.toUTF8 }

def text (status : Nat) (body : String) : Response := .text body status

/-- A server on a local port. -/
def serve (handle : Request → IO (Option Response)) : Async (TCP.Socket.Server × UInt16) :=
  Testing.serve fun incoming => handle incoming.request

export LanesTests.Live (waitFor)

end Checks.Fake
