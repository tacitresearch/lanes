/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.SigV4
public import Lanes.Runtime.IO.Log
public import Lanes.Outside.IO.Environment

/-!
Signature Version 4's IO: the time a signature names, from the wall clock, and keys from the
process's environment. What is signed, and how the variables are read, are the pure
`Lanes/Web/Http/SigV4.lean`.
-/

public section

namespace Lanes.SigV4

/-- The wall clock, to the second, as a signature names it. -/
def now : IO Civil.DateTime := return Civil.DateTime.ofUnix ((← Log.wallMs) / 1000)

/-- Keys from the process's environment (`credentialsOf?`). Read once, at start, and passed on
(rule 2.5). -/
def credentialsFromEnv : IO (Option Credentials) :=
  return credentialsOf? (← Environment.vars
    ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN"])

end Lanes.SigV4
