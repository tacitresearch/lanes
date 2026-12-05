/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Imds
public import Lanes.Web.IO.SigV4

/-!
The credentials' IO: a task that reads the wall clock, ticks `Refresh.step` with it, makes the
fetch it says through the HTTP client, the calls `Imds.Flow` names in turn within the fetch's
deadline on the monotonic clock, and tells it the answer with a jitter drawn here; then sleeps
until the machine's wake, or a second, whichever is sooner. What to fetch and when, what an
answer means and what may be handed out are pure (`Lanes/Services/S3/Refresh.lean`,
`Lanes/Services/S3/Imds.lean`). The state is a pure value in a reference, so a reader
(`Provider.source`, read at each call by `S3.exchange`, and by `S3.presignNow` and
`S3.Post.formNow` with the expiry) sees one state or the next. Nothing here prints or logs a
secret: why the last fetch failed is kept, and says no value.

`find` reads the environment once and starts what `Imds.chain` says: keys used as they are, or
a provider of a container's or an instance's role.
-/

public section

namespace Lanes.S3.Credentials

open Lanes Lanes.Http Std Std.Async

/-- The wall clock, against which credentials expire. -/
def nowMs : IO Nat := Clock.wallMs

/-- One fetch, the calls of the flow made in turn, all within `deadline_ms`, each within the
client's timeout too. The deadline is measured on the monotonic clock: a step of the wall clock
would give the fetch more time, or none (`Lanes/Outside/Clock.lean`). -/
def fetch (source : Imds.Source) (deadline_ms : Nat) (client : Client.Config) :
    Async (Except String (Refresh.Held SigV4.Credentials)) := do
  let start ← IO.monoMsNow
  let mut flow := Imds.Flow.start
  for _ in [0:3] do
    let some call := flow.call source | break
    let left := deadline_ms - ((← IO.monoMsNow) - start)
    if left == 0 then return .error "no answer by the deadline"
    let answer ← observing (Client.exchange call { client with timeout_ms := min client.timeout_ms left })
    flow := flow.next source (Imds.classify answer)
  return flow.result.getD (.error "the fetch did not end")

structure Provider where
  config : Refresh.Config
  state : IO.Ref (Refresh.State SigV4.Credentials)
  lastError : IO.Ref (Option String)
  stopped : IO.Ref Bool

/-- The credentials to sign with now, as `Refresh.current` says. -/
def Provider.read (p : Provider) : IO (Option SigV4.Credentials) := do
  return Refresh.current p.config (← p.state.get) (← nowMs)

/-- And when they expire (`Refresh.currentHeld`). -/
def Provider.current (p : Provider) : IO (Option (SigV4.Credentials × Option Nat)) := do
  return (Refresh.currentHeld p.config (← p.state.get) (← nowMs)).map fun h =>
    (h.creds, some h.expires_ms)

/-- The provider as the S3 client reads credentials: at each call. -/
def Provider.source (p : Provider) : SigV4.Source := ⟨p.current⟩

/-- Why the last fetch failed, if it did. -/
def Provider.failure (p : Provider) : IO (Option String) := p.lastError.get

def Provider.stop (p : Provider) : IO Unit := p.stopped.set true

/-- Re-read a container authorization token file before each refresh so rotated tokens (EKS Pod
Identity) take effect without restarting the process. -/
def refreshSource (source : Imds.Source) (tokenFile : Option String) : IO (Except String Imds.Source) := do
  match source with
  | .instance .. => return .ok source
  | .container endpoint _ =>
    match tokenFile with
    | none => return .ok source
    | some path =>
      match ← (IO.FS.readFile path).toBaseIO with
      | .ok contents =>
        let tok := contents.trimAscii.toString
        return .ok (.container endpoint (if tok.isEmpty then none else some ⟨tok⟩))
      | .error _ => return .error "cannot read authorization token file"

/-- Starts fetching from `source` at once, and again before each expiry. When `tokenFile` is
given for a container source, the file is re-read on every fetch. -/
def start (source : Imds.Source) (config : Refresh.Config := {}) (client : Client.Config := {})
    (tokenFile : Option String := none) : Async Provider := do
  let p : Provider := { config, state := ← IO.mkRef {}, lastError := ← IO.mkRef none,
                        stopped := ← IO.mkRef false }
  background do
    repeat
      if ← p.stopped.get then break
      let now ← nowMs
      let call ← p.state.modifyGet fun s =>
        let (s', call) := Refresh.step config s (.tick now)
        (call, s')
      if let some call := call then
        let result ← match ← refreshSource source tokenFile with
          | .ok src => fetch src call.deadline_ms client
          | .error e => pure (.error e)
        p.lastError.set (match result with | .ok _ => none | .error e => some e)
        let jitter ← IO.rand 0 config.jitter_ms
        let reply : Rpc.Reply _ := match result with
          | .ok held => .answer held
          | .error _ => .unknown
        let now ← nowMs
        p.state.modify fun s => (Refresh.step config s (.reply now call.id reply jitter)).1
      let wake := (← p.state.get).wake
      let now ← nowMs
      Async.sleep (.ofNat (max 1 (min 1000 (wake - now))))
  return p

/-- The variables `Imds.chain` reads, and the one that names the token file. -/
def chainVariables : List String :=
  ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN",
   "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", "AWS_CONTAINER_CREDENTIALS_FULL_URI",
   "AWS_CONTAINER_AUTHORIZATION_TOKEN", "AWS_EC2_METADATA_DISABLED",
   "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE"]

/-- Where this process's credentials come from (`Imds.chain`), from its environment and the
token file `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` names; it throws when that file cannot be
read. AWS's SDKs fail too, on the fetch that reads it. -/
def originWithTokenFile : IO (Imds.Origin × Option String) := do
  let vars ← Environment.vars chainVariables
  let tokenFilePath :=
    if (vars.get "AWS_CONTAINER_AUTHORIZATION_TOKEN").isSome then none
    else vars.get "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE"
  let tokenFile ← match vars.get "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE" with
    | some path => some <$> IO.FS.readFile path
    | none => pure none
  return (Imds.chain vars tokenFile, tokenFilePath)

def origin : IO Imds.Origin := do
  return (← originWithTokenFile).1

/-- What a process signs with, found as `origin` says. -/
inductive Found where
  | keys (creds : SigV4.Credentials)
  | role (provider : Provider)

def Found.source : Found → SigV4.Source
  | .keys creds => .fixed creds
  | .role p => p.source

/-- The process's credentials, as AWS's SDKs find them: keys in the environment, else a
provider started on a container's endpoint or the instance's metadata service, which fetches
them at once and again before they expire (re-reading `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE`
on each refresh). `none` when there are no keys and the metadata service is turned off. It throws
when the token file named cannot be read (`origin`). -/
def find (config : Refresh.Config := {}) (client : Client.Config := {}) : Async (Option Found) := do
  match ← originWithTokenFile with
  | (.keys creds, _) => return some (.keys creds)
  | (.role source, tokenFile) => return some (.role (← start source config client tokenFile))
  | (.none, _) => return none

end Lanes.S3.Credentials
