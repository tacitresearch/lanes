/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Imds
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.SigV4
public import Lanes.Lib.Net.IO.Hint

/-!
The credentials' IO: a task that reads the wall clock, ticks `Refresh.step` with it, makes the
fetch it says through the HTTP client, each call `Imds.Flow.turn` names at the monotonic clock's
reading, within the time it gives, and tells it the answer with a jitter drawn here; then waits on
a cancellable `Hint` for `Refresh.State.wait_ms`, or until `stop`. What to fetch and when, when a
fetch is out of time, how long to wait, what an answer means and what may be handed out are pure
(`Lanes/Services/S3/Refresh.lean`, `Lanes/Services/S3/Imds.lean`). Nothing here prints or logs a
secret: why the last fetch failed is kept, and says no value.

`start` performs the initial fetch before returning so callers do not race an uninitialized
provider. `find` reads the environment once and starts what `Imds.chain` says without touching
`AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` unless a container endpoint is selected.
-/

public section

namespace Lanes.S3.Credentials

open Lanes Lanes.Http Std Std.Async

/-- The wall clock, against which credentials expire. -/
def nowMs : IO Nat := Clock.wallMs

/-- One fetch: the turns of the flow (`Imds.Flow.turn`), which ends within `Flow.calls_max` calls
(`Imds.Flow.ends`). The deadline is measured on the monotonic clock: a step of the wall clock
would give the fetch more time, or none (`LanesTests/WallClock.lean`). -/
def fetch (source : Imds.Source) (deadline_ms : Nat) (client : Client.Config) :
    Async (Except String (Refresh.Held SigV4.Credentials)) := do
  let start ← IO.monoMsNow
  let mut flow := Imds.Flow.start
  for _ in [0:Imds.Flow.calls_max] do
    match flow.turn source deadline_ms ((← IO.monoMsNow) - start) client.timeout_ms with
    | .done result => return result
    | .call call timeout_ms =>
      let answer ← observing (Client.exchange call { client with timeout_ms })
      flow := flow.next source (Imds.classify answer)
  return flow.result

structure Provider where
  config : Refresh.Config
  state : IO.Ref (Refresh.State SigV4.Credentials)
  lastError : IO.Ref (Option String)
  stopped : IO.Ref Bool
  private wake : Hint
  private done : IO.Promise Unit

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

/-- Whether the refresh worker is currently waiting for its next tick. -/
def Provider.waiting (p : Provider) : BaseIO Bool := p.wake.hasWaiter

/-- Signal the background refresh loop to exit immediately. -/
def Provider.stop (p : Provider) : IO Unit := do
  p.stopped.set true
  p.wake.give

/-- Wait for the background refresh loop to exit after `stop`. -/
private def Provider.join (p : Provider) : Async Unit :=
  discard <| Net.resolved p.done

/-- Stop the background refresh loop and wait for it to finish. -/
def Provider.close (p : Provider) : Async Unit := do
  p.stop
  p.join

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

private def runStep (p : Provider) (source : Imds.Source) (tokenFile : Option String)
    (client : Client.Config) : Async Unit := do
  let now ← nowMs
  let call ← p.state.modifyGet fun s =>
    let (s', call) := Refresh.step p.config s (.tick now)
    (call, s')
  if let some call := call then
    let result ← match ← refreshSource source tokenFile with
      | .ok src => fetch src call.deadline_ms client
      | .error e => pure (.error e)
    p.lastError.set (match result with | .ok _ => none | .error e => some e)
    let jitter ← IO.rand 0 p.config.jitter_ms
    let reply : Rpc.Reply _ := match result with
      | .ok held => .answer held
      | .error _ => .unknown
    let now ← nowMs
    p.state.modify fun s => (Refresh.step p.config s (.reply now call.id reply jitter)).1

/-- Starts fetching from `source` synchronously for the initial credentials (eliminating the
startup race) and spawns a background task to refresh before each expiry. When `tokenFile` is
given for a container source, the file is re-read on every fetch. -/
def start (source : Imds.Source) (config : Refresh.Config := {}) (client : Client.Config := {})
    (tokenFile : Option String := none) : Async Provider := do
  let wake ← Hint.new
  let done ← IO.Promise.new
  let p : Provider := { config, state := ← IO.mkRef {}, lastError := ← IO.mkRef none,
                        stopped := ← IO.mkRef false, wake, done }
  runStep p source tokenFile client
  background do
    try
      repeat
        if ← p.stopped.get then break
        discard <| p.wake.wait ((← p.state.get).wait_ms (← nowMs))
        if ← p.stopped.get then break
        runStep p source tokenFile client
    finally
      p.done.resolve ()
  return p

/-- The variables `Imds.chain` reads, and the one that names the token file. -/
private def chainVariables : List String :=
  ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN",
   "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", "AWS_CONTAINER_CREDENTIALS_FULL_URI",
   "AWS_CONTAINER_AUTHORIZATION_TOKEN", "AWS_EC2_METADATA_DISABLED",
   "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE"]

/-- Resolve credential origin from `vars`, reading `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` only
when static keys are absent and a container URI is configured. Token file takes precedence over
`AWS_CONTAINER_AUTHORIZATION_TOKEN` on both initial load and every refresh (matching EKS Pod
Identity). -/
def originFrom (vars : Environment.Vars) : IO (Imds.Origin × Option String) := do
  if let some creds := SigV4.credentialsOf? vars then
    return (.keys creds, none)
  let hasContainerUri :=
    (vars.get "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI").isSome
      || (vars.get "AWS_CONTAINER_CREDENTIALS_FULL_URI").isSome
  if !hasContainerUri then
    return (Imds.chain vars none, none)
  let tokenFilePath := vars.get "AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE"
  let tokenFile ← match tokenFilePath with
    | some path => some <$> IO.FS.readFile path
    | none => pure none
  return (Imds.chain vars tokenFile, tokenFilePath)

private def originWithTokenFile : IO (Imds.Origin × Option String) := do
  originFrom (← Environment.vars chainVariables)

def origin : IO Imds.Origin := do
  return (← originWithTokenFile).1

/-- What a process signs with, found as `origin` says. -/
inductive Found where
  | keys (creds : SigV4.Credentials)
  | role (provider : Provider)

def Found.source : Found → SigV4.Source
  | .keys creds => .fixed creds
  | .role p => p.source

/-- Stop any background credential refresh loop owned by `Found`. -/
def Found.stop : Found → IO Unit
  | .keys _ => pure ()
  | .role p => p.stop

/-- Stop and join any background credential refresh loop owned by `Found`. -/
def Found.close : Found → Async Unit
  | .keys _ => pure ()
  | .role p => p.close

/-- The process's credentials, as AWS's SDKs find them: keys in the environment, else a
provider started on a container's endpoint or the instance's metadata service, which fetches
them synchronously before returning and again before they expire (re-reading
`AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` on each refresh). `none` when there are no keys and the
metadata service is turned off. -/
def find (config : Refresh.Config := {}) (client : Client.Config := {}) : Async (Option Found) := do
  match ← originWithTokenFile with
  | (.keys creds, _) => return some (.keys creds)
  | (.role source, tokenFile) => return some (.role (← start source config client tokenFile))
  | (.none, _) => return none

end Lanes.S3.Credentials
