import Mirror.Config
import Mirror.Web

/-! # Serving the mirror

The `App.Config` the mirror is served with on `Db.Choice.none` (`App.Writes.unit`), and the one
call its route makes, performed (`performCall`): an S3 `GET` of the file's object. -/

namespace Mirror.Serve

open Lanes Web

/-- What a call reads of the bucket's answer beside the object: its status line and headers. -/
def response_headers_max : Nat := 64 * 1024

/-- `bucket`'s answer to `call` within `deadline_ms`: the object's bytes (none from an empty object,
whose every range S3 answers `416`, read as empty only when it says so: `S3.emptyShown`); `missing`
when it holds none under that key; `refused` when it answered with an error of its own below `500`
(a `416` that does not say the object is empty among them), with a body it
does not mean (a `206` that is not the range asked for: `S3.rangeAnswered`), or with an object
larger than `file_max_bytes` (the call asks for one byte more, so
it never reads a larger one whole); or `unknown` when it gave no answer in time, answered with an
error of `500` or above, or answered neither (a thrown error is no answer). -/
def performCall (bucket : S3.Bucket) (creds : SigV4.Credentials) (call : MirrorCall) (deadline_ms : Nat) :
    IO (Rpc.Reply MirrorReply) := do
  let .get key := call
  let range := S3.Range.span 0 file_max_bytes (Nat.zero_le _)
  let config := { timeout_ms := deadline_ms, maxResponseBytes := file_max_bytes + response_headers_max }
  let answer ← try
      (S3.exchange bucket creds (.get key (some range)) config).block
    catch _ => pure none
  match answer with
  | some (.object _ body) =>
    return .answer (if body.size ≤ file_max_bytes then .object body else .refused)
  | some .missing => return .answer .missing
  | some (.refused status _) => return if status < 500 then .answer .refused else .unknown
  | some .unreadable => return .answer .refused
  | _ => return .unknown

/-- The mirror as `App.run` serves it under `s`: no store, its route's calls to the bucket, and its
memory under the config `s` read (`Web.memory`). Pure, so the tests serve what `main` serves. -/
def app (s : Setup) : App.Config Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp :=
  { name := "mirror", writes := App.Writes.unit, env := some s.env
    router := fun _ => router
    memory := Mem.held (memory s.memory)
    call := performCall s.bucket s.creds }

end Mirror.Serve
