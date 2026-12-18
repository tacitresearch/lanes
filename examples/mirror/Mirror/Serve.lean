import Mirror.Config
import Mirror.Web

/-! # Serving the mirror

The `App.Config` the mirror is served with on `Db.Choice.none` (`App.Writes.unit`), and the one
call its route makes, performed (`performCall`): an S3 `GET` of the file's object. -/

namespace Mirror.Serve

open Lanes Web

/-- `bucket`'s answer to `call` within `deadline_ms`: the object's bytes, `missing` when it holds
none under that key, or `unknown` when it gave no answer in time, refused, or answered neither (a
thrown error is no answer). -/
def performCall (bucket : S3.Bucket) (creds : SigV4.Credentials) (call : MirrorCall) (deadline_ms : Nat) :
    IO (Rpc.Reply MirrorReply) := do
  let .get name := call
  -- A name no key can be holds no object.
  let some key := S3.Key.of? name | return .answer .missing
  let answer ← try
      (S3.exchange bucket creds (.get key) { timeout_ms := deadline_ms }).block
    catch _ => pure none
  match answer with
  | some (.object _ body) => return .answer (.object body)
  | some .missing => return .answer .missing
  | _ => return .unknown

/-- The mirror as `App.run` serves it under `s`: no store, its route's calls to the bucket, and its
memory (`Web.memory`, the instance `Mem.Of`). Pure, so the tests serve what `main` serves. -/
def app (s : Setup) : App.Config Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp :=
  { name := "mirror", writes := App.Writes.unit, env := some s.env
    router := fun _ => router
    call := performCall s.bucket s.creds }

end Mirror.Serve
