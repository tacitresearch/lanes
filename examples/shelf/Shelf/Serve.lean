import Shelf.Web

/-!
The thin IO adapter for `Shelf`: performs S3 `HEAD` and OAuth token-exchange calls for `ShelfCall`.
-/

namespace Shelf

open Lanes Lanes.Http

def head (s : Settings) (file : Nat) : IO (Option Nat) := do
  let some key := S3.Key.of? (s.objectKey (Int64.ofNat file)) | return none
  let answer ← try (S3.exchange s.bucket s.creds (.head key) { timeout_ms := 5000 }).block
    catch _ => pure none
  match answer with
  | some (.found info) => return some info.size
  | _ => return none

def performCall (s : Settings) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .headObject file => return .answer (.headObject (← head s file))
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

end Shelf
