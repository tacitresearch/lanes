import Shelf.Web

/-!
The thin IO adapter for `Shelf`: performs S3 `HEAD` and OAuth token-exchange calls for `ShelfCall`.
-/

namespace Shelf

open Lanes Lanes.Http

def head (s : Settings) (file : Nat) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  let some key := S3.Key.of? (s.objectKey (Int64.ofNat file))
    | return .answer (.headObject none)
  let outcome ← try (S3.attempt s.bucket s.creds (.head key) { timeout_ms := deadline_ms }).block
    catch _ => return .unknown
  match outcome with
  | .answered (.found info) => return .answer (.headObject (some info.size))
  | .answered .missing => return .answer (.headObject none)
  | .answered (.refused _ _) | .answered .unreadable
  | .answered (.stored _) | .answered (.object _ _) | .answered .deleted
  | .answered (.listed _) | .answered (.started _) | .answered (.completed _)
  | .answered (.parts _) => return .unknown
  | .unsigned | .sourceFailed | .clientFailed | .unanswered _ => return .unknown

def performCall (s : Settings) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .headObject file => head s file deadline_ms
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

end Shelf
