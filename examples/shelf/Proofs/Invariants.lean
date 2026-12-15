import Lanes.Proofs
import Shelf.Domain

/-!
What the shelf's proofs say of its commands and no code needs: the member a command is made as
(`ShelfCmd.MadeAs`) and the commands made as one member alone (`ShelfCmd.OnlyAs`).
-/

namespace Shelf

/-- `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim and
session commands are made as no one (they write no upload). Each command is named, with no
default, so one added later is classified when it is written. -/
def ShelfCmd.MadeAs {R : Type} : ShelfCmd R → Member → Prop
  | .begin who, m | .seen who .., m | .delete who _, m => who = m
  | .claimOAuthState .., _ | .openSession .., _ | .closeSession _, _ => False

/-- `c` is made as no one but `who`: a `begin`, `seen` or `delete` names `who`, and commands that
write no upload (`claimOAuthState`, `openSession`, `closeSession`) hold of every member. -/
def ShelfCmd.OnlyAs {R : Type} (who : Member) (c : ShelfCmd R) : Prop :=
  ∀ m, c.MadeAs m → m = who

/-- `c` closes no session other than `sid`: `closeSession` names `sid`, and every other command
closes no session. -/
def ShelfCmd.OnlySession {R : Type} (sid : SessionId) : ShelfCmd R → Prop
  | .closeSession s => s = sid
  | _ => True

end Shelf
