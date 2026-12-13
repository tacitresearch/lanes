import Rookery.Domain.Types

/-! What holds of every `RookeryDb` the store reaches, written once for the proofs and the checks (`invariants`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-- A rate-limit window holds at most `maxPerWindow` posts. -/
def Window.Within (w : Window) : Prop := w.count.toInt ≤ config.maxPerWindow.toInt

instance : DecidablePred (Window.Within config) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- No rate-limit window holds more than `maxPerWindow` posts. -/
def WindowsWithin (db : RookeryDb) : Prop :=
  ∀ k w, db.windows.get k = some w → Window.Within config w

/-- No account holds more than `maxFailures` failed log-ins, and reaching the limit sets `locked`. -/
def FailuresBounded (db : RookeryDb) : Prop :=
  ∀ u r, db.failures.get u = some r → Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts

/-- Every post's author exists in `members`. -/
def PostsForeignKey (db : RookeryDb) : Prop :=
  ∀ k p, db.posts.get k = some p → (db.members.get p.author).isSome = true

/-- Both follower and followee of every follow edge exist in `members`. -/
def FollowsForeignKey (db : RookeryDb) : Prop :=
  ∀ k f, db.follows.get k = some f →
    (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true

/-- Every member row is stored under its own `name`. -/
def MembersKeyed (db : RookeryDb) : Prop :=
  ∀ k m, db.members.get k = some m → m.name = k

/-- Every session row is stored under its own `id`. -/
def SessionsKeyed (db : RookeryDb) : Prop :=
  ∀ k s, db.sessions.get k = some s → s.id = k

/-- Combined rate-limit and failed-login bounds. -/
def Bounded (db : RookeryDb) : Prop :=
  WindowsWithin config db ∧ FailuresBounded config db

/-- Full domain invariant: bounds, `posts` and `follows` foreign keys, and keyed `members` and `sessions`. -/
def Valid (db : RookeryDb) : Prop :=
  Bounded config db ∧ PostsForeignKey db ∧ FollowsForeignKey db ∧ MembersKeyed db ∧ SessionsKeyed db

instance : DecidablePred MembersKeyed := fun db =>
  decidable_of_iff (db.members.EveryEntry fun k m => m.name = k)
    (TableMap.everyEntry_iff_get (fun k (m : Member) => m.name = k) db.members)

instance : DecidablePred SessionsKeyed := fun db =>
  decidable_of_iff (db.sessions.EveryEntry fun k s => s.id = k)
    (TableMap.everyEntry_iff_get (fun k (s : Auth.Rows.SessionRow) => s.id = k) db.sessions)

instance : DecidablePred (WindowsWithin config) := fun db =>
  decidable_of_iff (db.windows.Every (Window.Within config))
    (TableMap.every_iff_get (Window.Within config) db.windows)

instance : DecidablePred (FailuresBounded config) := fun db =>
  have : DecidablePred (fun r : Auth.Rows.AttemptsRow =>
      Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _))
  decidable_of_iff
    (db.failures.Every fun r => Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts)
    (TableMap.every_iff_get (fun r => Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) db.failures)

instance : DecidablePred PostsForeignKey := fun db =>
  decidable_of_iff (db.posts.Every fun p => (db.members.get p.author).isSome = true)
    (TableMap.every_iff_get (fun p => (db.members.get p.author).isSome = true) db.posts)

instance : DecidablePred FollowsForeignKey := fun db =>
  decidable_of_iff
    (db.follows.Every fun f =>
      (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true)
    (TableMap.every_iff_get (fun f =>
      (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true) db.follows)

instance : DecidablePred (Bounded config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance : DecidablePred (Valid config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

def invariants : List (Invariant RookeryDb) :=
  [ { name := "no window holds more than maxPerWindow posts", holds := WindowsWithin config },
    { name := "no account has more than maxFailures failed log-ins", holds := FailuresBounded config },
    { name := "every post's author exists in members", holds := PostsForeignKey },
    { name := "both endpoints of every follow exist in members", holds := FollowsForeignKey },
    { name := "every member is stored under its own name", holds := MembersKeyed },
    { name := "every session is stored under its own id", holds := SessionsKeyed } ]

end Rookery
