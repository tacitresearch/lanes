import Rookery.Domain

/-! The configuration and the names rookery's tests share. -/

namespace Rookery.Check

open Lanes Lanes.Db

def config : Config :=
  { maxAccounts := 2, maxSessions := 1, maxFailures := 2,
    maxPerWindow := 2, timelineMax := 2, window_s := 10, lockout_s := 10 }

def ann : Name := ⟨"ann", rfl⟩
def bob : Name := ⟨"bob", rfl⟩
def hi : Body := ⟨"hi", rfl⟩
def yo : Body := ⟨"yo", rfl⟩

def at0 (r : Request) : Ask := { at_s := 0, request := r }

def lastKey (db : RookeryDb) : Bool :=
  db.apiKeys.entries.all fun (k, _) =>
    db.members.entries.any fun (_, m) => k == keyOf m.name m.lastSeq

end Rookery.Check
