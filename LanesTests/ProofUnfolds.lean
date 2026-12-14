/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-!
`proof-unfolds-library` (`Lanes/Proof/UnfoldsLibrary.lean`): in an application's proofs, `unfold`,
`delta` and the `simp` family with a library definition are an error that names the lemmas to
use, and an application's own definitions, a library lemma, a local hypothesis and a definition
of Lean's are not. `lanes.applicationProofs` reads this module as an application's proofs; an
application's are read as such by their name (`Proofs.…`). Built by `lake build`, not linked into
the test executable.
-/

set_option lanes.applicationProofs true

namespace LanesTests.ProofUnfolds

open Lanes Lanes.Db

/-- An application's own definition. -/
def mine (n : Nat) : Nat := n + 1

/-! It fires: `unfold`, `delta`, `simp only`, `simp` with an equation lemma, `dsimp`, `rw`. -/

/--
error: proof-unfolds-library: `unfold` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) : t.size = t.size := by
  unfold TableMap.size
  rfl

/--
error: proof-unfolds-library: `delta` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) : t.size = t.size := by
  delta TableMap.size
  rfl

/--
error: proof-unfolds-library: `simp` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) : t.size = t.size := by
  simp only [TableMap.size]

/--
error: proof-unfolds-library: `simp` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) (h : t.size = 0) : t.size = 0 := by
  simp [TableMap.size.eq_1] at h ⊢
  exact h

/--
error: proof-unfolds-library: `dsimp` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) : t.size = t.size := by
  dsimp only [TableMap.size]

/--
error: proof-unfolds-library: `rw` opens the library definition `Lanes.Db.TableMap.size`, which an application's proof uses through its lemmas: use what the library proves of it instead, such as `Lanes.Db.TableMap.size_empty`, `Lanes.Db.TableMap.size_delete_lt`, `Lanes.Db.TableMap.size_upsert_le`, `Lanes.Db.TableMap.size_upsert_of_contains` (`db_wp` applies the weakest-precondition lemmas of a transaction). `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded.
-/
#guard_msgs in
example (t : TableMap Nat Nat) (h : t.entries.length = 0) : t.size = 0 := by
  rw [TableMap.size]
  exact h

/-! It does not fire: a library definition marked to be unfolded (`@[simp]`, `abbrev`), the
application's definition, a library lemma, a hypothesis, Lean's
definition, a library lemma applied to a term, and a hypothesis `simpa` uses. -/

/-- info: [true, true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [``Lanes.Http.SubRouter.mountEndpoint, ``Lanes.Db.QueryM, ``Lanes.Db.TableMap.size].map
    (Lanes.Proof.UnfoldsLibrary.markedToUnfold env)

#guard_msgs in
example : mine 1 = 2 := by
  unfold mine
  rfl

#guard_msgs in
example (t : TableMap Nat Nat) : t.countWhere (fun _ => true) = t.size := by
  simp only [TableMap.countWhere_true]

#guard_msgs in
example (t : TableMap Nat Nat) (h : t.size = 0) : t.size = 0 := by
  simp only [h]

#guard_msgs in
example (l : List Nat) : (l.map id).length = l.length := by
  simp only [List.length_map]

#guard_msgs in
example (t : TableMap Nat Nat) : t.countWhere (fun _ => true) = t.size := by
  simp only [TableMap.countWhere_true (m := t)]

#guard_msgs in
example (t : TableMap Nat Nat) (h : t.size = 0) : t.countWhere (fun _ => true) = 0 := by
  simpa using h

#guard_msgs in
example (t : TableMap Nat Nat) (h : t.size = 0) : t.countWhere (fun _ => true) = 0 := by
  rw [TableMap.countWhere_true, h]

end LanesTests.ProofUnfolds
