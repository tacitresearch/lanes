/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-!
The weakest precondition of `Lanes/Db/Wp.lean`, on the counter of
`examples/counter/Counter/Domain.lean` with its read as a transaction, so that no request is a
query and `preserves` is by `Preserves.of_wp` with a case for the read.
`examples/counter/Proofs/Domain.lean` proves the same invariant with the read as a query. Each
result is a `wp` statement that `txn_wp` rewrites to a goal about rows and `grind` closes.

`sweep` and `rewrite` pin the rest of the lemma set: every operation, typed and untyped, an
abort, and a `match` on what a scan answered, which is split by hand.

Built by `lake build`, not linked into the test executable.
-/

namespace LanesTests.Wp

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name
    index byValue on value

inductive Request where
  | increment
  | read
  deriving DecidableEq, Repr, Hashable

structure Response where
  value : Int64
  applied : Bool
  deriving DecidableEq, Repr, Hashable

structure Config where
  limit : Nat := 1000

def counterName : String := "main"

def current : Txn Count := do
  return (← counts.get [.text counterName]).getD { name := counterName, value := 0 }

def handler (config : Config) : Handler Request Response where
  txn
    | .increment => do
      let c ← current
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return ⟨c.value, true⟩
      else return ⟨c.value, false⟩
    | .read => do return ⟨(← current).value, true⟩

/-- A count is between zero and the limit. -/
def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

/-- Every count of the table is between zero and the limit. -/
def Within (config : Config) (db : Db) : Prop :=
  counts.Every (Count.Within config) db

variable {config : Config} {db : Db}

theorem ofNat_within (hlimit : config.limit < 2 ^ 63) (name : String) {n : Nat}
    (h : n ≤ config.limit) : Count.Within config { name, value := Int64.ofNat n } := by
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

/-! ## The counter's three results -/

theorem current_within (hw : Within config db) :
    current.wp (fun c db' => db' = db ∧ c.Within config) db := by
  txn_wp [current]
  grind [Within, Count.Within]

theorem upsert_within (hw : Within config db) {c : Count} (hc : c.Within config) :
    (counts.upsert c).wp (fun _ db' => Within config db') db := by
  txn_wp
  grind [Within]

theorem preserves (hlimit : config.limit < 2 ^ 63) :
    Preserves (handler config) (Within config) :=
  Preserves.of_wp fun _ q db hw => by
    cases q <;> txn_wp [handler, current] <;> grind [Within, Count.Within, ofNat_within]

/-! ## Every operation -/

def sweep (c : Count) : Txn Nat := do
  let found ← counts.scan { table := counts.table, limit := 10 }
  let same ← counts.lookup counts.byValue [.int c.value] 1
  if found.length < same.length then Txn.abort "more counts of one value than counts"
  let _ ← counts.insert c
  let _ ← counts.update c
  let _ ← counts.delete [.text c.name]
  let row ← Txn.get counts.table [.text c.name]
  let rows ← Txn.scan { table := counts.table, limit := 10 }
  let alike ← Txn.lookup counts.table counts.byValue [.int c.value] 1
  let _ ← Txn.insert counts.table (counts.toRow c)
  let _ ← Txn.update counts.table (counts.toRow c)
  let _ ← Txn.upsert counts.table (counts.toRow c)
  let _ ← Txn.delete counts.table [.text c.name]
  return found.length + rows.length + alike.length + row.toList.length

theorem sweep_within (hw : Within config db) {c : Count} (hc : c.Within config) :
    (sweep c).wp (fun _ db' => Within config db') db := by
  txn_wp [sweep]
  grind [Within]

/-- Write the first count of the table back. -/
def rewrite : Txn Bool := do
  match ← counts.scan { table := counts.table, limit := 1 } with
  | c :: _ => counts.upsert c
  | [] => return false

theorem rewrite_within (hw : Within config db) :
    rewrite.wp (fun _ db' => Within config db') db := by
  txn_wp [rewrite] <;> grind [Within]

/-! ## Multi-table framing, typed keys/indexes, loops, and domain primitives -/

lanes_data structure Audit where
  id : Int64
  who : String
  deriving DecidableEq, Repr, Hashable
  table audits key id

def seqLog : Sequenced Audit := { base := audits, retain_max := 10 }

def jobQueue : Jobs.Queue String := { name := "wp_jobs", payload := .text }

def idempKeys : Keys Bool :=
  { name := "wp_keys"
    payload := Jobs.Payload.bool }

def failCfg : Auth.Rows.Failures.Config := { name := "wp_failures", limit := 3 }
def sessCfg : Auth.Rows.Sessions.Config := { name := "wp_sessions" }

/-- A transaction using `KeyOf`, `IndexOf`, `scanCol`, and a second table (`audits`). -/
def typedBump (config : Config) (name : String) (auditId : Int64) : Txn Nat := do
  let cur ← counts.key.getForUpdate name
  let _ ← counts.key.getMany [name] 5
  let _ ← counts.byValueKey.lookup 0 5
  let n ← counts.byValueKey.count 0
  let _ ← counts.byValueKey.scanIn [0] 5
  let _ ← counts.scanCol counts.col.value { table := counts.table, limit := 5 }
  let c := cur.getD { name, value := 0 }
  if c.value.toInt.toNat < config.limit then
    let _ ← counts.upsert { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
    let _ ← audits.insert { id := auditId, who := name }
    return n + 1
  else
    let _ ← audits.key.delete auditId
    return n

theorem typedBump_within (hlimit : config.limit < 2 ^ 63) (hw : Within config db)
    (name : String) (auditId : Int64) :
    (typedBump config name auditId).wp (fun _ db' => Within config db') db := by
  txn_wp [typedBump]
  grind [Within, Count.Within, ofNat_within]

/-- `for x in xs do` loop updating several counters, stopping early on a refused increment. -/
def bumpAll (config : Config) (names : List String) : Txn Nat := do
  let mut bumped : Nat := 0
  for name in names do
    let cur ← counts.key.get name
    let c := cur.getD { name, value := 0 }
    if c.value.toInt.toNat < config.limit then
      let _ ← counts.upsert { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
      bumped := bumped + 1
    else
      return bumped
  return bumped

theorem bumpAll_within (hlimit : config.limit < 2 ^ 63) (hw : Within config db)
    (names : List String) :
    (bumpAll config names).wp (fun _ db' => Within config db') db := by
  unfold bumpAll
  dsimp only
  rw [Txn.bind_eq, Txn.wp_bind]
  refine Txn.wp_mono (Txn.wp_forIn_list_keeps names (none, 0) _ (Within config) db hw ?_) ?_
  · intro name _ s db₁ h₁
    txn_wp
    grind [Within, Count.Within, ofNat_within]
  · intro s db₁ h₁
    cases s.1 <;> exact h₁

/-- `List.mapM` preserving `Within` across a batch of updates. -/
def bumpBatch (config : Config) (names : List String) : Txn (List Bool) :=
  names.mapM fun name => do
    let cur ← counts.key.get name
    let c := cur.getD { name, value := 0 }
    if c.value.toInt.toNat < config.limit then
      let _ ← counts.upsert { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
      return true
    else
      return false

theorem bumpBatch_within (hlimit : config.limit < 2 ^ 63) (hw : Within config db)
    (names : List String) :
    (bumpBatch config names).wp (fun _ db' => Within config db') db := by
  unfold bumpBatch
  refine Txn.wp_mapM_keeps names _ (Within config) db hw fun name _ db₁ h₁ => ?_
  txn_wp
  grind [Within, Count.Within, ofNat_within]

/-- Combined handler touching `Keys.once`, `Jobs.Queue`, `Sequenced`, and `Auth.Rows` while
keeping `Within config` on `counts`. -/
def combinedStep (config : Config) (c : Handler.Ctx 1) (key user : String) : Txn Bool :=
  idempKeys.once key do
    let _ ← Auth.Rows.Sessions.accepts sessCfg (c.id 0) 10
    let _ ← Auth.Rows.Failures.failed failCfg user 10
    let _ ← jobQueue.enqueue (c.id 0) key user 10 0
    seqLog.insert c { id := c.id 0, who := user }
    let cur ← counts.key.get user
    let cur := cur.getD { name := user, value := 0 }
    if cur.value.toInt.toNat < config.limit then
      let _ ← counts.upsert { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
      return true
    else
      return false

theorem combinedStep_within (hlimit : config.limit < 2 ^ 63) (hw : Within config db)
    (c : Handler.Ctx 1) (key user : String) :
    (combinedStep config c key user).wp (fun _ db' => Within config db') db := by
  have hk : idempKeys.rows.table.name ≠ counts.table.name := by decide
  have hs : (Auth.Rows.Sessions.table sessCfg).table.name ≠ counts.table.name := by decide
  have hf : (Auth.Rows.Failures.table failCfg).table.name ≠ counts.table.name := by decide
  have hj : jobQueue.name ≠ counts.table.name := by decide
  have hq : seqLog.stagedTable.name ≠ counts.table.name := by decide
  have hfail : ∀ d, (Auth.Rows.Failures.failed failCfg user 10).wp
      (fun _ db' => db'.rows counts.table.name = d.rows counts.table.name) d :=
    fun d => (Auth.Rows.Failures.wp_other_table failCfg user 10 hf d).1
  unfold combinedStep
  refine idempKeys.wp_once_keeps key hw ?_ (fun _ _ _ h₁ happ =>
    TableOf.Every.insert_other counts h₁ hk happ)
  txn_wp using [Auth.Rows.Sessions.wp_accepts_other_table sessCfg (c.id 0) 10 hs, hfail,
    jobQueue.wp_enqueue_other_table (c.id 0) key user 10 0 hj,
    seqLog.wp_insert_other_table c { id := c.id 0, who := user } hq]
  grind [Within, Count.Within, ofNat_within]

theorem within_empty (schema : Schema) : Within config (Db.empty schema) :=
  counts.every_empty (Count.Within config) schema

/-! ## Generated `lanes_data` `@[simp, grind =]` lemmas, `txn_all`, and `txn_wp` helpers/matches -/

example : counts.table.name ≠ audits.table.name := by grind
example (c : Count) : counts.table.keyOf (counts.toRow c) = [.text c.name] := by simp
example (s : String) : counts.key.encode s = [.text s] := by simp
example (c : Count) : counts.key.keyOf c = c.name := by simp
example : counts.col.value.index = 1 := by simp
example : counts.byValue.name = "by_value" := by simp
example : counts.byValueKey.index = counts.byValue := by simp

/-- Modular `txn_wp` using a helper specification (`current_within`) without unfolding `current`. -/
theorem preserves_modular (hlimit : config.limit < 2 ^ 63) (hw : Within config db) :
    ((handler config).txn .increment).wp (fun _ db' => Within config db') db := by
  txn_wp [handler] using [current_within]
  grind [Within, Count.Within, ofNat_within]

/-- A nested `match` inside one branch of a `KeyOf.get` (under `∧`). -/
def nestedMatch (name : String) : Txn Bool := do
  match ← counts.key.get name with
  | none => return false
  | some _ =>
    match ← counts.scan { table := counts.table, limit := 1 } with
    | c :: _ => counts.upsert c
    | [] => return false

theorem nestedMatch_within (hw : Within config db) (name : String) :
    (nestedMatch name).wp (fun _ db' => Within config db') db := by
  txn_wp [nestedMatch] <;> grind [Within]

/-- A `match` on the value returned by a helper transaction. -/
def matchHelper (config : Config) : Txn Bool := do
  match (← current).value == 0 with
  | true =>
    let c ← current
    if c.value.toInt.toNat < config.limit then
      counts.upsert { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
    else return false
  | false => return false

theorem matchHelper_within (hlimit : config.limit < 2 ^ 63) (hw : Within config db) :
    (matchHelper config).wp (fun _ db' => Within config db') db := by
  txn_wp [matchHelper] using [current_within] <;> grind [Within, Count.Within, ofNat_within]

/-- `txn_all` across `bind`, `pure`, `abort`, `if`, `match`, `forIn`, `mapM`, and helper calls. -/
def OnlyCountsOrAudits (o : Op) : Prop :=
  o.table = counts.table ∨ o.table = audits.table

theorem current_all : current.All OnlyCountsOrAudits := by
  txn_all [current]
  exact .inl rfl

theorem rewrite_all : rewrite.All OnlyCountsOrAudits := by
  txn_all [rewrite]
  all_goals exact .inl rfl

theorem bumpAll_all (config : Config) (names : List String) :
    (bumpAll config names).All OnlyCountsOrAudits := by
  txn_all [bumpAll]
  all_goals exact .inl rfl

theorem bumpBatch_all (config : Config) (names : List String) :
    (bumpBatch config names).All OnlyCountsOrAudits := by
  txn_all [bumpBatch]
  all_goals exact .inl rfl

theorem typedBump_all (config : Config) (name : String) (auditId : Int64) :
    (typedBump config name auditId).All OnlyCountsOrAudits := by
  txn_all [typedBump]
  all_goals (try intro _ _); first | exact .inl rfl | exact .inr rfl

theorem handler_all (config : Config) (q : Request) :
    ((handler config).txn q).All OnlyCountsOrAudits := by
  cases q <;> txn_all [handler] using [current_all]
  exact .inl rfl

end LanesTests.Wp
