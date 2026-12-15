/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration
public import Lanes.Data.Declare
public import Lanes.Db.DbM
public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Json.Text

/-!
# Jobs: work in a table, due at a time

A job is a row of a table (`Queue`): its work, the time it is due, a key its requester chose,
and how far it has got. Everything that must outlive the process is in the row, so a restart
loses nothing. The outbox is a jobs table whose jobs
are effects (an HTTP call, an email, a payment), written in the transaction that causes them and
due at once; a schedule is a job that runs again `every_ms` after each
success. The attempts of one run share an idempotency key and two runs of a job do not
(`Run.key`): a schedule behind a receiver that honours keys takes effect at every run.

The transactions:

- `enqueue` adds a job in the requester's transaction, under a fresh id (`DbM.freshId`);
  `enqueueWithId` takes the id from the requester. A key already in the table makes it a no-op,
  which answers the job that holds it: a request that enqueues twice enqueues once. It inserts
  first and looks the key up only when the insert wrote nothing, so that the read of "no job
  holds this key" and the write are one statement.
- `listDue` reads the ids of the jobs due by `now_ms`, earliest first, at most `limit`. It is a
  query, so it writes nothing and a driver may run it read only.
- `claim` takes one job by its id, if it is still pending and due by `now_ms`: it is leased, so
  that it is due again `lease_ms` later if no answer comes, and its attempts are counted. A job
  whose attempts are all used is failed instead of being taken again. A listing may be stale by
  the time of the claim, so the claim reads the job again.
- `finishWith` records the answer to one attempt: done, failed, or due again after a backoff. The
  attempt is named by the job's `lease`, which every claim and every finish changes, so an answer
  to an older attempt, or a second answer to this one, changes nothing.
- `cancel` stops a job that has not ended.

Claims, finishes and cancels write a job through `write`, which tells the hook `onEnd` of every
job that ends, in the transaction that ends it (`Ending`): done, failed, cancelled, or a row
whose work does not read.

Each decision is a pure function of the job (`Config.claimed`, `Config.finished`); the
transactions only read and write rows, and the worker (`Lanes/Db/Lease.lean`) only carries
them. Every limit is in `Config`.

Use it for work that must happen after a commit and survive a restart: an outside call, an
email, a charge, a task on a schedule. Declare the table as a `Queue`, `enqueue` the work in the
transaction that decides it, and run it with an `App.Worker` in the application's `App.Writes`
(`workers`), whose calls over HTTP carry each run's idempotency key (`Jobs.http`). Instead of:
an outside call made inside a handler or a transaction, a queue in process memory, or a loop with
a sleep.
-/

@[expose] public section

namespace Lanes.Db.Jobs

open Lanes.Db.Sql hiding Column

inductive Status where
  | pending
  | done
  | failed
  | cancelled
  deriving DecidableEq, Repr, Hashable

def Status.code : Status → Int64
  | .pending => 0
  | .done => 1
  | .failed => 2
  | .cancelled => 3

def Status.ofCode (i : Int64) : Option Status :=
  if i = 0 then some .pending else if i = 1 then some .done
  else if i = 2 then some .failed else if i = 3 then some .cancelled else none

theorem Status.ofCode_code (s : Status) : Status.ofCode s.code = some s := by
  cases s <;> decide

/-- How a job's work is written in its row, and read back. -/
structure Payload (W : Type) where
  encode : W → String
  decode : String → Option W

namespace Payload

/-- `decode` reads back what `encode` wrote. -/
class Lawful {W : Type} (p : Payload W) : Prop where
  decode_encode : ∀ w, p.decode (p.encode w) = some w

export Lawful (decode_encode)

theorem encode_inj {A : Type} (p : Payload A) [p.Lawful] {a b : A} (h : p.encode a = p.encode b) :
    a = b := by
  simpa [decode_encode] using congrArg p.decode h

def text : Payload String := { encode := id, decode := some }

instance : text.Lawful := ⟨fun _ => rfl⟩

def int64 : Payload Int64 where
  encode i := toString i.toInt
  decode s := s.toInt?.map Int64.ofInt

instance : int64.Lawful :=
  ⟨fun i => by
    simp only [int64, Int.toString_eq_repr, Int.toInt?_repr, Option.map_some, Int64.ofInt_toInt]⟩

/-- Another type, through a map each way that gets each value back. -/
def iso {A B : Type} (p : Payload A) (to : B → A) (of : A → B) (_ : ∀ b, of (to b) = b) : Payload B where
  encode b := p.encode (to b)
  decode s := (p.decode s).map of

instance {A B : Type} (p : Payload A) [p.Lawful] (to : B → A) (of : A → B) (h : ∀ b, of (to b) = b) :
    (p.iso to of h).Lawful :=
  ⟨fun b => by simp [iso, decode_encode, h]⟩

/-- Two values, the first written without `:`, then `:`, then the second. -/
def pair {A B : Type} (p : Payload A) (q : Payload B) (_ : ∀ a, ∀ c ∈ (p.encode a).toList, c ≠ ':') :
    Payload (A × B) where
  encode ab := p.encode ab.1 ++ ":" ++ q.encode ab.2
  decode s :=
    match s.toList.dropWhile (· != ':') with
    | ':' :: rest => do
      let a ← p.decode (String.ofList (s.toList.takeWhile (· != ':')))
      let b ← q.decode (String.ofList rest)
      pure (a, b)
    | _ => none

instance {A B : Type} (p : Payload A) [p.Lawful] (q : Payload B) [q.Lawful]
    (hp : ∀ a, ∀ c ∈ (p.encode a).toList, c ≠ ':') : (p.pair q hp).Lawful :=
  ⟨fun ab => by
    obtain ⟨a, b⟩ := ab
    have hl : (p.encode a ++ ":" ++ q.encode b).toList = (p.encode a).toList ++ ':' :: (q.encode b).toList := by
      simp
    have hpos : ∀ c ∈ (p.encode a).toList, (c != ':') = true := fun c hc => by simpa using hp a c hc
    simp only [pair, hl, List.dropWhile_append_of_pos hpos, List.takeWhile_append_of_pos hpos]
    simp [List.dropWhile, List.takeWhile, String.ofList_toList, decode_encode]⟩

theorem nat_colon (n : Nat) : ∀ c ∈ n.repr.toList, c ≠ ':' := by
  intro c hc heq
  subst heq
  rw [Nat.toList_repr] at hc
  have := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
  revert this; decide

theorem int64_colon (i : Int64) : ∀ c ∈ (int64.encode i).toList, c ≠ ':' := by
  intro c hc
  simp only [int64, Int.toString_eq_repr, Int.repr_eq_ite] at hc
  split at hc
  · exact nat_colon _ c hc
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; subst hc; decide
    · exact nat_colon _ c hc

def bool : Payload Bool where
  encode b := if b then "1" else "0"
  decode
    | "1" => some true
    | "0" => some false
    | _ => none

instance : bool.Lawful := ⟨fun b => by cases b <;> rfl⟩

theorem bool_colon (b : Bool) : ∀ c ∈ (bool.encode b).toList, c ≠ ':' := by
  cases b <;> decide

def nat : Payload Nat where
  encode n := toString n
  decode s := s.toNat?

instance : nat.Lawful := ⟨fun n => by simp [nat, Nat.toNat?_repr]⟩

def option {A : Type} (p : Payload A) : Payload (Option A) where
  encode
    | none => "0"
    | some a => "1:" ++ p.encode a
  decode s :=
    match s.toList with
    | ['0'] => some none
    | '1' :: ':' :: rest => (p.decode (String.ofList rest)).map some
    | _ => none

instance {A : Type} (p : Payload A) [p.Lawful] : p.option.Lawful :=
  ⟨fun
    | none => rfl
    | some a => by simp [option, String.toList_append, String.ofList_toList, decode_encode]⟩

def sum {A B : Type} (p : Payload A) (q : Payload B) : Payload (A ⊕ B) where
  encode
    | .inl a => "L:" ++ p.encode a
    | .inr b => "R:" ++ q.encode b
  decode s :=
    match s.toList with
    | 'L' :: ':' :: rest => (p.decode (String.ofList rest)).map .inl
    | 'R' :: ':' :: rest => (q.decode (String.ofList rest)).map .inr
    | _ => none

instance {A B : Type} (p : Payload A) [p.Lawful] (q : Payload B) [q.Lawful] : (p.sum q).Lawful :=
  ⟨fun
    | .inl a => by simp [sum, String.toList_append, String.ofList_toList, decode_encode]
    | .inr b => by simp [sum, String.toList_append, String.ofList_toList, decode_encode]⟩

/-- The work as JSON text (`Json.text`, `Json.ofText?`). It is lawful where `W` is `PlainJson`,
as a `lanes_data` type of such fields is (`Lanes/Db/JobsSound.lean`). -/
def json {W : Type} [ToJson W] [FromJson W] : Payload W where
  encode := Json.text
  decode := Json.ofText?

end Payload

structure Job (W : Type) where
  id : Int64
  /-- The requester's name for the job, unique in its table. -/
  key : String
  work : W
  due_ms : Int64
  status : Status
  /-- The attempts of this run: claims since it was enqueued or last succeeded. -/
  attempts : Int64
  /-- Names the current attempt: every claim and every finish changes it. -/
  lease : Int64
  /-- 0 for a job that runs once; otherwise it runs again this long after each success. -/
  every_ms : Int64 := 0
  /-- The runs that succeeded. -/
  runs : Int64 := 0
  /-- Why the last attempt failed, if it did. -/
  note : String := ""
  /-- When the job was enqueued, in milliseconds since the epoch. -/
  created_at_ms : Int64 := 0
  deriving DecidableEq, Repr, Hashable

/-- One run of a job: what the idempotency key of its attempts names. -/
@[ext] structure Run where
  job : Int64
  number : Int64
  deriving DecidableEq, Repr, Hashable

/-- The run the job's next attempt is of. -/
def Job.run {W : Type} (j : Job W) : Run := ⟨j.id, j.runs⟩

def Run.payload : Payload Run :=
  (Payload.pair .int64 .int64 Payload.int64_colon).iso (fun r => (r.job, r.number))
    (fun p => ⟨p.1, p.2⟩) fun _ => rfl

instance : Run.payload.Lawful := by unfold Run.payload; infer_instance

/-- What comes before a run in its key, without `:`, so that it ends where the run begins. -/
abbrev KeyName := { s : String // ∀ c ∈ s.toList, c ≠ ':' }

def KeyName.of? (s : String) : Option KeyName :=
  if h : ∀ c ∈ s.toList, c ≠ ':' then some ⟨s, h⟩ else none

def KeyName.payload : Payload KeyName where
  encode name := name.val
  decode := KeyName.of?

instance : KeyName.payload.Lawful :=
  ⟨fun name => by simpa [KeyName.payload, KeyName.of?] using name.property⟩

theorem KeyName.payload_colon (name : KeyName) :
    ∀ c ∈ (KeyName.payload.encode name).toList, c ≠ ':' := name.property

def Run.keyPayload : Payload (KeyName × Run) :=
  .pair KeyName.payload Run.payload KeyName.payload_colon

instance : Run.keyPayload.Lawful := by unfold Run.keyPayload; infer_instance

/-- The run's idempotency key: `name`, `:`, the job's id, `:`, the run's number. -/
def Run.key (r : Run) (name : KeyName) : String := Run.keyPayload.encode (name, r)

/-- Two runs never share a key, under one name or under two. -/
theorem Run.key_inj {a b : Run} {m n : KeyName} (h : a.key m = b.key n) : m = n ∧ a = b := by
  simpa using Run.keyPayload.encode_inj h

def Run.next (r : Run) : Run := { r with number := r.number + 1 }

theorem Run.next_ne (r : Run) : r.next ≠ r := by simp [Run.next, Run.ext_iff]

/-- The key an attempt carries: the run's, or one the job's work names. A named key is sent as
it is at the first run, as the application's own calls send it, and with `:` and the run's
number at a later one. -/
def Run.sentKey (name : KeyName) (named : Option KeyName) (r : Run) : String :=
  match named with
  | none => r.key name
  | some k => if r.number = 0 then k.val else k.val ++ ":" ++ Payload.int64.encode r.number

/-- Two attempts under one key are of one run, or of runs of one number whose works name one
key. -/
theorem Run.sentKey_inj {m n : KeyName} {j k : Option KeyName} {a b : Run}
    (h : a.sentKey m j = b.sentKey n k) :
    (j = none ∧ k = none ∧ m = n ∧ a = b) ∨ (j.isSome ∧ j = k ∧ a.number = b.number) := by
  have zero : ∀ x : KeyName, x.val.toList.count ':' = 0 := fun x =>
    List.count_eq_zero.mpr fun hc => x.property _ hc rfl
  have int : ∀ i : Int64, (Payload.int64.encode i).toList.count ':' = 0 := fun i =>
    List.count_eq_zero.mpr fun hc => Payload.int64_colon i _ hc rfl
  have two : ∀ (x : KeyName) (r : Run), (r.key x).toList.count ':' = 2 := fun x r => by
    simp [Run.key, Run.keyPayload, Run.payload, KeyName.payload, Payload.pair, Payload.iso, zero, int]
  have hc := congrArg (fun s : String => s.toList.count ':') h
  cases j with
  | none =>
    cases k with
    | none => exact .inl ⟨rfl, rfl, Run.key_inj h⟩
    | some k => simp only [sentKey, two] at hc; split at hc <;> simp [zero, int] at hc
  | some j =>
    cases k with
    | none => simp only [sentKey, two] at hc; split at hc <;> simp [zero, int] at hc
    | some k =>
      refine .inr ⟨rfl, ?_⟩
      simp only [sentKey] at h hc
      split at h <;> split at h
      · next h1 h2 => exact ⟨congrArg some (Subtype.ext h), h1.trans h2.symm⟩
      · next h1 h2 => rw [ite_eq_left h1, ite_eq_right h2] at hc; simp [zero, int] at hc
      · next h1 h2 => rw [ite_eq_right h1, ite_eq_left h2] at hc; simp [zero, int] at hc
      · have := (Payload.pair KeyName.payload .int64 KeyName.payload_colon).encode_inj
          (a := (j, a.number)) (b := (k, b.number)) h
        simp only [Prod.mk.injEq] at this
        exact ⟨congrArg some this.1, this.2⟩

/-- Two runs of a job in a row never share a key. -/
theorem Run.key_next_ne (r : Run) (name : KeyName) : r.next.key name ≠ r.key name :=
  fun h => r.next_ne (Run.key_inj h).2

/-- `j'` is `j` after a claim, a finish or a cancel: its id, key, work, period and creation time
are `j`'s, its run never goes back, and is unchanged if it runs once. -/
def Job.Same {W : Type} (j j' : Job W) : Prop :=
  j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧
    j'.created_at_ms = j.created_at_ms ∧ j.runs ≤ j'.runs ∧ (¬ 0 < j.every_ms → j'.runs = j.runs)

/-- Every limit is explicit. -/
structure Config where
  /-- The most jobs a worker has out at once. -/
  batch_max : Nat := 16
  /-- Attempts of one run, at least one. -/
  attempts_max : Nat := 5
  /-- How long a claimed job is held: it is due again after this if no answer is recorded.
  Longer than an attempt's deadline (`Lease.Config.attempt_ms`). -/
  lease_ms : Nat := 60000
  /-- The wait after the first failed attempt; it doubles after each, up to `backoff_max_ms`. -/
  backoff_ms : Nat := 1000
  backoff_max_ms : Nat := 60000
  /-- The longest note kept, in characters. -/
  note_max : Nat := 200
  deriving Repr

/-- What the worker made of an attempt's answer. -/
lanes_data inductive Verdict where
  | ok
  /-- A failure worth another attempt, or no answer. -/
  | retry (why : String)
  /-- A failure no attempt will mend. -/
  | fatal (why : String)
  deriving DecidableEq, Repr, Hashable, Sample

namespace Config

variable (cfg : Config)

/-- Clamp a `Nat` millisecond duration into `[0, Int64.maxValue]` so `Int64.ofNat` never wraps
negative on large `lease_ms`, `claim_ms`, or `backoff_max_ms`. -/
def clampMs (n : Nat) : Int64 :=
  Int64.ofNat (min n Int64.maxValue.toInt.toNat)

/-- Saturating signed 64-bit millisecond addition: when `delta_ms > 0` would overflow
`Int64.maxValue`, clamps to `Int64.maxValue` instead of wrapping negative into an infinite tight
loop. -/
def addMsSat (now_ms delta_ms : Int64) : Int64 :=
  if 0 < delta_ms.toInt && Int64.maxValue.toInt - delta_ms.toInt < now_ms.toInt then
    Int64.maxValue
  else
    now_ms + delta_ms

/-- Effective attempt limit, normalized to at least `1` so `attempts_max := 0` never dead-letters a
job before its first attempt. -/
def attemptsLimit : Nat :=
  max 1 cfg.attempts_max

/-- Backoff clamped to `[0, Int64.maxValue]`. -/
def backoff (attempts : Int64) : Int64 :=
  let shift := min (attempts.toInt.toNat - 1) 30
  clampMs (min cfg.backoff_max_ms (cfg.backoff_ms * 2 ^ shift))

/-- A note, without `NUL` (which text may not hold) and within `note_max`. -/
def clean (why : String) : String :=
  String.ofList ((why.toList.filter (· != '\x00')).take cfg.note_max)

/-- Whether the job's attempts of this run are all used. -/
def spent {W : Type} (j : Job W) : Bool :=
  decide (j.attempts.toInt < 0 ∨ cfg.attemptsLimit ≤ j.attempts.toInt.toNat)

/-- A due job, as a claim at `now_ms` leaves it: leased for another attempt, or failed if its
attempts are spent (the last one's lease ran out with no answer recorded). The lease is clamped
and `now_ms + lease_ms` saturates at `Int64.maxValue`. -/
def claimed {W : Type} (now_ms : Int64) (j : Job W) : Job W :=
  if cfg.spent j then { j with status := .failed, lease := j.lease + 1, note := "no answer to the last attempt" }
  else { j with attempts := j.attempts + 1, lease := j.lease + 1, due_ms := addMsSat now_ms (clampMs cfg.lease_ms) }

/-- A leased job, as the answer to its attempt leaves it. A periodic job whose `runs` reached
`Int64.maxValue` is failed instead of wrapping `runs` around, and its next due time and backoff
saturate at `Int64.maxValue`. -/
def finished {W : Type} (now_ms : Int64) (j : Job W) : Verdict → Job W
  | .ok =>
    if 0 < j.every_ms then
      if j.runs < Int64.maxValue then
        { j with lease := j.lease + 1, due_ms := addMsSat now_ms j.every_ms, attempts := 0, note := "", runs := j.runs + 1 }
      else { j with lease := j.lease + 1, status := .failed, note := "the job's runs reached the limit" }
    else { j with lease := j.lease + 1, status := .done, note := "" }
  | .fatal why => { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
  | .retry why =>
    if cfg.spent j then { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
    else { j with lease := j.lease + 1, due_ms := addMsSat now_ms (cfg.backoff j.attempts), note := cfg.clean why }

end Config

/-! ## The table -/

/-- The key is unique: a second job under one key is refused by the index itself. -/
def byKey : Index := { name := "by_key", columns := [1], unique := true }

/-- Pending jobs by the time they are due, then by id: the order `due` reads them in. -/
def byDue : Index := { name := "by_due", columns := [4, 3, 0] }

/-! ## Native `DbM` / `TableRef` API (single safe path with poison-pill isolation & clamping) -/

/-- Physical jobs table row for `DbM` / `TableRef`, storing the encoded `work : String` and raw
`status : Int64` directly so `TableCodec.toRow_of_ofRow` holds unconditionally and corrupt/poison-pill
payloads can be inspected and dead-lettered cleanly inside `DbM` without aborting SQL decoding. -/
structure JobRow where
  id : Int64
  key : String
  work : String
  due_ms : Int64
  status : Int64
  attempts : Int64
  lease : Int64
  every_ms : Int64 := 0
  note : String := ""
  created_at_ms : Int64 := 0
  runs : Int64 := 0
  deriving DecidableEq, Repr, Hashable

namespace JobRow

open RowCodec in
/-- The columns of a jobs table, as `lanes_data` writes a table's, whatever its name. -/
def columns : RowCodec JobRow :=
  (column "id" |>.pair <| column "key" |>.pair <| column "work" |>.pair <| column "due_ms" |>.pair <|
    column "status" |>.pair <| column "attempts" |>.pair <| column "lease" |>.pair <|
    column "every_ms" |>.pair <| column "note" |>.pair <| column "created_at_ms" |>.pair <|
    column "runs" |>.pair unit).map
    (fun r => (r.id, r.key, r.work, r.due_ms, r.status, r.attempts, r.lease, r.every_ms, r.note,
      r.created_at_ms, r.runs, ()))
    (fun (id, key, work, due_ms, status, attempts, lease, every_ms, note, created_at_ms, runs, ()) =>
      { id, key, work, due_ms, status, attempts, lease, every_ms, note, created_at_ms, runs })
    (fun _ => rfl) (fun _ => rfl)

def tableCodec (name : String) : TableCodec Int64 JobRow :=
  RowCodec.tableCodec columns name 1 [byKey, byDue] false (RowCodec.column "id") (·.id) fun _ => rfl

abbrev table (name : String) : Table := (tableCodec name).table

abbrev toRow (r : JobRow) : Row := (tableCodec "").toRow r

/-- `t` stores a job's key, due time, and status in columns 1, 3, and 4, and keys rows by `r.id`. -/
structure Layout (t : TableCodec Int64 JobRow) : Prop where
  keyGet : ∀ r, (t.toRow r).getD 1 .null = .text r.key
  keySet : ∀ r k, (t.toRow r).set 1 (.text k) = t.toRow { r with key := k }
  keyValid : 1 < t.table.columns.length
  dueGet : ∀ r, (t.toRow r).getD 3 .null = .int r.due_ms
  dueSet : ∀ r d, (t.toRow r).set 3 (.int d) = t.toRow { r with due_ms := d }
  dueValid : 3 < t.table.columns.length
  statusGet : ∀ r, (t.toRow r).getD 4 .null = .int r.status
  statusSet : ∀ r s, (t.toRow r).set 4 (.int s) = t.toRow { r with status := s }
  statusValid : 4 < t.table.columns.length
  keyOf_eq : ∀ r, t.keyOf r = r.id

theorem tableCodec_layout (name : String) : Layout (tableCodec name) where
  keyGet _ := rfl
  keySet _ _ := rfl
  keyValid := (by decide : 1 < 11)
  dueGet _ := rfl
  dueSet _ _ := rfl
  dueValid := (by decide : 3 < 11)
  statusGet _ := rfl
  statusSet _ _ := rfl
  statusValid := (by decide : 4 < 11)
  keyOf_eq _ := rfl

/-- Proves a `Layout` of a concrete or symbolic `JobRow.tableCodec` table. -/
macro "job_layout" : tactic =>
  `(tactic| first | exact Lanes.Db.Jobs.JobRow.tableCodec_layout _ | (constructor <;> first | decide | (intros; rfl)))

def colKey {t : TableCodec Int64 JobRow} (layout : Layout t) : Column t String :=
  Column.of t 1 "key" (·.key) (fun r k => { r with key := k })
    layout.keyGet layout.keySet layout.keyValid

def colDueMs {t : TableCodec Int64 JobRow} (layout : Layout t) : Column t Int64 :=
  Column.of t 3 "due_ms" (·.due_ms) (fun r d => { r with due_ms := d })
    layout.dueGet layout.dueSet layout.dueValid

def colStatus {t : TableCodec Int64 JobRow} (layout : Layout t) : Column t Int64 :=
  Column.of t 4 "status" (·.status) (fun r s => { r with status := s })
    layout.statusGet layout.statusSet layout.statusValid

end JobRow

/-- Whether a physical `JobRow`'s attempts of this run are all used (identical to `Config.spent`
on decoded rows; evaluated in SQL by the `FOR UPDATE SKIP LOCKED` claim path). -/
def Config.spentRaw (cfg : Config) (r : JobRow) : Bool :=
  decide (r.attempts.toInt < 0 ∨ cfg.attemptsLimit ≤ r.attempts.toInt.toNat)

/-- Hot-path row update performed by PostgreSQL `FOR UPDATE SKIP LOCKED` on an unspent pending
due row: increments `attempts` and `lease`, and advances `due_ms` to `addMsSat now_ms (clampMs cfg.lease_ms)`. -/
def Config.leaseRaw (cfg : Config) (now_ms : Int64) (r : JobRow) : JobRow :=
  { r with
    attempts := r.attempts + 1
    lease := r.lease + 1
    due_ms := addMsSat now_ms (clampMs cfg.lease_ms) }

/-- How a job ended, as a hook is told in the transaction that ends it. -/
inductive Ending (W : Type) where
  | done (job : Job W)
  /-- By a fatal answer, a retry with no attempts left, a claim that found the attempts spent, or a
  schedule whose runs reached their limit. -/
  | failed (job : Job W)
  | cancelled (job : Job W)
  /-- A row whose work or status does not read, failed by a claim or cancelled. -/
  | unreadable (row : JobRow)
  deriving DecidableEq, Repr

/-- The ending of a job as written, if it ended. -/
def Ending.of? {W : Type} (j : Job W) : Option (Ending W) :=
  match j.status with
  | .pending => none
  | .done => some (.done j)
  | .failed => some (.failed j)
  | .cancelled => some (.cancelled j)

/-- A jobs table bound to its `TableRef` and payload codec, with its column layout proved once. -/
structure Queue (Db W : Type) [DbState Db] where
  ref : TableRef Db Int64 JobRow
  payload : Payload W
  layout : JobRow.Layout ref.codec := by job_layout

/-- A jobs queue whose work is encoded as JSON (`Payload.json`). -/
def Queue.json {Db W : Type} [DbState Db] [ToJson W] [FromJson W]
    (ref : TableRef Db Int64 JobRow)
    (layout : JobRow.Layout ref.codec := by job_layout) : Queue Db W where
  ref := ref
  payload := Payload.json
  layout := layout

@[simp] theorem Queue.json_ref {Db W : Type} [DbState Db] [ToJson W] [FromJson W]
    (ref : TableRef Db Int64 JobRow) (layout : JobRow.Layout ref.codec) :
    (Queue.json (W := W) ref layout).ref = ref := rfl

@[simp] theorem Queue.json_payload {Db W : Type} [DbState Db] [ToJson W] [FromJson W]
    (ref : TableRef Db Int64 JobRow) (layout : JobRow.Layout ref.codec) :
    (Queue.json (W := W) ref layout).payload = Payload.json := rfl

/-- Options for `Queue.enqueueWithId`. -/
structure EnqueueSpec (W : Type) where
  id : Int64
  key : String
  work : W
  due_ms : Int64
  every_ms : Int64 := 0
  created_at_ms : Int64 := 0

/-- The job `Queue.enqueueWithId` adds for `spec`: pending, under lease 0, never attempted. -/
def EnqueueSpec.job {W : Type} (spec : EnqueueSpec W) : Job W :=
  { id := spec.id, key := spec.key, work := spec.work, due_ms := spec.due_ms,
    status := .pending, attempts := 0, lease := 0,
    every_ms := spec.every_ms, created_at_ms := spec.created_at_ms }

section
variable {W : Type} (spec : EnqueueSpec W)
/-- The job of `spec`, field by field: pending, under lease 0, never attempted. -/
theorem EnqueueSpec.job_eq : spec.job =
    { id := spec.id, key := spec.key, work := spec.work, due_ms := spec.due_ms,
      status := .pending, attempts := 0, lease := 0,
      every_ms := spec.every_ms, created_at_ms := spec.created_at_ms } := rfl
@[simp] theorem EnqueueSpec.job_id : spec.job.id = spec.id := rfl
@[simp] theorem EnqueueSpec.job_key : spec.job.key = spec.key := rfl
@[simp] theorem EnqueueSpec.job_work : spec.job.work = spec.work := rfl
@[simp] theorem EnqueueSpec.job_due_ms : spec.job.due_ms = spec.due_ms := rfl
@[simp] theorem EnqueueSpec.job_status : spec.job.status = .pending := rfl
@[simp] theorem EnqueueSpec.job_attempts : spec.job.attempts = 0 := rfl
@[simp] theorem EnqueueSpec.job_lease : spec.job.lease = 0 := rfl
@[simp] theorem EnqueueSpec.job_every_ms : spec.job.every_ms = spec.every_ms := rfl
@[simp] theorem EnqueueSpec.job_created_at_ms : spec.job.created_at_ms = spec.created_at_ms := rfl
end

namespace Queue

variable {Db W : Type} [DbState Db] (q : Queue Db W)

abbrev name : String := q.ref.name
abbrev table : Table := q.ref.table

def encodeJobRow (j : Job W) : JobRow where
  id := j.id
  key := j.key
  work := q.payload.encode j.work
  due_ms := j.due_ms
  status := j.status.code
  attempts := j.attempts
  lease := j.lease
  every_ms := j.every_ms
  note := j.note
  created_at_ms := j.created_at_ms
  runs := j.runs

def decodeJobRow (r : JobRow) : Option (Job W) := do
  let work ← q.payload.decode r.work
  let status ← Status.ofCode r.status
  some { id := r.id, key := r.key, work, due_ms := r.due_ms, status,
         attempts := r.attempts, lease := r.lease, every_ms := r.every_ms,
         note := r.note, created_at_ms := r.created_at_ms, runs := r.runs }

theorem decodeJobRow_encodeJobRow [q.payload.Lawful] (j : Job W) :
    q.decodeJobRow (q.encodeJobRow j) = some j := by
  simp [decodeJobRow, encodeJobRow, Payload.decode_encode, Status.ofCode_code]

inductive Enqueued where
  | added (id : Int64)
  /-- A job holds the key already: nothing was added. -/
  | already (id : Int64)
  deriving DecidableEq, Repr, Hashable

/-- Headroom reserved below `Table.rowBytes_max` on `enqueue` so a near-1MB job can still fit a
diagnostic failure `note` (up to `200` 4-byte UTF-8 characters = `800` bytes) when transitioning
to `.failed`. -/
private def noteHeadroom_bytes : Nat := 800

/-- Maximum row size accepted by `enqueue`, leaving `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
private def maxEnqueuedRowBytes : Nat := Table.rowBytes_max - noteHeadroom_bytes

/-- Whether `j`'s row leaves `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
@[irreducible, no_expose] def fitsHeadroom (j : Job W) : Bool :=
  decide (q.table.rowBytes (JobRow.toRow (q.encodeJobRow j)) ≤ maxEnqueuedRowBytes)

/-- **A job fits when its row's bytes leave 800 below `Table.rowBytes_max`**: what
`fitsHeadroom` decides, for a proof that bounds the bytes of a row it enqueues. -/
theorem fitsHeadroom_iff (j : Job W) :
    q.fitsHeadroom j = true ↔
      q.table.rowBytes (JobRow.toRow (q.encodeJobRow j)) ≤ Table.rowBytes_max - 800 := by
  unfold fitsHeadroom maxEnqueuedRowBytes noteHeadroom_bytes
  simp

/-- Why `enqueueWithId` added no job and found none under the key. -/
inductive EnqueueError where
  /-- A job under another key holds the id. Final for a requester's id; a drawn id can be drawn
  again. -/
  | idTaken
  /-- The job's row leaves no room below `Table.rowBytes_max` for a failure note. Final. -/
  | noHeadroom
  deriving DecidableEq, Repr, Hashable

/-- Enqueue a job with an explicit `id` inside `TxnM`, reserving `noteHeadroom_bytes` below
`Table.rowBytes_max` and deduplicating on the unique `key`. A job that cannot be added aborts with
`onErr` of the reason. -/
def enqueueWithId {E : Type} (spec : EnqueueSpec W) (onErr : EnqueueError → E) :
    TxnM Db E Enqueued := do
  let job := spec.job
  if q.fitsHeadroom job then
    if ← q.ref.insert (q.encodeJobRow job) then
      pure (.added spec.id)
    else
      match ← q.ref.scanWhere ((JobRow.colKey q.layout).eq spec.key) .pk 1 with
      | r :: _ => pure (.already r.id)
      | [] => .abort (onErr .idTaken)
  else
    .abort (onErr .noHeadroom)

/-- Enqueue a job allocating a fresh `id` via `DbM.freshId` and stamping `created_at_ms` from
`DbM.nowMs`. -/
def enqueue {E : Type} (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (onErr : EnqueueError → E := by exact id) :
    TxnM Db E Enqueued := do
  let id ← DbM.freshId
  let created_at_ms ← DbM.nowMs
  q.enqueueWithId { id, key, work, due_ms, every_ms, created_at_ms } onErr

/-- Read-only query listing up to `limit` pending job ids due by `now_ms`, earliest first.
Because `JobRow` keeps `work` as raw text, unreadable poison-pill rows never block listing. -/
def listDue {E : Type} {eff : Effect} (now_ms : Int64) (limit : Nat) :
    DbM eff Db E (List Int64) := do
  let colDue := JobRow.colDueMs q.layout
  let colSt := JobRow.colStatus q.layout
  let rows ← q.ref.scanWhere ((colSt.eq Status.pending.code).and (colDue.le now_ms))
    colDue.asc (min limit Scan.limit_max)
  return rows.map (·.id)

/-- Pure model of PostgreSQL `SELECT ... WHERE status = 0 AND due_ms <= now_ms ORDER BY due_ms, id
LIMIT (min limit Scan.limit_max) FOR UPDATE SKIP LOCKED`: filters out currently locked rows
(`held r.id = true`) *before* applying `LIMIT`, so arbitrarily many earlier held rows never starve
a later eligible due row. -/
def dueSkipRows (held : Int64 → Bool) (now_ms : Int64) (limit : Nat)
    (t : TableMap Int64 JobRow) : List JobRow :=
  let colDue := JobRow.colDueMs q.layout
  let colSt := JobRow.colStatus q.layout
  let pred (r : JobRow) : Bool :=
    ((colSt.eq Status.pending.code).and (colDue.le now_ms)).eval r && !held r.id
  t.scanInOrder pred colDue.asc.before (min limit Scan.limit_max)

/-- Read-only query listing up to `limit` pending job ids due by `now_ms`, earliest first,
skipping any row whose id is currently locked by another concurrent claimer (`held id = true`),
within a single `Scan.limit_max` scan (`dueSkipRows` models pre-`LIMIT` skipping over the full
table). -/
def listDueSkip {E : Type} {eff : Effect} (held : Int64 → Bool) (now_ms : Int64) (limit : Nat) :
    DbM eff Db E (List Int64) := do
  let colDue := JobRow.colDueMs q.layout
  let colSt := JobRow.colStatus q.layout
  let rows ← q.ref.scanWhere ((colSt.eq Status.pending.code).and (colDue.le now_ms))
    colDue.asc Scan.limit_max
  return ((rows.filter fun r => !held r.id).take (min limit Scan.limit_max)).map (·.id)

/-- The row as written: itself, or without its note when only that fits the table. -/
def fit (r : JobRow) : Option JobRow :=
  if q.table.admits (JobRow.toRow r) then some r
  else if q.table.admits (JobRow.toRow { r with note := "" }) then some { r with note := "" }
  else none

/-- The ending of the job a row holds, if it ended. -/
def ending? (r : JobRow) : Option (Ending W) :=
  match q.decodeJobRow r with
  | some j => Ending.of? j
  | none => if r.status = Status.pending.code then none else some (.unreadable r)

/-- Write `r` over the row of its id, cut to fit, and tell `onEnd` in the same transaction if its
job ended: the row written, if one was. Every transaction that changes a job writes through it. -/
def write {E : Type} (onEnd : Ending W → TxnM Db E Unit) (r : JobRow) : TxnM Db E (Option JobRow) :=
  match q.fit r with
  | none => pure none
  | some rf => do
    if ← q.ref.replace rf then
      match q.ending? rf with
      | some e => onEnd e
      | none => pure ()
      pure (some rf)
    else pure none

/-- Claim the job `id` at `now_ms`: lease it (`Config.claimed`), or fail it if its attempts are
spent. A row whose work does not read is failed. -/
def claim {E : Type} (cfg : Config) (onEnd : Ending W → TxnM Db E Unit) (id now_ms : Int64) :
    TxnM Db E (Option (Job W)) := do
  match ← q.ref.get id with
  | none => pure none
  | some raw =>
    match q.decodeJobRow raw with
    | some j =>
      if j.status = .pending ∧ j.due_ms ≤ now_ms then
        let j' := cfg.claimed now_ms j
        match ← q.write onEnd (q.encodeJobRow j') with
        | some rf =>
          let jw := { j' with note := rf.note }
          pure (if jw.status = .pending then some jw else none)
        | none => pure none
      else pure none
    | none =>
      if raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms then do
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1,
                             note := cfg.clean "unreadable job payload" }
        let _ ← q.write onEnd dl
        pure none
      else pure none

/-- Dead-letter a pending row at `id` only if it still holds `lease` AND its payload still fails
to decode (`decodeJobRow raw = none`). Used by `Store.claimDue` after `FOR UPDATE SKIP LOCKED`
so poison-pill cleanup never claims or mutates a concurrently repaired or re-leased row. -/
def deadLetterUnreadable {E : Type} (cfg : Config) (onEnd : Ending W → TxnM Db E Unit)
    (id lease : Int64) : TxnM Db E Bool := do
  match ← q.ref.get id with
  | none => pure false
  | some raw =>
    match q.decodeJobRow raw with
    | some _ => pure false
    | none =>
      if raw.status = Status.pending.code ∧ raw.lease = lease then
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1,
                             note := cfg.clean "unreadable job payload" }
        return (← q.write onEnd dl).isSome
      else pure false

/-- Record the verdict `v` on the attempt `lease` of job `id` (`Config.finished`): whether it
counted. -/
def finishWith {E : Type} (cfg : Config) (onEnd : Ending W → TxnM Db E Unit)
    (id lease now_ms : Int64) (v : Verdict) : TxnM Db E Bool := do
  match ← q.ref.get id with
  | none => pure false
  | some raw =>
    match q.decodeJobRow raw with
    | none => pure false
    | some j =>
      if j.status = .pending ∧ j.lease = lease then
        return (← q.write onEnd (q.encodeJobRow (cfg.finished now_ms j v))).isSome
      else pure false

/-- Prune all terminal jobs (`.done`, `.failed`, `.cancelled`, including dead-lettered poison-pill
rows) with `due_ms < cutoff_ms`, leaving every `.pending` job untouched. -/
def pruneTerminalBefore {E : Type} (cutoff_ms : Int64) : TxnM Db E Nat :=
  let colDue := JobRow.colDueMs q.layout
  let colSt := JobRow.colStatus q.layout
  q.ref.deleteWhereCount ((colSt.ne Status.pending.code).and (colDue.lt cutoff_ms))

/-- Cancel the pending job under `key`, if any. -/
def cancel {E : Type} (onEnd : Ending W → TxnM Db E Unit) (key : String) : TxnM Db E Bool := do
  match ← q.ref.scanWhere ((JobRow.colKey q.layout).eq key) .pk 1 with
  | r :: _ =>
    if r.status = Status.pending.code then
      return (← q.write onEnd { r with status := Status.cancelled.code, lease := r.lease + 1 }).isSome
    else pure false
  | [] => pure false

/-- Look up the job under `key`, if any. Works in both `QueryM` and `TxnM`. -/
def find {E : Type} {eff : Effect} (key : String) : DbM eff Db E (Option (Job W)) := do
  match ← q.ref.scanWhere ((JobRow.colKey q.layout).eq key) .pk 1 with
  | r :: _ => pure (q.decodeJobRow r)
  | [] => pure none

end Queue

end Lanes.Db.Jobs
