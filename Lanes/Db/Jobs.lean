/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration
public import Lanes.Data.Declare
public import Lanes.Db.DbM
public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Json.Parser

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

- `enqueueM` adds a job in the requester's transaction, under a fresh id (`DbM.freshId`);
  `enqueueWithIdM` takes the id from the requester. A key already in the table makes it a no-op,
  which answers the job that holds it: a request that enqueues twice enqueues once. It inserts
  first and looks the key up only when the insert wrote nothing, so that the read of "no job
  holds this key" and the write are one statement.
- `listDueM` reads the ids of the jobs due by `now_ms`, earliest first, at most `limit`. It is a
  query, so it writes nothing and a driver may run it read only.
- `claimM` takes one job by its id, if it is still pending and due by `now_ms`: it is leased, so
  that it is due again `lease_ms` later if no answer comes, and its attempts are counted. A job
  whose attempts are all used is failed instead of being taken again. A listing may be stale by
  the time of the claim, so the claim reads the job again.
- `finishM` records the answer to one attempt: done, failed, or due again after a backoff. The
  attempt is named by the job's `lease`, which every claim and every finish changes, so an answer
  to an older attempt, or a second answer to this one, changes nothing.
- `finishAllM` records the answers to several attempts in one transaction, each as `finishM`
  does: an answer that no longer counts changes nothing and the others are recorded. It records
  every answer it is given: the worker bounds the batch.
- `cancelM` stops a job that has not ended.

Each decision is a pure function of the job (`Config.claimed`, `Config.finished`); the
transactions only read and write rows, and the worker (`Lanes/Db/Worker.lean`) only carries
them. Every limit is in `Config`.
-/

@[expose] public section

namespace Lanes.Db.Jobs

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

/-- The work as JSON text, `Json.compress` of its `toJson`, read with the text's length for the
parser's limits. It is lawful where `W` is `PlainJson`, as a `lanes_data` type of such fields
is (`Lanes/Db/JobsSound.lean`). -/
def json {W : Type} [ToJson W] [FromJson W] : Payload W where
  encode w := (toJson w).compress
  decode s := (Json.parse s s.length s.length).toOption.bind fun j => (fromJson? j).toOption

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
  Longer than an attempt's deadline (`Worker.Config.attempt_ms`). -/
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

/-- The answer to the attempt `lease` of job `id`. -/
lanes_data structure Outcome where
  id : Int64
  lease : Int64
  verdict : Verdict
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
def attemptsMax : Nat :=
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
  decide (j.attempts.toInt < 0 ∨ cfg.attemptsMax ≤ j.attempts.toInt.toNat)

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

/-- A jobs table: its name, and how its work is written. -/
structure Queue (W : Type) where
  /-- A PostgreSQL identifier of at most 56 bytes, so that its indexes' names are too. -/
  name : String
  payload : Payload W

/-- The key is unique: a second job under one key is refused by the index itself. -/
def byKey : Index := { name := "by_key", columns := [1], unique := true }

/-- Pending jobs by the time they are due, then by id: the order `due` reads them in. -/
def byDue : Index := { name := "by_due", columns := [4, 3, 0] }

def columns : List Column :=
  [{ name := "id", ty := .int }, { name := "key", ty := .text }, { name := "work", ty := .text },
   { name := "due_ms", ty := .int }, { name := "status", ty := .int }, { name := "attempts", ty := .int },
   { name := "lease", ty := .int }, { name := "every_ms", ty := .int }, { name := "note", ty := .text },
   { name := "created_at_ms", ty := .int }, { name := "runs", ty := .int }]

namespace Queue

variable {W : Type} (q : Queue W)

def table : Table := { name := q.name, key := 1, columns, indexes := [byKey, byDue] }

end Queue

/-! ## The worker's transactions -/

lanes_data inductive Req where
  | due (now_ms : Int64) (limit : Nat)
  | claim (id now_ms : Int64)
  /-- Every outcome is recorded: its sender bounds the batch (`Worker.Config.finish_max`). -/
  | finish (now_ms : Int64) (outcomes : List Outcome)
  deriving DecidableEq, Repr, Hashable, Sample

inductive Ans (W : Type) where
  | due (ids : List Int64)
  | claimed (job : Option (Job W))
  | finished (counted : List Bool)
  deriving DecidableEq, Repr, Hashable

/-- The kind label for a worker request, for metrics. -/
def Req.kind : Req → String
  | .due .. => "jobs.due"
  | .claim .. => "jobs.claim"
  | .finish .. => "jobs.finish"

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

def table (name : String) : Table :=
  { name, key := 1, columns, indexes := [byKey, byDue] }

def toRow (r : JobRow) : Row :=
  [.int r.id, .text r.key, .text r.work, .int r.due_ms, .int r.status,
   .int r.attempts, .int r.lease, .int r.every_ms, .text r.note, .int r.created_at_ms, .int r.runs]

def ofRow : Row → Option JobRow
  | [.int id, .text key, .text work, .int due_ms, .int status, .int attempts, .int lease,
     .int every_ms, .text note, .int created_at_ms, .int runs] =>
    some { id, key, work, due_ms, status, attempts, lease, every_ms, note, created_at_ms, runs }
  | _ => none

def tableOf (name : String) : TableOf JobRow where
  table := table name
  toRow := toRow
  ofRow := ofRow
  ofRow_toRow _ := rfl

def keyOf (name : String) : KeyOf (tableOf name) Int64 where
  encode i := [.int i]
  decode
    | [.int i] => some i
    | _ => none
  keyOf r := r.id
  decode_encode _ := rfl
  encode_decode {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encode_keyOf _ := rfl

def tableCodec (name : String) : TableCodec Int64 JobRow where
  of := tableOf name
  key := keyOf name
  toRow_of_ofRow {r j} h := by
    dsimp only [tableOf, ofRow] at h
    split at h
    · cases h; rfl
    · cases h

def colKey {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hset : ∀ r k, (t.toRow r).set 1 (.text k) = t.toRow { r with key := k } := by intro r k; rfl)
    (hvalid : 1 < t.table.columns.length := by decide) :
    ColOf t String :=
  ColOf.of t 1 "key" (·.key) (fun r k => { r with key := k }) hget hset hvalid

def colDueMs {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hset : ∀ r d, (t.toRow r).set 3 (.int d) = t.toRow { r with due_ms := d } := by intro r d; rfl)
    (hvalid : 3 < t.table.columns.length := by decide) :
    ColOf t Int64 :=
  ColOf.of t 3 "due_ms" (·.due_ms) (fun r d => { r with due_ms := d }) hget hset hvalid

def colStatus {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hset : ∀ r s, (t.toRow r).set 4 (.int s) = t.toRow { r with status := s } := by intro r s; rfl)
    (hvalid : 4 < t.table.columns.length := by decide) :
    ColOf t Int64 :=
  ColOf.of t 4 "status" (·.status) (fun r s => { r with status := s }) hget hset hvalid

/-- Standalone single-table schema `Db` holding one `JobRow` `TableMap`, for standalone workers
and tests. -/
abbrev StandaloneDb (name : String) := OneTable (tableCodec name)

def standaloneRef (name : String) : TableRef (StandaloneDb name) Int64 JobRow :=
  OneTable.ref (tableCodec name)

end JobRow

namespace Queue

variable {W : Type} (q : Queue W)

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
def noteHeadroom_bytes : Nat := 800

/-- Maximum row size accepted by `enqueue`, leaving `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
def maxEnqueuedRowBytes : Nat := Table.rowBytes_max - noteHeadroom_bytes

/-- Whether `j`'s row leaves `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
@[irreducible] def fitsHeadroom (j : Job W) : Bool :=
  decide (q.table.rowBytes (JobRow.toRow (q.encodeJobRow j)) ≤ maxEnqueuedRowBytes)

/-- Enqueue a job with an explicit `id` inside `TxnME`, reserving `noteHeadroom_bytes` below
`Table.rowBytes_max` and deduplicating on the unique `key`. -/
def enqueueWithIdM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow)
    (id : Int64) (key : String) (work : W) (due_ms : Int64)
    (every_ms : Int64 := 0) (created_at_ms : Int64 := 0)
    (onErr : String → E)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnME Db E Enqueued := do
  let job : Job W :=
    { id, key, work, due_ms, status := .pending, attempts := 0, lease := 0, every_ms, created_at_ms }
  if q.fitsHeadroom job then
    if ← ref.insert (q.encodeJobRow job) then
      pure (.added id)
    else
      match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
      | r :: _ => pure (.already r.id)
      | [] => .abort (onErr "the job's id is taken")
  else
    .abort (onErr "the job row leaves no headroom for a failure note")

/-- Enqueue a job allocating a fresh `id` via `DbM.freshId` and stamping `created_at_ms` from
`DbM.nowMs`. -/
def enqueueM {Db : Type} [Tables Db] (ref : TableRef Db Int64 JobRow)
    (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnM Db Enqueued := do
  let jobId ← DbM.freshId
  let now_ms ← DbM.nowMs
  q.enqueueWithIdM ref jobId key work due_ms every_ms now_ms (fun s => s) hkeyGet hkeySet hkeyValid

/-- Read-only query listing up to `limit` pending job ids due by `now_ms`, earliest first.
Because `JobRow` keeps `work` as raw text, unreadable poison-pill rows never block listing. -/
def listDueM {Db E : Type} [Tables Db] {eff : Effect} (_q : Queue W) (ref : TableRef Db Int64 JobRow)
    (now_ms : Int64) (limit : Nat)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    DbM eff Db E (List Int64) := do
  let colDue := JobRow.colDueMs hdueGet hdueSet hdueValid
  let colSt := JobRow.colStatus hstGet hstSet hstValid
  let rows ← ref.scanWhere ((colSt.eq Status.pending.code).and (colDue.le now_ms))
    colDue.asc (min limit Scan.limit_max)
  return rows.map (·.id)

/-- Single safe `DbM` claim: uses saturating `Int64` lease arithmetic (`claimed`), dead-letters
unreadable poison-pill rows as `.failed` instead of aborting or starving the queue, and falls back
to an empty note if a legacy row is near `Table.rowBytes_max`. -/
def claimM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (id now_ms : Int64) : TxnME Db E (Option (Job W)) := do
  match ← ref.get id with
  | none => pure none
  | some raw =>
    match q.decodeJobRow raw with
    | some j =>
      if j.status = .pending ∧ j.due_ms ≤ now_ms then
        let j' := cfg.claimed now_ms j
        let r' := q.encodeJobRow j'
        if q.table.admits (JobRow.toRow r') then
          discard <| ref.replace r'
          pure (if j'.status = .pending then some j' else none)
        else
          let j'' := { j' with note := "" }
          let r'' := q.encodeJobRow j''
          if q.table.admits (JobRow.toRow r'') then
            discard <| ref.replace r''
            pure (if j''.status = .pending then some j'' else none)
          else pure none
      else pure none
    | none =>
      if raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms then
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1,
                             note := cfg.clean "unreadable job payload" }
        if q.table.admits (JobRow.toRow dl) then
          discard <| ref.replace dl
        else
          let dlBare := { dl with note := "" }
          if q.table.admits (JobRow.toRow dlBare) then
            discard <| ref.replace dlBare
        pure none
      else pure none

/-- Single safe `DbM` finish with an atomic `onFinish` hook: uses saturating `Int64` backoff/period
arithmetic (`finished`), isolates corrupt or oversize rows without aborting the batch, and
runs `onFinish j v` atomically in the same `SERIALIZABLE` transaction (if `onFinish` aborts, the
job row update rolls back too). -/
def finishWithM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit)
    (id lease now_ms : Int64) (v : Verdict) : TxnME Db E Bool := do
  match ← ref.get id with
  | none => pure false
  | some raw =>
    match q.decodeJobRow raw with
    | none => pure false
    | some j =>
      if j.status = .pending ∧ j.lease = lease then
        let j' := cfg.finished now_ms j v
        let r' := q.encodeJobRow j'
        let chosen? : Option JobRow :=
          if q.table.admits (JobRow.toRow r') then some r'
          else
            let r'' := q.encodeJobRow { j' with note := "" }
            if q.table.admits (JobRow.toRow r'') then some r'' else none
        match chosen? with
        | some rf =>
          let ok ← ref.replace rf
          if ok then onFinish j v
          pure ok
        | none => pure false
      else pure false

/-- Single safe `DbM` finish without an `onFinish` hook. -/
def finishM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (id lease now_ms : Int64) (v : Verdict) : TxnME Db E Bool :=
  q.finishWithM ref cfg (fun _ _ => pure ()) id lease now_ms v

/-- Safe batch finish with per-job abort isolation and atomic `onFinish` hook. -/
def finishAllWithM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit) (now_ms : Int64) :
    List Outcome → TxnME Db E (List Bool)
  | [] => pure []
  | o :: os => do
    let counted ← q.finishWithM ref cfg onFinish o.id o.lease now_ms o.verdict
    return counted :: (← finishAllWithM ref cfg onFinish now_ms os)

/-- Safe batch finish with per-job abort isolation. -/
def finishAllM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (now_ms : Int64) : List Outcome → TxnME Db E (List Bool) :=
  q.finishAllWithM ref cfg (fun _ _ => pure ()) now_ms

/-- Prune all terminal jobs (`.done`, `.failed`, `.cancelled`, including dead-lettered poison-pill
rows) with `due_ms < cutoff_ms`, leaving every `.pending` job untouched. -/
def pruneTerminalBeforeM {Db E : Type} [Tables Db] (_q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cutoff_ms : Int64)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    TxnME Db E Nat :=
  let colDue := JobRow.colDueMs hdueGet hdueSet hdueValid
  let colSt := JobRow.colStatus hstGet hstSet hstValid
  ref.deleteWhereCount ((colSt.ne Status.pending.code).and (colDue.lt cutoff_ms))

/-- Cancel the pending job under `key`, if any. -/
def cancelM {Db E : Type} [Tables Db] (_q : Queue W) (ref : TableRef Db Int64 JobRow) (key : String)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnME Db E Bool := do
  match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
  | r :: _ =>
    if r.status = Status.pending.code then
      ref.replace { r with status := Status.cancelled.code, lease := r.lease + 1 }
    else pure false
  | [] => pure false

/-- Look up the job under `key`, if any. Works in both `QueryME` and `TxnME`. -/
def findM {Db E : Type} [Tables Db] {eff : Effect} (ref : TableRef Db Int64 JobRow) (key : String)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    DbM eff Db E (Option (Job W)) := do
  match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
  | r :: _ => pure (q.decodeJobRow r)
  | [] => pure none

/-- The ONE safe `DbM` worker request handler with an atomic `onFinish` hook (poison-pill
dead-lettering, saturating timestamps, per-job batch isolation, and atomic saga rollback). -/
def handlerWithM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Req → TxnME Db E (Ans W)
  | .due now_ms limit =>
    .due <$> q.listDueM ref now_ms limit hdueGet hdueSet hdueValid hstGet hstSet hstValid
  | .claim id now_ms =>
    .claimed <$> q.claimM ref cfg id now_ms
  | .finish now_ms outcomes =>
    .finished <$> q.finishAllWithM ref cfg onFinish now_ms outcomes

/-- The ONE safe `DbM` worker request handler (poison-pill dead-lettering, saturating timestamps,
and per-job batch isolation). -/
def handlerM {Db E : Type} [Tables Db] (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Req → TxnME Db E (Ans W) :=
  q.handlerWithM ref cfg (fun _ _ => pure ()) hdueGet hdueSet hdueValid hstGet hstSet hstValid

end Queue

/-- Standalone write-command GADT for a `DbM` jobs worker (`Worker.startDbM`). -/
inductive WorkerCmd (W : Type) : Type → Type where
  | req (r : Req) : WorkerCmd W (Ans W)

def Queue.workerCmdHandlerWith {W Db E : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cfg : Config) (onFinish : Job W → Verdict → TxnME Db E Unit)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    CmdHandlerE Db E (WorkerCmd W) where
  run
    | .req r => q.handlerWithM ref cfg onFinish hdueGet hdueSet hdueValid hstGet hstSet hstValid r

def Queue.workerCmdHandler {W Db E : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    CmdHandlerE Db E (WorkerCmd W) :=
  q.workerCmdHandlerWith ref cfg (fun _ _ => pure ()) hdueGet hdueSet hdueValid hstGet hstSet hstValid

end Lanes.Db.Jobs
