/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Conn
public import Lanes.Services.Postgres.MessageSound

/-!
What a connection to PostgreSQL promises, for every configuration and every sequence of events:

- replies answer the requests sent, in the order they were sent, each once (`Conn.run_fifo`);
- a request is sent only when the connection is open, as the request it was submitted as, and
  only one the server reads back (`Conn.step_query`);
- the server answers a request's messages with one `ReadyForQuery`, after the last of them
  (`Conn.messages_ends`), and a `BEGIN` sent with a statement is that statement as it is sent
  alone, after `BEGIN`'s `Parse`, `Bind` and `Execute` (`Conn.messages_beginThen`);
- a statement is bound to a name only when the connection holds its text under that name
  (`Conn.use_prepared`), is parsed under a name only with no request in flight, under the
  digest of its text (`Conn.use_prepare`), and no more than `prepared_max` are held
  (`Conn.run_prepared`); what is held only grows at its end (`Conn.step_grows`), each text under
  its digest (`Conn.run_named`);
- `committed` is answered only to a `COMMIT` the server answered `COMMIT` without an error, from a
  transaction in progress that had not failed, with a `ReadyForQuery` that then says idle
  (`Conn.step_committed`, from `Conn.outcome_committed`);
- after SCRAM, the connection goes on only once the server's signature is the password's, and an
  `AuthenticationOk` before that closes it (`Conn.onMessage_saslFinal`, `Conn.onMessage_sasl_authOk`);
- with a password and `requireScram` (the default), the connection is authenticated only after
  SCRAM and the server's signature: `AuthenticationOk` at once, cleartext and MD5 close it
  (`Conn.onMessage_requireScram`);
- a connection that ends or breaks answers every request in flight `unknown` (`Conn.step_lost`);
  a closed connection does nothing but refuse (`Conn.step_closed`);
- no more requests are in flight than `inflight_max` (`Conn.run_queue`);
- a request in flight keeps at most `rows_max` rows, of at most `replyBytes_max` bytes
  (`Conn.run_kept`).
-/

@[expose] public section

namespace Lanes.Postgres.Conn

variable (cfg : Config)

/-- The numbers of the requests whose bytes are sent. -/
def queries (actions : List Action) : List Nat :=
  actions.filterMap fun | .query id _ => some id | _ => none

/-- The numbers of the requests answered, refusals aside: a refused request is never sent. -/
def answers (actions : List Action) : List Nat :=
  actions.filterMap fun
    | .reply _ (.refused _) => none
    | .reply id _ => some id
    | _ => none

def ids (c : Conn) : List Nat := c.queue.map (·.id)

/-- One step answers requests from the front of those in flight, and adds those it sends at the
back. -/
def Fifo (c : Conn) (r : Conn × List Action) : Prop :=
  ids c ++ queries r.2 = answers r.2 ++ ids r.1

@[simp] theorem queries_nil : queries [] = [] := rfl
@[simp] theorem answers_nil : answers [] = [] := rfl

@[simp] theorem queries_append (a b : List Action) : queries (a ++ b) = queries a ++ queries b := by
  simp [queries]

@[simp] theorem answers_append (a b : List Action) : answers (a ++ b) = answers a ++ answers b := by
  simp [answers]

@[simp] theorem queries_send (b : ByteArray) : queries [.send b] = [] := rfl
@[simp] theorem answers_send (b : ByteArray) : answers [.send b] = [] := rfl
@[simp] theorem queries_close (w : Closing) : queries [.close w] = [] := rfl
@[simp] theorem answers_close (w : Closing) : answers [.close w] = [] := rfl
@[simp] theorem queries_opened : queries [.opened] = [] := rfl
@[simp] theorem answers_opened : answers [.opened] = [] := rfl
@[simp] theorem queries_reply (id : Nat) (r : Reply) : queries [.reply id r] = [] := rfl

theorem queries_unknown (q : List Pending) :
    queries (q.map fun p => Action.reply p.id .unknown) = [] := by
  induction q with
  | nil => rfl
  | cons p q ih => simp [queries]

theorem answers_unknown (q : List Pending) :
    answers (q.map fun p => Action.reply p.id .unknown) = q.map (·.id) := by
  induction q with
  | nil => rfl
  | cons p q ih => simpa [answers] using ih

theorem answers_reply {id : Nat} {r : Reply} (h : ∀ why, r ≠ .refused why) :
    answers [.reply id r] = [id] := by
  cases r <;> simp_all [answers]

theorem queries_cons_reply (id : Nat) (r : Reply) (l : List Action) :
    queries (.reply id r :: l) = queries l := rfl

theorem answers_cons_reply {id : Nat} {r : Reply} (h : ∀ why, r ≠ .refused why) (l : List Action) :
    answers (.reply id r :: l) = id :: answers l := by
  cases r <;> simp_all [answers]

theorem outcome_ne_refused (p : Pending) (before after : TxStatus) (why : Refusal) :
    outcome cfg p before after ≠ .refused why := by
  unfold outcome
  cases p.error with
  | some _ => simp
  | none =>
    cases p.kind <;> simp only [] <;> (repeat' split) <;> simp

theorem fail_fifo (c : Conn) (why : Closing) : Fifo c (fail c why) := by
  simp [Fifo, fail, ids, queries_unknown, answers_unknown]

theorem same_fifo (c c' : Conn) (h : ids c' = ids c) (actions : List Action)
    (hq : queries actions = []) (ha : answers actions = []) : Fifo c (c', actions) := by
  simp [Fifo, h, hq, ha]

theorem onReply_fifo (c : Conn) (p : Pending) (rest : List Pending) (hq : c.queue = p :: rest)
    (m : Backend) : Fifo c (onReply cfg c p rest m) := by
  cases m <;> simp only [onReply] <;> (repeat' split) <;>
    first
    | exact fail_fifo c _
    | exact same_fifo c _ (by simp [ids, hq]) [] rfl rfl
    | (simp [Fifo, ids, hq, answers_reply (outcome_ne_refused cfg _ _ _)]; done)
    | (simp [Fifo, ids, hq, queries_unknown, answers_unknown, queries_cons_reply,
        answers_cons_reply (r := .stale _) (by simp)]; done)

theorem onMessage_fifo (c : Conn) (m : Backend) : Fifo c (onMessage cfg c m) := by
  unfold onMessage
  split
  case h_7 =>
    split
    · rename_i p rest hq
      exact onReply_fifo cfg c p rest hq m
    · cases m <;> (try simp only []) <;> first | exact fail_fifo c _ | exact same_fifo c _ rfl _ rfl rfl
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;> cases m <;>
      (try simp only []) <;> (repeat' split) <;>
      first | exact fail_fifo c _ | exact same_fifo c _ rfl _ rfl rfl

theorem drainAcc_eq (fuel : Nat) (c : Conn) (acc : List (List Action)) :
    drainAcc cfg fuel c acc =
      let (c', actions) := drainAcc cfg fuel c []
      (c', acc.reverse.flatten ++ actions) := by
  induction fuel generalizing c acc with
  | zero => simp [drainAcc]
  | succ fuel ih =>
    unfold drainAcc
    split
    · simp
    · split
      · simp
      · simp [List.reverse_cons, List.flatten_append]
      · split
        · simp [List.reverse_cons, List.flatten_append]
        · rename_i next _ _ m _
          dsimp only
          split
          · rw [ih]
          · rw [ih, ih (acc := [(onMessage cfg { c with pos := next } m).2])]
            simp [List.reverse_cons, List.flatten_append, List.append_assoc]

theorem drain_zero (c : Conn) : drain cfg 0 c = (c, []) := rfl

theorem drain_succ (fuel : Nat) (c : Conn) :
    drain cfg (fuel + 1) c =
      if c.phase = .closed then (c, [])
      else match Frame.read cfg.message_max c.buffer c.pos with
        | .more => (c, [])
        | .refuse => fail c .protocol
        | .done tag body next =>
          match Backend.decode tag body with
          | none => fail c .protocol
          | some m =>
            let (c', first) := onMessage cfg { c with pos := next } m
            let (c'', rest) := drain cfg fuel c'
            (c'', first ++ rest) := by
  simp only [drain]
  rw [drainAcc]
  by_cases hc : c.phase = .closed
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    cases hread : Frame.read cfg.message_max c.buffer c.pos with
    | more => simp
    | refuse => simp
    | done tag body next =>
      cases hdec : Backend.decode tag body with
      | none => simp [hdec]
      | some m =>
        simp only [hdec]
        split
        · rename_i he
          have hnil : (onMessage cfg { c with pos := next } m).2 = [] :=
            List.isEmpty_iff.mp he
          simp [hnil]
        · rw [drainAcc_eq]
          simp

theorem receive_fields (bytes : ByteArray) (c : Conn) :
    (receive bytes c).phase = c.phase ∧ (receive bytes c).status = c.status
      ∧ (receive bytes c).queue = c.queue ∧ (receive bytes c).endPoint = c.endPoint
      ∧ (receive bytes c).prepared = c.prepared := by
  unfold receive
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem receive_size_sub_pos (bytes : ByteArray) (c : Conn) :
    (receive bytes c).buffer.size - (receive bytes c).pos = (c.buffer.size - c.pos) + bytes.size := by
  unfold receive
  split
  · simp; omega
  · split
    · simp [ByteArray.size_append, ByteArray.size_extract]
    · simp [ByteArray.size_append]; omega

theorem drain_fifo (fuel : Nat) (c : Conn) : Fifo c (drain cfg fuel c) := by
  induction fuel generalizing c with
  | zero => exact same_fifo c c rfl [] rfl rfl
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact same_fifo c c rfl [] rfl rfl
    · split
      · exact same_fifo c c rfl [] rfl rfl
      · exact fail_fifo c _
      · split
        · exact fail_fifo c _
        · rename_i next _ _ m _
          have h1 := onMessage_fifo cfg { c with pos := next } m
          have h2 := ih (onMessage cfg { c with pos := next } m).1
          simp only [Fifo, ids] at h1 h2 ⊢
          simp only [queries_append, answers_append, ← List.append_assoc]
          rw [h1, List.append_assoc, h2, List.append_assoc]

theorem submit_fifo (id : Nat) (r : Request) (c : Conn) : Fifo c (submit cfg id r c) := by
  simp only [submit]
  repeat' split
  all_goals first
    | exact same_fifo c c rfl _ rfl rfl
    | simp [Fifo, ids, queries, answers]

theorem byteArray_getElem?_zero {bytes : ByteArray} :
    bytes[0]? = bytes.data.toList[0]? := by
  have hlen : bytes.data.toList.length = bytes.size := Array.length_toList
  by_cases h : 0 < bytes.size
  · have hl : 0 < bytes.data.toList.length := by omega
    rw [getElem?_pos bytes 0 h, List.getElem?_eq_getElem hl]
    rfl
  · have hl : bytes.data.toList.length ≤ 0 := by omega
    rw [getElem?_neg bytes 0 h, List.getElem?_eq_none hl]

theorem byteArray_eq_singleton {bytes : ByteArray} {b : UInt8}
    (hs : bytes.size = 1) (hb : bytes[0]? = some b) : bytes.data.toList = [b] := by
  have hl : bytes.data.toList.length = 1 := by simpa [Array.length_toList] using hs
  rw [byteArray_getElem?_zero] at hb
  cases h : bytes.data.toList with
  | nil => simp [h] at hl
  | cons x rest =>
    cases rest with
    | nil =>
      simp [h] at hb
      simp [hb]
    | cons _ _ => simp [h] at hl

/-- Before TLS, bytes leave the connection as it is, close it, or start the handshake. -/
theorem beforeTls_cases (c : Conn) (bytes : ByteArray) :
    beforeTls c bytes = (c, []) ∨ (∃ why, beforeTls c bytes = fail c why)
      ∨ beforeTls c bytes = ({ c with phase := .handshake }, [.startTls]) := by
  unfold beforeTls
  repeat' split
  all_goals first | exact .inl rfl | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr rfl)

/-- The end of the handshake closes the connection, or sends the start-up. -/
theorem secure_cases (c : Conn) (endPoint : Option ByteArray) (selected : ByteArray) :
    (∃ why, secure cfg c endPoint selected = fail c why)
      ∨ (c.phase = .handshake ∧ alpnOk cfg selected = true
        ∧ secure cfg c endPoint selected
          = ({ c with phase := .startup, endPoint }, [.send (startup cfg).encode])) := by
  unfold secure
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · exact .inl ⟨_, rfl⟩
    · rename_i h1 h2
      exact .inr ⟨Classical.not_not.mp h1, by simpa using h2, rfl⟩

theorem mem_beforeTls {c : Conn} {bytes : ByteArray} {a : Action} (h : a ∈ (beforeTls c bytes).2) :
    (∃ why, a ∈ (fail c why).2) ∨ a = .startTls := by
  rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] at h
  · simp at h
  · exact .inl ⟨w, h⟩
  · exact .inr (by simpa using h)

theorem mem_secure {c : Conn} {endPoint : Option ByteArray} {selected : ByteArray} {a : Action}
    (h : a ∈ (secure cfg c endPoint selected).2) :
    (∃ why, a ∈ (fail c why).2) ∨ a = .send (startup cfg).encode := by
  rcases secure_cases cfg c endPoint selected with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h
  · exact .inl ⟨w, h⟩
  · exact .inr (by simpa using h)

theorem step_fifo (c : Conn) (e : Event) : Fifo c (step cfg c e) := by
  cases e with
  | submit id r => exact submit_fifo cfg id r c
  | received bytes =>
    simp only [step]
    split
    · exact same_fifo c c rfl _ rfl rfl
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e]
        · exact same_fifo c c rfl _ rfl rfl
        · exact fail_fifo c _
        · exact same_fifo c _ rfl _ rfl rfl
      · split
        · exact fail_fifo c _
        · have hf := drain_fifo cfg ((receive bytes c).buffer.size - (receive bytes c).pos + 1) (receive bytes c)
          simpa [Fifo, ids, (receive_fields bytes c).2.2.1] using hf
  | secured p a =>
    simp only [step]
    split
    · exact same_fifo c c rfl _ rfl rfl
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e]
      · exact fail_fifo c _
      · exact same_fifo c _ rfl _ rfl rfl
  | stop =>
    simp only [step]
    split
    · exact same_fifo c c rfl _ rfl rfl
    · split
      · exact fail_fifo c _
      · have := fail_fifo c .stopped
        simp only [Fifo] at this ⊢
        simpa [queries, answers] using this
  | _ =>
    simp only [step]
    split
    · exact same_fifo c c rfl _ rfl rfl
    · exact fail_fifo c _

/-- Replies answer the requests sent, in the order they were sent: what was in flight and what
a run sends are what it answers and what is left in flight, in that order. -/
theorem run_fifo (c : Conn) (events : List Event) :
    ids c ++ queries (run cfg c events).2 = answers (run cfg c events).2 ++ ids (run cfg c events).1 := by
  induction events generalizing c with
  | nil => simp [run]
  | cons e rest ih =>
    have h1 := step_fifo cfg c e
    have h2 := ih (step cfg c e).1
    simp only [Fifo] at h1
    simp only [run, queries_append, answers_append, ← List.append_assoc]
    rw [h1, List.append_assoc, h2, List.append_assoc]

/-! ## Only a `COMMIT` that committed is reported committed -/

/-- `committed` is the outcome only of a `COMMIT` the server answered `COMMIT` without an error,
from a transaction in progress that had not failed, and that left it idle. -/
theorem outcome_committed {p : Pending} {before after : TxStatus}
    (h : outcome cfg p before after = .committed) :
    p.kind = .commit ∧ p.error = none ∧ p.tag = some "COMMIT" ∧ before = .inTx ∧ after = .idle := by
  unfold outcome at h
  split at h
  · cases h
  · rename_i herr
    cases hk : p.kind with
    | commit =>
      simp only [hk] at h
      split at h
      · rename_i hc
        exact ⟨rfl, herr, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      · cases h
    | rollback => simp [hk] at h
    | batch | begin | statement =>
      simp only [hk] at h
      split at h <;> cases h
    | batchCommit =>
      simp only [hk] at h
      split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h <;> cases h
        · cases h

/-- `batchCommitted rs` is the outcome only of a `batchCommit` the server answered with a final
`COMMIT` without an error, from `.idle` (if it began the transaction) or `.inTx` (if already in a
transaction), leaving the connection `.idle`, with `rs` the preceding statements' results. -/
theorem outcome_batchCommitted {p : Pending} {before after : TxStatus} {rs : List Rows}
    (h : outcome cfg p before after = .batchCommitted rs) :
    p.kind = .batchCommit ∧ p.error = none ∧ !p.suspended ∧ after = .idle ∧
      (p.began = true ∧ before = .idle ∨ p.began = false ∧ before = .inTx) ∧
      ∃ c rest, p.completed = c :: rest ∧ c.tag = "COMMIT" ∧ rs = rest.reverse := by
  unfold outcome at h
  split at h
  · cases h
  · rename_i herr
    cases hk : p.kind with
    | batchCommit =>
      simp only [hk] at h
      split at h
      · cases h
      · rename_i hok
        have hns : !p.suspended := by
          cases hs : p.suspended
          · rfl
          · simp [hs] at hok
        cases hc : p.completed with
        | nil => simp [hc] at h
        | cons c rest =>
          simp only [hc] at h
          split at h
          · rename_i hcond
            cases h
            exact ⟨rfl, herr, hns, hcond.2.2, hcond.2.1, c, rest, rfl, hcond.1, rfl⟩
          · split at h <;> cases h
    | commit =>
      simp only [hk] at h
      split at h <;> cases h
    | rollback => simp [hk] at h
    | batch | begin | statement =>
      simp only [hk] at h
      split at h <;> cases h

/-- A `batchCommit` whose trailing `COMMIT` succeeded cleanly on the wire (`c.tag = "COMMIT"`,
`after = .idle`, no error) is never misclassified as `.rolledBack`, even if `before` did not match
`p.began` (in which case it returns `.unknown`). -/
theorem outcome_batchCommit_ne_rolledBack_of_commit {p : Pending} {before after : TxStatus}
    {c : Rows} {rest : List Rows}
    (hk : p.kind = .batchCommit) (herr : p.error = none)
    (hcomp : p.completed = c :: rest) (htag : c.tag = "COMMIT") (hafter : after = .idle) :
    outcome cfg p before after ≠ .rolledBack := by
  unfold outcome
  simp only [herr, hk, hcomp]
  split
  · simp
  · split
    · simp
    · rename_i hnot
      have hcond : c.tag = "COMMIT" ∧ after = .idle := ⟨htag, hafter⟩
      simp [hcond]

/-- Submitting `Request.batch .commit` when the connection is not inside a transaction is refused
locally with `.refused .invalid` before any bytes are written to PostgreSQL. -/
theorem submit_batchCommit_idle_refused (id : Nat) (stmts : List Statement) {c : Conn}
    (hready : c.phase = .ready) (hroom : c.queue.length < cfg.inflight_max)
    (hstatus : c.status ≠ .inTx) :
    submit cfg id (.batch .commit stmts) c = (c, [.reply id (.refused .invalid)]) := by
  have hcompat : txCompatible c (.batch .commit stmts) = false := by
    simp [txCompatible, hstatus]
  simp [submit, hready, Nat.not_le.mpr hroom, hcompat]

/-- Submitting any committing `Request.batch` (`.commit` or `.beginCommit`) while earlier requests
are still in flight (`c.queue ≠ []`) is refused locally with `.refused .invalid` before any bytes
are written to PostgreSQL. -/
theorem submit_batchCommit_nonempty_refused (id : Nat) {tx : BatchTx} (htx : tx.commits = true)
    (stmts : List Statement) {c : Conn}
    (hready : c.phase = .ready) (hroom : c.queue.length < cfg.inflight_max)
    (hne : c.queue ≠ []) :
    submit cfg id (.batch tx stmts) c = (c, [.reply id (.refused .invalid)]) := by
  have hcompat : txCompatible c (.batch tx stmts) = false := by
    cases tx with
    | commit => simp [txCompatible, hne]
    | beginCommit _ => simp [txCompatible, hne]
    | continueTx | begin _ => simp [BatchTx.commits] at htx
  simp [submit, hready, Nat.not_le.mpr hroom, hcompat]

theorem not_mem_fail_committed {c : Conn} {why : Closing} {id : Nat} :
    .reply id .committed ∉ (fail c why).2 := by
  simp [fail]

/-- The conditions under which a message makes the connection answer `committed`: it is a
`ReadyForQuery` that says idle, the connection is open and the state the last one reported is a
transaction in progress, and the request at the front of those in flight is a `COMMIT` the
server answered `COMMIT` without an error. -/
private def Commits (c : Conn) (m : Backend) (id : Nat) : Prop :=
  c.phase = .ready ∧ m = .readyForQuery .idle ∧ c.status = .inTx ∧
    ∃ p rest, c.queue = p :: rest ∧ p.id = id ∧ p.kind = .commit ∧ p.tag = some "COMMIT"
      ∧ p.error = none

theorem onReply_committed {c : Conn} {p : Pending} {rest : List Pending} {m : Backend} {id : Nat}
    (h : .reply id .committed ∈ (onReply cfg c p rest m).2) :
    m = .readyForQuery .idle ∧ c.status = .inTx ∧ p.id = id ∧ p.kind = .commit
      ∧ p.tag = some "COMMIT" ∧ p.error = none := by
  cases m <;> (try simp only [onReply] at h) <;> (repeat' split at h) <;>
    first
    | exact absurd h not_mem_fail_committed
    | simp at h
    | skip
  all_goals
    obtain ⟨hid, hout⟩ := h
    obtain ⟨hk, herr, htag, hbefore, hafter⟩ := outcome_committed cfg hout.symm
    exact ⟨by rw [hafter], hbefore, hid.symm, hk, htag, herr⟩

private theorem onMessage_committed {c : Conn} {m : Backend} {id : Nat}
    (h : .reply id .committed ∈ (onMessage cfg c m).2) : Commits c m id := by
  unfold onMessage at h
  split at h
  case h_7 hphase =>
    split at h
    · rename_i p rest hq
      obtain ⟨hm, hs, hid, hk, htag, herr⟩ := onReply_committed cfg h
      exact ⟨hphase, hm, hs, p, rest, hq, hid, hk, htag, herr⟩
    · cases m <;> simp only at h <;> first | exact absurd h not_mem_fail_committed | simp at h
  all_goals
    (try unfold onAuth at h) <;> (try unfold onSasl at h) <;> (try unfold onSaslFinal at h) <;>
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;>
      first | exact absurd h not_mem_fail_committed | simp at h

/-- `c'` is what the connection becomes from `c` by receiving bytes and reading messages. -/
inductive Reads : Conn → Conn → Prop where
  | refl (c : Conn) : Reads c c
  | receive {c c' : Conn} (bytes : ByteArray) : Reads c c' → Reads c (receive bytes c')
  | message {c c' : Conn} (next : Nat) (m : Backend) :
      Reads c c' → Reads c (onMessage cfg { c' with pos := next } m).1

theorem Reads.trans {a b d : Conn} (h : Reads cfg a b) (h' : Reads cfg b d) : Reads cfg a d := by
  induction h' with
  | refl => exact h
  | receive bytes _ ih => exact .receive bytes ih
  | message next m _ ih => exact .message next m ih

/-- Some message read, from a connection reached by reading, made it answer `committed`. -/
@[no_expose] def Answered (c : Conn) (id : Nat) : Prop :=
  ∃ c' next m, Reads cfg c c' ∧ Commits { c' with pos := next } m id

theorem drain_committed (fuel : Nat) (c : Conn) {id : Nat}
    (h : .reply id .committed ∈ (drain cfg fuel c).2) : Answered cfg c id := by
  induction fuel generalizing c with
  | zero => simp [drain_zero] at h
  | succ fuel ih =>
    rw [drain_succ] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · exact absurd h not_mem_fail_committed
      · split at h
        · exact absurd h not_mem_fail_committed
        · rename_i next _ _ m _
          simp only [List.mem_append] at h
          rcases h with h | h
          · exact ⟨c, next, m, .refl c, onMessage_committed cfg h⟩
          · obtain ⟨c', next', m', hr, hc⟩ := ih _ h
            exact ⟨c', next', m', Reads.trans cfg (.message next m (.refl c)) hr, hc⟩

/-- A step answers `committed` only through a message it read that makes it so (`Commits`):
a `ReadyForQuery` saying idle, read while the state the server last reported was a transaction
in progress and the request at the front was a `COMMIT` the server answered `COMMIT` without an
error. -/
theorem step_committed (c : Conn) (e : Event) {id : Nat}
    (h : .reply id .committed ∈ (step cfg c e).2) : Answered cfg c id := by
  cases e with
  | submit i r =>
    simp only [step, submit] at h
    repeat' split at h
    all_goals simp at h
  | received bytes =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h
      · rcases mem_beforeTls h with ⟨_, h⟩ | h
        · exact absurd h not_mem_fail_committed
        · cases h
      · split at h
        · exact absurd h not_mem_fail_committed
        · obtain ⟨c', next, m, hr, hc⟩ := drain_committed cfg _ _ h
          exact ⟨c', next, m, Reads.trans cfg (.receive bytes (.refl c)) hr, hc⟩
  | secured p a =>
    simp only [step] at h
    split at h
    · simp at h
    · rcases mem_secure cfg h with ⟨_, h⟩ | h
      · exact absurd h not_mem_fail_committed
      · cases h
  | stop =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h
      · exact absurd h not_mem_fail_committed
      · simp only [List.mem_cons, reduceCtorEq, false_or] at h
        exact absurd h not_mem_fail_committed
  | _ =>
    simp only [step] at h
    split at h
    · simp at h
    · exact absurd h not_mem_fail_committed

/-! ## What is sent -/

theorem not_mem_fail_query {c : Conn} {why : Closing} {id : Nat} {b : ByteArray} :
    .query id b ∉ (fail c why).2 := by
  simp [fail]

theorem onMessage_query {c : Conn} {m : Backend} {id : Nat} {b : ByteArray} :
    .query id b ∉ (onMessage cfg c m).2 := by
  intro h
  unfold onMessage at h
  split at h
  case h_7 =>
    split at h
    · unfold onReply at h
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;>
        first | exact not_mem_fail_query h | simp at h
    · cases m <;> (try simp only at h) <;> first | exact not_mem_fail_query h | simp at h
  all_goals
    (try unfold onAuth at h) <;> (try unfold onSasl at h) <;> (try unfold onSaslFinal at h) <;>
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;>
      first | exact not_mem_fail_query h | simp at h

theorem drain_query (fuel : Nat) (c : Conn) {id : Nat} {b : ByteArray} :
    .query id b ∉ (drain cfg fuel c).2 := by
  induction fuel generalizing c with
  | zero => simp [drain_zero]
  | succ fuel ih =>
    rw [drain_succ]
    split
    · simp
    · split
      · simp
      · exact not_mem_fail_query
      · split
        · exact not_mem_fail_query
        · simp only [List.mem_append, not_or]
          exact ⟨onMessage_query cfg, ih _⟩

/-- A request's bytes are sent only when it is submitted, to an open connection, as the bytes of
that request with its statement sent as `use` says, and only if each of its messages is within
its bounds and `message_max`. -/
theorem step_query (c : Conn) (e : Event) {id : Nat} {b : ByteArray}
    (h : .query id b ∈ (step cfg c e).2) :
    c.phase = .ready ∧ ∃ r, e = .submit id r ∧ b = Request.encode r (use cfg c r)
      ∧ valid cfg r (use cfg c r) = true := by
  cases e with
  | submit i r =>
    simp only [step, submit] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i hready _ hvalid
          simp only [List.mem_singleton, Action.query.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Classical.not_not.mp hready, r, rfl, rfl, (by simpa using hvalid : _ ∧ _).2⟩
  | received bytes =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h
      · rcases mem_beforeTls h with ⟨_, h⟩ | h
        · exact absurd h not_mem_fail_query
        · cases h
      · split at h
        · exact absurd h not_mem_fail_query
        · exact absurd h (drain_query cfg _ _)
  | secured p a =>
    simp only [step] at h
    split at h
    · simp at h
    · rcases mem_secure cfg h with ⟨_, h⟩ | h
      · exact absurd h not_mem_fail_query
      · cases h
  | stop =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h
      · exact absurd h not_mem_fail_query
      · simp only [List.mem_cons, reduceCtorEq, false_or] at h
        exact absurd h not_mem_fail_query
  | _ =>
    simp only [step] at h
    split at h
    · simp at h
    · exact absurd h not_mem_fail_query

/-- Every message of a request sent is read by the server as that message. -/
theorem valid_decode {r : Request} {u : Use} (h : valid cfg r u = true) :
    ∀ m ∈ Request.messages r u, Frontend.decode m.expect m.encode = some m := by
  intro m hm
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 m hm
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Frontend.size_encodeBody] at this
  exact Frontend.decode_encode m this.1.1 this.2

/-- The bytes sent for a request are its messages' bytes, one after another. -/
theorem encode_wire (r : Request) (u : Use) :
    (Request.encode r u).data.toList = (Request.messages r u).flatMap Frontend.wire := by
  have h : ∀ (ms : List Frontend) (out : ByteArray),
      (ms.foldl Frontend.pushWire out).data.toList = out.data.toList ++ ms.flatMap Frontend.wire := by
    intro ms
    induction ms with
    | nil => intro out; simp
    | cons m rest ih => intro out; simp [ih, Frontend.toList_pushWire, List.append_assoc]
  simpa [Request.encode] using h (Request.messages r u) .empty

theorem statement_ends (s : Statement) (u : Use) :
    ∀ m ∈ Statement.messages s u, Frontend.ends m = false := by
  intro m hm
  simp only [Statement.messages, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (hm | hm) | h | h | h
  · split at hm
    · simp only [List.mem_singleton] at hm
      subst hm
      rfl
    · simp at hm
  · split at hm
    · simp only [List.mem_singleton] at hm
      subst hm
      rfl
    · simp at hm
  all_goals subst h; rfl

theorem messagesBatch_ends (tx : BatchTx) (stmts : List Statement)
    (names : List (Option String)) (prep : Option (Nat × String) := none) :
    ∃ batch last, Request.messagesBatch tx stmts names prep = batch ++ [last] ∧ Frontend.ends last = true
      ∧ ∀ m ∈ batch, Frontend.ends m = false := by
  refine ⟨(match tx.isolation? with | some i => beginMessages i | none => [])
      ++ (stmts.zipIdx).flatMap (fun (s, i) => Statement.messages s (batchStmtUse names prep i))
      ++ (if tx.commits then commitMessages else []),
      .sync, rfl, rfl, ?_⟩
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · rcases List.mem_append.mp h with h | h
    · cases h_iso : tx.isolation? with
      | none => simp [h_iso] at h
      | some i =>
        simp only [h_iso, beginMessages, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> subst h <;> rfl
    · rw [List.mem_flatMap] at h
      obtain ⟨⟨s, i⟩, _, hmem⟩ := h
      exact statement_ends s (batchStmtUse names prep i) m hmem
  · cases h_com : tx.commits with
    | false => simp [h_com] at h
    | true =>
      simp only [h_com, ↓reduceIte, commitMessages, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> subst h <;> rfl

/-- The last of a request's messages is the only one the server answers with `ReadyForQuery`,
so it answers the request once, and skips to that message after an error in a batch. -/
theorem messages_ends (r : Request) (u : Use) :
    ∃ batch last, Request.messages r u = batch ++ [last] ∧ Frontend.ends last = true
      ∧ ∀ m ∈ batch, Frontend.ends m = false := by
  cases r with
  | begin isolation => exact ⟨[], _, rfl, rfl, by simp⟩
  | commit => exact ⟨[], _, rfl, rfl, by simp⟩
  | rollback => exact ⟨[], _, rfl, rfl, by simp⟩
  | statement s => exact ⟨Statement.messages s u, .sync, rfl, rfl, statement_ends s u⟩
  | beginThen isolation first =>
    refine ⟨beginMessages isolation ++ Statement.messages first u, .sync, rfl, rfl, ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · simp only [beginMessages, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> subst h <;> rfl
    · exact statement_ends first u m h
  | batch tx stmts =>
    cases u with
    | batch names prep => exact messagesBatch_ends tx stmts names prep
    | _ => exact messagesBatch_ends tx stmts (stmts.map fun _ => none) none

/-- A `BEGIN` sent with a statement is `BEGIN`'s `Parse`, `Bind` and `Execute`, then the
statement as it is sent alone, with its one `Sync`. -/
theorem messages_beginThen (isolation : Isolation) (first : Statement) (u : Use) :
    Request.messages (.beginThen isolation first) u =
      [.parse "" (beginSql isolation) [], .bind "" "" [] [] [], .execute "" 0]
        ++ Request.messages (.statement first) u :=
  List.append_assoc _ _ _

/-! ## Prepared statements -/

theorem mem_of_lookup {l : List (String × String)} {k v : String} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      rw [← h, beq_iff_eq.mp heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A statement is bound to a name only when `prepared` holds its text under that name. -/
theorem use_prepared {c : Conn} {r : Request} {name : String} (h : use cfg c r = .prepared name) :
    ∃ s, Request.statement? r = some s ∧ (s.sql, name) ∈ c.prepared := by
  unfold use at h
  split at h
  · cases h
  · split at h
    · rename_i s hs
      split at h
      · cases h
      · split at h
        · rename_i n hn
          split at h
          · cases h
          · exact ⟨s, hs, mem_of_lookup (Use.prepared.inj h ▸ hn)⟩
        · split at h
          · split at h
            · nomatch h
            · split at h
              · split at h <;> nomatch h
              · nomatch h
          · nomatch h
    · cases h

/-- A statement is parsed under a name only with no request in flight, with room for it, under
the digest of its text. -/
theorem use_prepare {c : Conn} {r : Request} {name : String} (h : use cfg c r = .prepare name) :
    c.queue = [] ∧ c.prepared.length < cfg.prepared_max
      ∧ ∃ s, Request.statement? r = some s ∧ name = statementName s.sql := by
  unfold use at h
  split at h
  · cases h
  · split at h
    · rename_i s hs
      split at h
      · cases h
      · split at h
        · split at h <;> nomatch h
        · split at h
          · rename_i hq
            split at h
            · rename_i hroom
              exact ⟨by simpa using hq, hroom, s, hs, (Use.prepare.inj h).symm⟩
            · split at h
              · split at h <;> nomatch h
              · nomatch h
          · nomatch h
    · cases h

/-- A statement evicts the least-recently-used prepared entry only with no request in flight,
a positive bound, and the evicted name at the head of `prepared`. -/
theorem use_replace {c : Conn} {r : Request} {evict name : String}
    (h : use cfg c r = .replace evict name) :
    c.queue = [] ∧ 0 < cfg.prepared_max ∧ (∃ sql tail, c.prepared = (sql, evict) :: tail)
      ∧ ∃ s, Request.statement? r = some s ∧ name = statementName s.sql := by
  unfold use at h
  split at h
  · cases h
  · split at h
    · rename_i s hs
      split at h
      · cases h
      · split at h
        · split at h <;> nomatch h
        · split at h
          · rename_i hq
            split at h
            · nomatch h
            · split at h
              · rename_i sql old tail hprep
                split at h
                · rename_i hpos
                  injection h with he hn
                  exact ⟨by simpa using hq, hpos, ⟨sql, tail, he ▸ hprep⟩, s, hs, hn.symm⟩
                · nomatch h
              · nomatch h
          · nomatch h
    · cases h

theorem use_batch_prepare {c : Conn} {r : Request} {names : List (Option String)} {idx : Nat}
    {name : String} (h : use cfg c r = .batch names (some (idx, name))) :
    c.queue = [] ∧ c.prepared.length < cfg.prepared_max := by
  unfold use at h
  cases r with
  | batch iso stmts =>
    simp only [Use.batch.injEq] at h
    have hp := h.2
    split at hp
    · rename_i hcond
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcond
      exact hcond
    · cases hp
  | begin _ | commit | rollback => simp [Request.statement?] at h
  | statement _ | beginThen _ _ =>
    simp only [Request.statement?] at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · split at h <;> cases h
            · cases h
        · cases h

private theorem parses_messagesBatch_none (tx : BatchTx) (stmts : List Statement)
    (names : List (Option String)) :
    ∀ p ∈ parses (Request.messagesBatch tx stmts names none), p.1 = "" := by
  intro p hp
  simp only [Request.messagesBatch, parses, List.mem_filterMap] at hp
  obtain ⟨m, hm, hpm⟩ := hp
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hc
    · rcases List.mem_append.mp hm with h1 | h2
      · cases h_iso : tx.isolation? with
        | none => simp [h_iso] at h1
        | some i =>
          simp only [h_iso, beginMessages, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> simp at hpm
          rw [← hpm]
      · rw [List.mem_flatMap] at h2
        obtain ⟨⟨s, i⟩, _, hsm⟩ := h2
        unfold batchStmtUse at hsm
        cases hn : names[i]? with
        | none =>
          simp [hn, Statement.messages, Use.evict?, Use.parses, Use.name] at hsm
          rcases hsm with rfl | rfl | rfl | rfl <;> simp at hpm
          rw [← hpm]
        | some opt =>
          cases opt with
          | none =>
            simp [hn, Statement.messages, Use.evict?, Use.parses, Use.name] at hsm
            rcases hsm with rfl | rfl | rfl | rfl <;> simp at hpm
            rw [← hpm]
          | some n =>
            simp [hn, Statement.messages, Use.evict?, Use.parses, Use.name] at hsm
            rcases hsm with rfl | rfl | rfl <;> simp at hpm
    · cases h_com : tx.commits with
      | false => simp [h_com] at hc
      | true =>
        simp only [h_com, ↓reduceIte, commitMessages, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp at hpm
        rw [← hpm]
  · simp at hm; subst hm; simp at hpm

private theorem findIdx?_none_of_all_empty {l : List (String × String)} (h : ∀ p ∈ l, p.1 = "") :
    l.findIdx? (·.1 != "") = none := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.1 = "" := h a List.mem_cons_self
    simp [List.findIdx?_cons, ha, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem preparing_use {r : Request} {u : Use} (h : (Request.preparing r u).isSome = true) :
    (∃ name, u = .prepare name) ∨ (∃ evict name, u = .replace evict name)
      ∨ ∃ names idx name, u = .batch names (some (idx, name)) := by
  cases u with
  | prepare name => exact .inl ⟨name, rfl⟩
  | replace evict name => exact .inr (.inl ⟨evict, name, rfl⟩)
  | once =>
    cases r with
    | batch tx stmts =>
      simp only [Request.preparing, Request.messages] at h
      rw [findIdx?_none_of_all_empty (parses_messagesBatch_none tx stmts _)] at h
      simp at h
    | begin _ | commit | rollback | statement _ | beginThen _ _ =>
      simp [Request.preparing, Request.messages, Statement.messages, beginMessages, parses,
        Use.evict?, Use.parses, Use.name, List.findIdx?_cons] at h
  | prepared name =>
    cases r with
    | batch tx stmts =>
      simp only [Request.preparing, Request.messages] at h
      rw [findIdx?_none_of_all_empty (parses_messagesBatch_none tx stmts _)] at h
      simp at h
    | begin _ | commit | rollback | statement _ | beginThen _ _ =>
      simp [Request.preparing, Request.messages, Statement.messages, beginMessages, parses,
        Use.evict?, Use.parses, Use.name, List.findIdx?_cons] at h
  | batch names prep =>
    cases prep with
    | some p => exact .inr (.inr ⟨names, p.1, p.2, rfl⟩)
    | none =>
      cases r <;>
        simp [Request.preparing, Request.messages, Statement.messages, beginMessages, parses,
          Use.evict?, Use.parses, Use.name, List.findIdx?_cons] at h

theorem closing_replace {r : Request} {u : Use} {name : String}
    (h : Request.closing r u = some name) :
    ∃ newName, u = .replace name newName := by
  cases u with
  | replace evict newName =>
    cases r <;> simp [Request.closing, Request.statement?, Use.evict?] at h
    all_goals exact ⟨newName, by rw [h]⟩
  | once | prepare _ | prepared _ | batch _ _ =>
    cases r <;> simp [Request.closing, Request.statement?, Use.evict?] at h

/-- The statements held and those being parsed without a pending eviction are within `prepared_max`;
any in-flight eviction is at the head of the queue and names the head of `prepared`. -/
def Room (c : Conn) : Prop :=
  c.prepared.length + c.queue.countP (fun p => p.preparing.isSome && p.closing.isNone) ≤ cfg.prepared_max
    ∧ (∀ p ∈ c.queue, ∀ name, p.closing = some name → ∃ sql tail, c.prepared = (sql, name) :: tail)
    ∧ ∀ p ∈ c.queue.tail, p.closing = none

theorem fail_room (c : Conn) (why : Closing) (h : Room cfg c) : Room cfg (fail c why).1 := by
  obtain ⟨h1, -, -⟩ := h
  refine ⟨?_, fun _ hp => by simp [fail] at hp, fun _ hp => by simp [fail] at hp⟩
  simp only [fail, List.countP_nil]
  omega

theorem onReply_room (c : Conn) (p : Pending) (rest : List Pending) (hq : c.queue = p :: rest)
    (m : Backend) (h : Room cfg c) : Room cfg (onReply cfg c p rest m).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [hq] at h1 h2 h3
  simp only [List.tail_cons] at h3
  have hnone_rest : ∀ q ∈ rest, ∀ name, q.closing = some name → False := fun q hq' _ hc => by
    rw [h3 q hq'] at hc; cases hc
  have keep (p' : Pending) (hprep : p'.preparing = p.preparing) (hcl : p'.closing = p.closing) :
      Room cfg { c with queue := p' :: rest } := by
    refine ⟨?_, ?_, h3⟩
    · simp only [List.countP_cons, hprep, hcl] at h1 ⊢; exact h1
    · intro q hq' name hcn
      rcases List.mem_cons.mp hq' with rfl | hmem
      · exact h2 p List.mem_cons_self name (hcl ▸ hcn)
      · exact absurd hcn (hnone_rest q hmem name)
  cases m with
  | parseComplete =>
    simp only [onReply]
    cases hp : p.preparing with
    | none => exact ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩
    | some pr =>
      cases pr with
      | mk sql n =>
        cases n with
        | zero =>
          cases hcl : p.closing with
          | some name =>
            simp only [Option.isSome_some, ↓reduceIte]
            exact fail_room cfg c .protocol ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, h3⟩
            · simp only [List.length_append, List.length_singleton, List.countP_cons, hp, hcl,
                Option.isSome_some, Option.isNone_none, Option.isSome_none, Bool.and_self,
                Bool.false_and, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
              omega
            · intro q hq' name hcn
              rcases List.mem_cons.mp hq' with rfl | hmem
              · simp at hcn
              · exact absurd hcn (hnone_rest q hmem name)
        | succ n =>
          refine ⟨?_, ?_, h3⟩
          · simp only [List.countP_cons, hp, Option.isSome_some, Bool.true_and] at h1 ⊢
            exact h1
          · intro q hq' name hcn
            rcases List.mem_cons.mp hq' with rfl | hmem
            · exact h2 p List.mem_cons_self name hcn
            · exact absurd hcn (hnone_rest q hmem name)
  | closeComplete =>
    simp only [onReply]
    cases hcl : p.closing with
    | none => exact ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩
    | some name =>
      obtain ⟨sql, tail, hprep⟩ := h2 p List.mem_cons_self name hcl
      refine ⟨?_, ?_, h3⟩
      · simp only [hprep, beq_self_eq_true, ↓reduceIte, List.length_cons, List.countP_cons,
          hcl, Option.isNone_some, Option.isNone_none, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases p.preparing <;> simp <;> omega
      · intro q hq' nm hcn
        rcases List.mem_cons.mp hq' with rfl | hmem
        · simp at hcn
        · exact absurd hcn (hnone_rest q hmem nm)
  | rowDescription _ => exact keep _ rfl rfl
  | dataRow values =>
    simp only [onReply]
    split
    · exact keep _ rfl rfl
    · split
      · exact keep _ rfl rfl
      · exact fail_room cfg c .protocol ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩
  | commandComplete _ =>
    simp only [onReply]
    cases p.kind with
    | batch | batchCommit =>
      cases p.skipBegin <;> exact keep _ rfl rfl
    | begin | statement | commit | rollback =>
      exact keep _ rfl rfl
  | portalSuspended => exact keep _ rfl rfl
  | errorResponse _ => exact keep _ rfl rfl
  | readyForQuery status =>
    simp only [onReply]
    split
    · simp only [Room, List.countP_nil, List.tail_nil, List.not_mem_nil, false_implies,
        implies_true, and_true]
      omega
    · simp only [Room]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.countP_cons] at h1
        split at h1 <;> omega
      · intro q hq' nm hcn
        exact absurd hcn (hnone_rest q hq' nm)
      · intro q hq'
        exact h3 q (List.mem_of_mem_tail hq')
  | _ =>
    simp only [onReply]
    first
    | exact fail_room cfg c .protocol ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩
    | exact ⟨by rw [hq]; exact h1, by rw [hq]; exact h2, by rw [hq]; exact h3⟩

theorem onMessage_room (c : Conn) (m : Backend) (h : Room cfg c) : Room cfg (onMessage cfg c m).1 := by
  unfold onMessage
  split
  case h_7 =>
    split
    · rename_i p rest hq
      exact onReply_room cfg c p rest hq m h
    · cases m <;> (try simp only) <;> first | exact fail_room cfg c _ h | exact h
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;>
      first | exact fail_room cfg c _ h | exact h

theorem drain_room (fuel : Nat) (c : Conn) (h : Room cfg c) : Room cfg (drain cfg fuel c).1 := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact h
    · split
      · exact h
      · exact fail_room cfg c _ h
      · split
        · exact fail_room cfg c _ h
        · exact ih _ (onMessage_room cfg _ _ h)

theorem touchPrepared_length (sql : String) (l : List (String × String)) :
    (touchPrepared sql l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [touchPrepared]
    split
    · simp
    · simp [ih]

theorem touchPrepared_mem (sql : String) (l : List (String × String)) {p : String × String}
    (hp : p ∈ touchPrepared sql l) : p ∈ l := by
  induction l with
  | nil => simp [touchPrepared] at hp
  | cons x rest ih =>
    obtain ⟨k, v⟩ := x
    simp only [touchPrepared] at hp
    split at hp
    · rcases List.mem_append.mp hp with h | h
      · exact List.mem_cons_of_mem _ h
      · simp only [List.mem_singleton] at h; rw [h]; exact List.mem_cons_self
    · rcases List.mem_cons.mp hp with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem touchPrepared_head (sql k0 v0 : String) (tail : List (String × String)) (hne : k0 ≠ sql) :
    touchPrepared sql ((k0, v0) :: tail) = (k0, v0) :: touchPrepared sql tail := by
  simp [touchPrepared, hne]

theorem touchFor_length (r : Request) (u : Use) (l : List (String × String)) :
    (touchFor r u l).length = l.length := by
  unfold touchFor
  split
  · rename_i stmts names _
    generalize stmts.zip names = pairs
    induction pairs generalizing l with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨s, n⟩ := x
      cases n with
      | none => exact ih l
      | some _ => rw [List.foldl_cons, ih, touchPrepared_length]
  · split
    · exact touchPrepared_length _ _
    · rfl
  · rfl

theorem touchFor_mem (r : Request) (u : Use) (l : List (String × String)) {p : String × String}
    (hp : p ∈ touchFor r u l) : p ∈ l := by
  unfold touchFor at hp
  split at hp
  · rename_i stmts names _
    generalize stmts.zip names = pairs at hp
    induction pairs generalizing l with
    | nil => exact hp
    | cons x rest ih =>
      obtain ⟨s, n⟩ := x
      cases n with
      | none => exact ih l hp
      | some _ => exact touchPrepared_mem _ _ (ih _ hp)
  · split at hp
    · exact touchPrepared_mem _ _ hp
    · exact hp
  · exact hp

private theorem touchFold_head (k0 v0 : String) (pairs : List (Statement × Option String))
    (tail : List (String × String))
    (hskip : ∀ s n, (s, some n) ∈ pairs → k0 ≠ s.sql) :
    ∃ tail', pairs.foldl (fun p (s, n) =>
      match n with | some _ => touchPrepared s.sql p | none => p) ((k0, v0) :: tail) = (k0, v0) :: tail' := by
  induction pairs generalizing tail with
  | nil => exact ⟨tail, rfl⟩
  | cons x rest ih =>
    obtain ⟨s, n⟩ := x
    cases n with
    | none =>
      exact ih tail fun s' n' hm => hskip s' n' (List.mem_cons_of_mem _ hm)
    | some name =>
      simp only [List.foldl_cons]
      rw [touchPrepared_head s.sql k0 v0 tail (hskip s name List.mem_cons_self)]
      exact ih (touchPrepared s.sql tail) fun s' n' hm => hskip s' n' (List.mem_cons_of_mem _ hm)

theorem touchFor_use_head (c : Conn) (r : Request) {sql0 name : String} {tail : List (String × String)}
    (hprep : c.prepared = (sql0, name) :: tail)
    (hclosing : c.queue.any (fun q => q.closing == some name) = true) :
    ∃ tail', touchFor r (use cfg c r) c.prepared = (sql0, name) :: tail' := by
  cases r with
  | batch iso stmts =>
    simp only [use, touchFor, hprep]
    apply touchFold_head
    intro s n hmem hEq
    have hf : (fun st : Statement =>
        if !st.prepare then none
        else match ((sql0, name) :: tail).lookup st.sql with
          | some nm => if c.queue.any (fun q => q.closing == some nm) then none else some nm
          | none => none) s = some n := by
      have : ∀ (l : List Statement) (f : Statement → Option String),
          (s, some n) ∈ l.zip (l.map f) → f s = some n := by
        intro l f
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
          rintro (h | h)
          · injection h with h1 h2
            rw [h1]; exact h2.symm
          · exact ih h
      exact this stmts _ hmem
    simp only [← hEq, List.lookup_cons, beq_self_eq_true, ↓reduceIte, hclosing] at hf
    split at hf <;> cases hf
  | begin _ | commit | rollback =>
    simp [use, touchFor, Request.statement?, hprep]
  | statement s | beginThen _ s =>
    cases hu : use cfg c _ with
    | prepared n =>
      simp only [touchFor, Request.statement?, hprep]
      have hne : sql0 ≠ s.sql := by
        intro hEq
        unfold use at hu
        simp only [Request.statement?, hprep, ← hEq, List.lookup_cons, beq_self_eq_true, ↓reduceIte, hclosing] at hu
        split at hu
        · cases hu
        · cases hu
      exact ⟨touchPrepared s.sql tail, touchPrepared_head s.sql sql0 name tail hne⟩
    | once | prepare _ | replace _ _ | batch _ _ =>
      exact ⟨tail, by simp [touchFor, hprep]⟩

theorem step_room (c : Conn) (e : Event) (h : Room cfg c) : Room cfg (step cfg c e).1 := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · obtain ⟨h1, h2, h3⟩ := h
          let u := use cfg c r
          let began := match r with | .batch tx _ => tx.opens | _ => false
          let p : Pending := { id := i, kind := Request.kind r, preparing := Request.preparing r u,
                               closing := Request.closing r u, named := u.usesNamed,
                               began, skipBegin := began }
          have hp_cl : ∀ name, p.closing = some name →
              c.queue = [] ∧ ∃ sql tail, c.prepared = (sql, name) :: tail := by
            intro name hcl
            obtain ⟨newName, hu⟩ := closing_replace hcl
            obtain ⟨hq, -, hprep, -⟩ := use_replace cfg hu
            exact ⟨hq, hprep⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [touchFor_length]
            simp only [List.countP_append, List.countP_cons, List.countP_nil]
            split
            · rename_i hpc
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hpc
              rcases preparing_use hpc.1 with ⟨name, hu⟩ | ⟨evict, name, hu⟩ | ⟨names, idx, name, hu⟩
              · obtain ⟨hq, hroom, -⟩ := use_prepare cfg hu
                simp [hq]; omega
              · obtain ⟨-, -, -, s, hs, -⟩ := use_replace cfg hu
                have : Request.closing r (use cfg c r) = some evict := by
                  simp [Request.closing, hs, hu, Use.evict?]
                rw [hpc.2] at this; cases this
              · obtain ⟨hq, hroom⟩ := use_batch_prepare cfg hu
                simp [hq]; omega
            · omega
          · intro q hq' name hcn
            rcases List.mem_append.mp hq' with hm | hm
            · obtain ⟨sql0, tail, hprep⟩ := h2 q hm name hcn
              have hany : c.queue.any (fun x => x.closing == some name) = true :=
                List.any_eq_true.mpr ⟨q, hm, by simp [hcn]⟩
              obtain ⟨tail', ht⟩ := touchFor_use_head cfg c r hprep hany
              exact ⟨sql0, tail', ht⟩
            · simp only [List.mem_singleton] at hm
              subst hm
              obtain ⟨newName, hu⟩ := closing_replace hcn
              obtain ⟨-, -, hprep, -⟩ := use_replace cfg hu
              have htf : touchFor r (use cfg c r) c.prepared = c.prepared := by
                cases r <;> simp [touchFor, hu]
              rw [htf]
              exact hprep
          · intro q hq'
            cases hc : c.queue with
            | nil => simp [hc] at hq'
            | cons head tail =>
              simp only [hc, List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hq'
              rcases hq' with hm | rfl
              · exact h3 q (by simpa [hc] using hm)
              · cases hcl : p.closing with
                | none => rfl
                | some name =>
                  have hnil := (hp_cl name hcl).1
                  rw [hc] at hnil; cases hnil
  | received bytes =>
    simp only [step]
    split
    · exact h
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] <;>
          first | exact h | exact fail_room cfg c _ h
      · split
        · exact fail_room cfg c _ h
        · obtain ⟨-, -, hq, -, hprep⟩ := receive_fields bytes c
          exact drain_room cfg _ _ ⟨by simpa [hq, hprep] using h.1, by simpa [hq, hprep] using h.2.1,
            by simpa [hq] using h.2.2⟩
  | secured p a =>
    simp only [step]
    split
    · exact h
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;>
        first | exact h | exact fail_room cfg c _ h
  | stop =>
    simp only [step]
    split
    · exact h
    · split
      · exact fail_room cfg c _ h
      · exact fail_room cfg c .stopped h
  | _ =>
    simp only [step]
    split
    · exact h
    · exact fail_room cfg c _ h

/-- No more than `prepared_max` statements are ever held. -/
theorem run_prepared (events : List Event) :
    (run cfg (start cfg).1 events).1.prepared.length ≤ cfg.prepared_max := by
  have room : ∀ (c : Conn), Room cfg c → Room cfg (run cfg c events).1 := by
    induction events with
    | nil => exact fun c h => h
    | cons e rest ih => exact fun c h => ih _ (step_room cfg c e h)
  have h := room (start cfg).1 (by
    dsimp only [start, Room]
    split
    · simp
    · split <;> simp)
  exact Nat.le_trans (Nat.le_add_right _ _) h.1

/-- Every entry `c'` holds in `prepared` was either already held by `c` (possibly reordered by LRU
promotion or surviving eviction) or added under the digest of its SQL text. -/
def Grows (c c' : Conn) : Prop :=
  ∀ p ∈ c'.prepared, p ∈ c.prepared ∨ p.2 = statementName p.1

theorem Grows.same {c c' : Conn} (h : c'.prepared = c.prepared) : Grows c c' :=
  fun _ hp => .inl (h ▸ hp)

theorem Grows.trans {a b d : Conn} (h : Grows a b) (h' : Grows b d) : Grows a d :=
  fun p hp => (h' p hp).elim (fun hb => h p hb) .inr

theorem onMessage_grows (c : Conn) (m : Backend) : Grows c (onMessage cfg c m).1 := by
  unfold onMessage
  split
  case h_7 =>
    split
    · unfold onReply
      cases m <;> (try simp only) <;> (repeat' split)
      all_goals first
        | exact .same rfl
        | (intro p hp; rcases List.mem_append.mp hp with h1 | h1
           · exact .inl h1
           · simp only [List.mem_singleton] at h1; exact .inr (by rw [h1]))
        | (intro p hp; exact .inl (by simp [*, List.mem_cons_of_mem _ hp]))
    · cases m <;> (try simp only) <;> exact .same rfl
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;> exact .same rfl

theorem drain_grows (fuel : Nat) (c : Conn) : Grows c (drain cfg fuel c).1 := by
  induction fuel generalizing c with
  | zero => exact .same rfl
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact .same rfl
    · split
      · exact .same rfl
      · exact .same rfl
      · split
        · exact .same rfl
        · rename_i next _ _ m _
          exact Grows.trans (a := c) (onMessage_grows cfg { c with pos := next } m) (ih _)

/-- A step keeps every surviving entry of `prepared` (possibly promoted by LRU or evicted from the
front) and adds new entries only under the digest of their SQL text. -/
theorem step_grows (c : Conn) (e : Event) : Grows c (step cfg c e).1 := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    split
    · exact .same rfl
    · split
      · exact .same rfl
      · split
        · exact .same rfl
        · intro p hp; exact .inl (touchFor_mem r _ c.prepared hp)
  | received bytes =>
    simp only [step]
    split
    · exact .same rfl
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] <;> exact .same rfl
      · split
        · exact .same rfl
        · exact Grows.trans (a := c) (b := receive bytes c) (.same (receive_fields bytes c).2.2.2.2)
            (drain_grows cfg _ _)
  | secured p a =>
    simp only [step]
    split
    · exact .same rfl
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> exact .same rfl
  | stop =>
    simp only [step]
    split
    · exact .same rfl
    · split <;> exact .same rfl
  | _ =>
    simp only [step]
    split
    · exact .same rfl
    · exact .same rfl

theorem run_grows (c : Conn) (events : List Event) : Grows c (run cfg c events).1 := by
  induction events generalizing c with
  | nil => exact .same rfl
  | cons e rest ih => exact Grows.trans (step_grows cfg c e) (ih _)

/-- Every text a connection holds, it holds under the digest of that text. -/
theorem run_named (events : List Event) :
    ∀ p ∈ (run cfg (start cfg).1 events).1.prepared, p.2 = statementName p.1 := by
  have hg := run_grows cfg (start cfg).1 events
  have empty : (start cfg).1.prepared = [] := by
    dsimp only [start]
    split
    · rfl
    · split <;> rfl
  intro p hp
  rcases hg p hp with h | h
  · simp [empty] at h
  · exact h

/-! ## Closing -/

/-- A closed connection stays as it is, and answers a request only by refusing it. -/
theorem step_closed (c : Conn) (e : Event) (h : c.phase = .closed) :
    (step cfg c e).1 = c ∧ ∀ a ∈ (step cfg c e).2, ∃ id, a = .reply id (.refused .notReady) := by
  cases e with
  | submit i r => simp [step, submit, h]
  | _ => simp [step, h]

/-- A connection that ends, breaks or passes its deadline answers every request in flight
`unknown`, and closes. -/
theorem step_lost (c : Conn) (h : c.phase ≠ .closed) (e : Event) (why : Closing)
    (he : e = .ended ∧ why = .ended ∨ e = .broken ∧ why = .broken
      ∨ e = .deadline ∧ why = .deadline) :
    (step cfg c e).1.phase = .closed ∧ (step cfg c e).1.queue = [] ∧
      (step cfg c e).2 = c.queue.map (fun p => .reply p.id .unknown) ++ [.close why] := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [step, h, fail]

/-! ## Bounds -/

theorem fail_queue (c : Conn) (why : Closing) : (fail c why).1.queue = [] := rfl

theorem onMessage_queue (c : Conn) (m : Backend) :
    (onMessage cfg c m).1.queue.length ≤ c.queue.length := by
  unfold onMessage
  split
  case h_7 =>
    split
    · rename_i p rest hq
      unfold onReply
      cases m <;> (try simp only) <;> (repeat' split) <;> simp [fail, hq]
    · cases m <;> (try simp only) <;> simp [fail]
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;> simp [fail]

theorem drain_queue (fuel : Nat) (c : Conn) : (drain cfg fuel c).1.queue.length ≤ c.queue.length := by
  induction fuel generalizing c with
  | zero => simp [drain_zero]
  | succ fuel ih =>
    rw [drain_succ]
    split
    · simp
    · split
      · simp
      · simp [fail]
      · split
        · simp [fail]
        · rename_i next _ _ m _
          exact Nat.le_trans (ih _) (onMessage_queue cfg { c with pos := next } m)

theorem step_queue (c : Conn) (e : Event) (h : c.queue.length ≤ cfg.inflight_max) :
    (step cfg c e).1.queue.length ≤ cfg.inflight_max := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · simp; omega
  | received bytes =>
    simp only [step]
    split
    · exact h
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] <;> simp [fail, h]
      · split
        · simp [fail]
        · have hq := (receive_fields bytes c).2.2.1
          exact Nat.le_trans (drain_queue cfg _ _) (by simpa [hq] using h)
  | secured p a =>
    simp only [step]
    split
    · exact h
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> simp [fail, h]
  | stop =>
    simp only [step]
    split
    · exact h
    · split <;> simp [fail]
  | _ =>
    simp only [step]
    split
    · exact h
    · simp [fail]

/-- No more than `inflight_max` requests are ever in flight. -/
theorem run_queue (c : Conn) (events : List Event) (h : c.queue.length ≤ cfg.inflight_max) :
    (run cfg c events).1.queue.length ≤ cfg.inflight_max := by
  induction events generalizing c with
  | nil => simpa [run] using h
  | cons e rest ih => exact ih _ (step_queue cfg c e h)

theorem start_queue : (start cfg).1.queue = [] := by
  dsimp only [start]
  split
  · rfl
  · split <;> rfl

theorem onMessage_buffer (c : Conn) (m : Backend) :
    (onMessage cfg c m).1.buffer = c.buffer ∧ (onMessage cfg c m).1.pos = c.pos := by
  unfold onMessage
  split
  case h_7 =>
    split
    · unfold onReply
      cases m <;> (try simp only) <;> (repeat' split) <;> simp [fail]
    · cases m <;> (try simp only) <;> simp [fail]
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;> simp [fail]

theorem drain_buffer (fuel : Nat) (c : Conn) {bound : Nat} (h : c.buffer.size - c.pos ≤ bound) :
    (drain cfg fuel c).1.buffer.size - (drain cfg fuel c).1.pos ≤ bound := by
  induction fuel generalizing c with
  | zero => simpa [drain_zero] using h
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact h
    · split
      · exact h
      · exact h
      · split
        · exact h
        · rename_i _ _ next hread _ m _
          obtain ⟨hpos, _, _⟩ := Frame.read_done hread
          obtain ⟨hb, hp⟩ := onMessage_buffer cfg { c with pos := next } m
          apply ih
          rw [hb, hp]
          simp only
          omega

/-- The bytes held and not yet read stay within `message_max + 1`: the reader never waits on more
(`Frame.read_more`), and the loop is asked for no more than `room`. -/
theorem step_buffer (c : Conn) (e : Event) (h : c.buffer.size - c.pos ≤ cfg.message_max + 1) :
    (step cfg c e).1.buffer.size - (step cfg c e).1.pos ≤ cfg.message_max + 1 := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    repeat' split
    all_goals exact h
  | received bytes =>
    simp only [step]
    split
    · exact h
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] <;> exact h
      · split
        · exact h
        · rename_i _ _ hroom
          apply drain_buffer
          rw [receive_size_sub_pos]
          simp only [room] at hroom
          omega
  | secured p a =>
    simp only [step]
    split
    · exact h
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> exact h
  | stop =>
    simp only [step]
    split
    · exact h
    · split <;> exact h
  | _ =>
    simp only [step]
    split
    · exact h
    · exact h

/-- A request in flight keeps at most `rows_max` rows, of at most `replyBytes_max` bytes. -/
def Kept (p : Pending) : Prop :=
  p.rows.length ≤ min p.count cfg.rows_max
    ∧ (p.rows.map rowBytes).sum ≤ min p.bytes cfg.replyBytes_max

theorem onReply_kept (c : Conn) (p : Pending) (rest : List Pending) (m : Backend)
    (hq : c.queue = p :: rest) (h : ∀ q ∈ c.queue, Kept cfg q) :
    ∀ q ∈ (onReply cfg c p rest m).1.queue, Kept cfg q := by
  obtain ⟨hp, hrest⟩ := List.forall_mem_cons.mp (hq ▸ h)
  have same : ∀ p' : Pending, p'.rows = p.rows → p'.count = p.count → p'.bytes = p.bytes →
      ∀ q ∈ p' :: rest, Kept cfg q := fun p' hr hc hb =>
    List.forall_mem_cons.mpr ⟨by simpa [Kept, hr, hc, hb] using hp, hrest⟩
  have emptyRows : ∀ p' : Pending, p'.rows = [] →
      ∀ q ∈ p' :: rest, Kept cfg q := fun p' hr =>
    List.forall_mem_cons.mpr ⟨by simp [Kept, hr], hrest⟩
  unfold onReply
  cases m <;> (try simp only) <;> (repeat' split) <;>
    first
    | exact same _ rfl rfl rfl
    | exact emptyRows _ rfl
    | exact hrest
    | exact h
    | (simp [fail]; done)
    | skip
  all_goals
    refine List.forall_mem_cons.mpr ⟨?_, hrest⟩
    simp only [Kept] at hp ⊢
    (try split) <;> (try simp only [List.length_cons, List.map_cons, List.sum_cons]) <;> omega

theorem onMessage_kept (c : Conn) (m : Backend) (h : ∀ q ∈ c.queue, Kept cfg q) :
    ∀ q ∈ (onMessage cfg c m).1.queue, Kept cfg q := by
  unfold onMessage
  split
  case h_7 =>
    split
    · rename_i p rest hq
      exact onReply_kept cfg c p rest m hq h
    · cases m <;> (try simp only) <;> first | exact h | (simp [fail]; done)
  all_goals
    (try unfold onAuth) <;> (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;> first | exact h | (simp [fail]; done)

theorem drain_kept (fuel : Nat) (c : Conn) (h : ∀ q ∈ c.queue, Kept cfg q) :
    ∀ q ∈ (drain cfg fuel c).1.queue, Kept cfg q := by
  induction fuel generalizing c with
  | zero => simpa [drain_zero] using h
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact h
    · split
      · exact h
      · simp [fail]
      · split
        · simp [fail]
        · rename_i next _ _ m _
          exact ih _ (onMessage_kept cfg { c with pos := next } m h)

theorem step_kept (c : Conn) (e : Event) (h : ∀ q ∈ c.queue, Kept cfg q) :
    ∀ q ∈ (step cfg c e).1.queue, Kept cfg q := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact h q hq
          · simp only [List.mem_singleton] at hq
            simp [hq, Kept]
  | received bytes =>
    simp only [step]
    split
    · exact h
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e] <;> first | exact h | simp [fail]
      · split
        · simp [fail]
        · exact drain_kept cfg _ _ (by simpa [(receive_fields bytes c).2.2.1] using h)
  | secured p a =>
    simp only [step]
    split
    · exact h
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> first | exact h | simp [fail]
  | stop =>
    simp only [step]
    split
    · exact h
    · split <;> simp [fail]
  | _ =>
    simp only [step]
    split
    · exact h
    · simp [fail]

/-- Whatever the server sends, a request in flight keeps at most `rows_max` rows, of at most
`replyBytes_max` bytes. -/
theorem run_kept (c : Conn) (events : List Event) (h : ∀ q ∈ c.queue, Kept cfg q) :
    ∀ q ∈ (run cfg c events).1.queue, Kept cfg q := by
  induction events generalizing c with
  | nil => simpa [run] using h
  | cons e rest ih => exact ih _ (step_kept cfg c e h)

/-! ## Authentication -/

/-- After SCRAM's last message, the connection goes on only once the server's answer carries the
signature of the password. -/
theorem onMessage_saslFinal {c : Conn} {signature : ByteArray} {m : Backend}
    (hc : c.phase = .saslFinal signature) (h : (onMessage cfg c m).1.phase = .saslDone) :
    ∃ data final, m = .authSaslFinal data ∧ String.fromUTF8? data = some final
      ∧ Scram.verify signature final = true := by
  unfold onMessage at h
  rw [hc] at h
  simp only at h
  unfold onSaslFinal at h
  cases m <;> (try simp only at h) <;> (repeat' split at h) <;> (try simp [fail] at h) <;> (try simp [hc] at h)
  rename_i data _ final hfinal hverify
  exact ⟨data, final, rfl, hfinal, hverify⟩

/-- With `requireScram` and a password, a connection that has not finished SCRAM goes on only to
another phase before the server's proof, or closes, or reaches `saslDone` from SCRAM's last
message, by `Scram.verify` of the server's signature: so it is `authed`, and opens, only after
the server proved it knows the password (`onMessage_saslFinal`). An `AuthenticationOk` at once,
or a request for a cleartext password or an MD5 digest, closes it. -/
theorem onMessage_requireScram (hs : cfg.scramOnly = true) {c : Conn} {m : Backend}
    (hc : c.phase = .startup ∨ (∃ b, c.phase = .sasl b) ∨ ∃ s, c.phase = .saslFinal s) :
    ((onMessage cfg c m).1.phase = .closed ∨ (onMessage cfg c m).1.phase = .startup
        ∨ (∃ b, (onMessage cfg c m).1.phase = .sasl b)
        ∨ ∃ s, (onMessage cfg c m).1.phase = .saslFinal s)
      ∨ ((onMessage cfg c m).1.phase = .saslDone ∧ ∃ s data final, c.phase = .saslFinal s
          ∧ m = .authSaslFinal data ∧ String.fromUTF8? data = some final
          ∧ Scram.verify s final = true) := by
  simp only [Config.scramOnly, Bool.and_eq_true, Option.isSome_iff_exists] at hs
  obtain ⟨hr, pw, hpw⟩ := hs
  rcases hc with hc | ⟨b, hc⟩ | ⟨s, hc⟩
  · left
    simp only [onMessage, hc]
    unfold onAuth
    cases m <;> (try simp only) <;> (repeat' split) <;> simp_all [fail, Config.scramOnly]
  · left
    simp only [onMessage, hc]
    unfold onSasl
    cases m <;> (try simp only) <;> (repeat' split) <;> simp_all [fail]
  · by_cases hd : (onMessage cfg c m).1.phase = .saslDone
    · obtain ⟨data, final, h1, h2, h3⟩ := onMessage_saslFinal cfg hc hd
      exact .inr ⟨hd, s, data, final, hc, h1, h2, h3⟩
    · left
      simp only [onMessage, hc] at hd ⊢
      unfold onSaslFinal at hd ⊢
      cases m <;> (try simp only at hd ⊢) <;> (repeat' split) <;> simp_all [fail]

/-- A server that says `AuthenticationOk` before it has proved it knows the password, once SCRAM
has begun, is not trusted: the connection closes. -/
theorem onMessage_sasl_authOk {c : Conn}
    (hc : (∃ b, c.phase = .sasl b) ∨ ∃ s, c.phase = .saslFinal s) :
    onMessage cfg c .authOk = fail c .signature := by
  rcases hc with ⟨b, hc⟩ | ⟨s, hc⟩ <;> simp [onMessage, hc, onSasl, onSaslFinal]

/-- The connection reports itself open only on the server's first `ReadyForQuery` after it
authenticated. -/
theorem onMessage_opened {c : Conn} {m : Backend} (h : .opened ∈ (onMessage cfg c m).2) :
    c.phase = .authed ∧ ∃ s, m = .readyForQuery s := by
  unfold onMessage at h
  split at h
  case h_6 hphase =>
    cases m <;> (try simp only at h) <;> (try simp [fail] at h)
    exact ⟨hphase, _, rfl⟩
  case h_7 =>
    split at h
    · unfold onReply at h
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;> simp [fail] at h
    · cases m <;> (try simp only at h) <;> simp [fail] at h
  all_goals
    (try unfold onAuth at h) <;> (try unfold onSasl at h) <;> (try unfold onSaslFinal at h) <;>
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;> simp [fail] at h


theorem not_mem_fail_startTls {c : Conn} {why : Closing} : .startTls ∉ (fail c why).2 := by
  simp [fail]

theorem onMessage_startTls {c : Conn} {m : Backend} : .startTls ∉ (onMessage cfg c m).2 := by
  intro h
  unfold onMessage at h
  split at h
  case h_7 =>
    split at h
    · unfold onReply at h
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;>
        first | exact not_mem_fail_startTls h | simp at h
    · cases m <;> (try simp only at h) <;> first | exact not_mem_fail_startTls h | simp at h
  all_goals
    (try unfold onAuth at h) <;> (try unfold onSasl at h) <;> (try unfold onSaslFinal at h) <;>
      cases m <;> (try simp only at h) <;> (repeat' split at h) <;>
      first | exact not_mem_fail_startTls h | simp at h

theorem drain_startTls (fuel : Nat) (c : Conn) : .startTls ∉ (drain cfg fuel c).2 := by
  induction fuel generalizing c with
  | zero => simp [drain_zero]
  | succ fuel ih =>
    rw [drain_succ]
    split
    · simp
    · split
      · simp
      · exact not_mem_fail_startTls
      · split
        · exact not_mem_fail_startTls
        · simp only [List.mem_append, not_or]
          exact ⟨onMessage_startTls cfg, ih _⟩

/-! ## TLS first -/

/-- The bytes the connection sends: of the start-up, authentication, `Terminate`, `SSLRequest`
and requests. -/
def Action.bytes : Action → Option ByteArray
  | .send b => some b
  | .query _ b => some b
  | _ => none

def sent (actions : List Action) : List ByteArray := actions.filterMap Action.bytes

@[simp] theorem sent_append (a b : List Action) : sent (a ++ b) = sent a ++ sent b := by
  simp [sent]

theorem sent_fail (c : Conn) (why : Closing) : sent (fail c why).2 = [] := by
  simp [fail, sent, List.filterMap_eq_nil_iff, Action.bytes]

/-- Before TLS, until the IO says the handshake is done, a step sends nothing, and the connection
stays before TLS or closes. -/
theorem step_beforeTls (c : Conn) (e : Event) (hc : c.phase.beforeTls = true)
    (he : ∀ p a, e ≠ .secured p a) :
    sent (step cfg c e).2 = []
      ∧ ((step cfg c e).1.phase.beforeTls = true ∨ (step cfg c e).1.phase = .closed) := by
  have hr : c.phase ≠ .ready := by intro h; simp [h, Phase.beforeTls] at hc
  have hcl : c.phase ≠ .closed := by intro h; simp [h, Phase.beforeTls] at hc
  cases e with
  | submit i r => simp [step, submit, hr, sent, hc, Action.bytes]
  | received bytes =>
    simp only [step, hcl, hc, ↓reduceIte]
    rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e]
    · simp [sent, hc]
    · exact ⟨sent_fail c w, .inr rfl⟩
    · simp [sent, Phase.beforeTls, Action.bytes]
  | secured p a => exact absurd rfl (he p a)
  | stop =>
    simp only [step, hcl, hc, ↓reduceIte]
    exact ⟨sent_fail c _, .inr rfl⟩
  | _ =>
    simp only [step, hcl, ↓reduceIte]
    exact ⟨sent_fail c _, .inr rfl⟩

theorem step_closed_sent (c : Conn) (e : Event) (h : c.phase = .closed) :
    sent (step cfg c e).2 = [] ∧ (step cfg c e).1.phase = .closed := by
  obtain ⟨hs, ha⟩ := step_closed cfg c e h
  refine ⟨?_, by rw [hs]; exact h⟩
  simp only [sent, List.filterMap_eq_nil_iff]
  intro a ha'
  obtain ⟨id, rfl⟩ := ha a ha'
  rfl

/-- From before TLS, a run of events none of which says the handshake is done sends nothing. -/
theorem run_beforeTls (c : Conn) (events : List Event)
    (hc : c.phase.beforeTls = true ∨ c.phase = .closed)
    (he : ∀ e ∈ events, ∀ p a, e ≠ .secured p a) : sent (run cfg c events).2 = [] := by
  induction events generalizing c with
  | nil => rfl
  | cons e rest ih =>
    have he' : ∀ p a, e ≠ .secured p a := he e (List.mem_cons_self ..)
    have hnext : sent (step cfg c e).2 = []
        ∧ ((step cfg c e).1.phase.beforeTls = true ∨ (step cfg c e).1.phase = .closed) := by
      rcases hc with hc | hc
      · exact step_beforeTls cfg c e hc he'
      · obtain ⟨h1, h2⟩ := step_closed_sent cfg c e hc
        exact ⟨h1, .inr h2⟩
    simp only [run, sent_append, hnext.1, List.nil_append]
    exact ih _ hnext.2 fun e h => he e (List.mem_cons_of_mem _ h)

/-- With TLS, the only bytes sent before the IO says the handshake is done are `SSLRequest`'s:
not the start-up, not a password, not a request. -/
theorem tls_first (h : cfg.encryption ≠ .plain) (events : List Event)
    (he : ∀ e ∈ events, ∀ p a, e ≠ .secured p a) :
    ∀ b ∈ sent ((start cfg).2 ++ (run cfg (start cfg).1 events).2), b = sslRequest := by
  have hs : sent (start cfg).2 ⊆ [sslRequest] ∧
      ((start cfg).1.phase.beforeTls = true ∨ (start cfg).1.phase = .closed) := by
    unfold start
    split
    · simp [sent, Action.bytes]
    · split
      · exact absurd ‹_› h
      · simp [sent, Phase.beforeTls, Action.bytes]
      · simp [sent, Phase.beforeTls, Action.bytes]
  intro b hb
  rw [sent_append, run_beforeTls cfg _ events hs.2 he, List.append_nil] at hb
  simpa using hs.1 hb

/-- The handshake starts only on an `S` alone, in answer to `SSLRequest`, or at once with direct
TLS (`start`). -/
theorem step_startTls (c : Conn) (e : Event) (h : .startTls ∈ (step cfg c e).2) :
    c.phase = .sslRequest ∧ ∃ bytes, e = .received bytes ∧ bytes.data.toList = [83] := by
  cases e with
  | submit i r =>
    simp only [step, submit] at h
    repeat' split at h
    all_goals simp at h
  | received bytes =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h
      · rename_i hb
        unfold beforeTls at h
        split at h
        · split at h <;> simp [fail] at h
        · rename_i hp
          split at h
          · simp at h
          · split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              refine ⟨?_, bytes, rfl, byteArray_eq_singleton hcond.1 hcond.2⟩
              cases hq : c.phase <;> simp_all [Phase.beforeTls]
            · split at h <;> simp [fail] at h
      · split at h
        · simp [fail] at h
        · exact absurd h (drain_startTls cfg _ _)
  | secured p a =>
    simp only [step] at h
    split at h
    · simp at h
    · rcases mem_secure cfg h with ⟨_, h⟩ | h
      · simp [fail] at h
      · cases h
  | stop =>
    simp only [step] at h
    split at h
    · simp at h
    · split at h <;> simp [fail] at h
  | _ =>
    simp only [step] at h
    split at h
    · simp at h
    · simp [fail] at h

/-- A server that answers `SSLRequest` with `N` is refused: TLS is never given up. -/
theorem step_refusedTls (c : Conn) (bytes : ByteArray) (hc : c.phase = .sslRequest)
    (hn : bytes.data.toList.head? = some 78) :
    step cfg c (.received bytes) = fail c .refusedTls := by
  obtain ⟨rest, hr⟩ : ∃ rest, bytes.data.toList = 78 :: rest := by
    cases h : bytes.data.toList with
    | nil => simp [h] at hn
    | cons x rest => simp only [h, List.head?_cons, Option.some.injEq] at hn; exact ⟨rest, by rw [hn]⟩
  have hsz : bytes.size ≠ 0 := by
    have : bytes.data.toList.length = bytes.size := Array.length_toList
    rw [hr] at this; simp at this; omega
  have hb0 : bytes[0]? = some 78 := by
    rw [byteArray_getElem?_zero, hr]; rfl
  simp [step, hc, beforeTls, Phase.beforeTls, hsz, hb0]

/-- The start-up is sent after the handshake only when the server chose the ALPN protocol the
encryption allows. -/
theorem step_secured (c : Conn) (p : Option ByteArray) (a : ByteArray) {b : ByteArray}
    (h : .send b ∈ (step cfg c (.secured p a)).2) :
    c.phase = .handshake ∧ alpnOk cfg a = true ∧ b = (startup cfg).encode
      ∧ (step cfg c (.secured p a)).1.endPoint = p := by
  simp only [step] at h ⊢
  split at h
  · simp at h
  · rename_i hcl
    simp only [hcl, ↓reduceIte]
    rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨h1, h2, e⟩ <;> rw [e] at h ⊢
    · simp [fail] at h
    · simp only [List.mem_singleton, Action.send.injEq] at h
      exact ⟨h1, h2, h, rfl⟩

/-! ## Channel binding -/

theorem unbound_ne {mechanisms : List String} {hash : ByteArray} :
    unbound cfg mechanisms ≠ some (.endPoint hash) := by
  unfold unbound
  split
  · simp
  · split <;> simp

theorem unbound_require (hr : cfg.channelBinding = .require) (mechanisms : List String) :
    unbound cfg mechanisms = none := by
  simp [unbound, hr]

/-- SCRAM is bound to a certificate's hash only with TLS, when the server offers
`SCRAM-SHA-256-PLUS`, and to the hash the handshake gave. -/
theorem choose_endPoint {c : Conn} {mechanisms : List String} {hash : ByteArray}
    (h : choose cfg c mechanisms = some (.endPoint hash)) :
    c.endPoint = some hash ∧ Scram.mechanismPlus ∈ mechanisms ∧ cfg.encryption ≠ .plain := by
  unfold choose at h
  split at h
  · rename_i e he
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Scram.Binding.endPoint.injEq] at h
      exact ⟨h ▸ he, hc.2.2, hc.1⟩
    · exact absurd h (unbound_ne cfg)
  · exact absurd h (unbound_ne cfg)

/-- With `channelBinding := require`, SCRAM is always bound to the certificate's hash. -/
theorem choose_require (hr : cfg.channelBinding = .require) {c : Conn} {mechanisms : List String}
    {b : Scram.Binding} (h : choose cfg c mechanisms = some b) :
    ∃ hash, b = .endPoint hash ∧ c.endPoint = some hash := by
  unfold choose at h
  split at h
  · rename_i e he
    split at h
    · exact ⟨e, (Option.some.inj h).symm, he⟩
    · simp [unbound_require cfg hr] at h
  · simp [unbound_require cfg hr] at h

/-- In SCRAM's exchange the binding is to the hash the handshake gave, and with `require` there
is one. -/
def Bound (c : Conn) : Prop :=
  ∀ b, c.phase = .sasl b → (∀ h, b = .endPoint h → c.endPoint = some h)
    ∧ (cfg.channelBinding = .require → ∃ h, b = .endPoint h)

theorem bound_of {c : Conn} (h : ∀ b, c.phase ≠ .sasl b) : Bound cfg c :=
  fun b hb => absurd hb (h b)

theorem bound_fail (c : Conn) (why : Closing) : Bound cfg (fail c why).1 :=
  bound_of cfg (by simp [fail])

theorem onMessage_bound (c : Conn) (m : Backend) (h : Bound cfg c) :
    Bound cfg (onMessage cfg c m).1 := by
  unfold onMessage
  split
  case h_1 =>
    unfold onAuth
    cases m <;> (try simp only) <;> (repeat' split) <;>
      first
      | exact h
      | exact bound_fail cfg c _
      | (apply bound_of; simp [*]; done)
      | skip
    rename_i b hb
    intro b' hb'
    cases hb'
    refine ⟨fun hash hh => ?_, fun hr => ?_⟩
    · cases hh
      exact (choose_endPoint cfg hb).1
    · exact (choose_require cfg hr hb).imp fun _ h => h.1
  case h_7 =>
    split
    · unfold onReply
      cases m <;> (try simp only) <;> (repeat' split) <;>
        first | exact h | exact bound_fail cfg c _ | (apply bound_of; simp [*]; done)
    · cases m <;> (try simp only) <;> first | exact h | exact bound_fail cfg c _
  all_goals
    (try unfold onSasl) <;> (try unfold onSaslFinal) <;>
      cases m <;> (try simp only) <;> (repeat' split) <;>
      first | exact h | exact bound_fail cfg c _ | (apply bound_of; simp [*]; done)

theorem drain_bound (fuel : Nat) (c : Conn) (h : Bound cfg c) : Bound cfg (drain cfg fuel c).1 := by
  induction fuel generalizing c with
  | zero => exact h
  | succ fuel ih =>
    rw [drain_succ]
    split
    · exact h
    · split
      · exact h
      · exact bound_fail cfg c _
      · split
        · exact bound_fail cfg c _
        · exact ih _ (onMessage_bound cfg _ _ h)

theorem step_bound (c : Conn) (e : Event) (h : Bound cfg c) : Bound cfg (step cfg c e).1 := by
  cases e with
  | submit i r =>
    simp only [step, submit]
    repeat' split
    all_goals first | exact h | exact fun b hb => h b hb
  | received bytes =>
    simp only [step]
    split
    · exact h
    · split
      · rcases beforeTls_cases c bytes with e | ⟨w, e⟩ | e <;> rw [e]
        · exact h
        · exact bound_fail cfg c _
        · (apply bound_of; simp)
      · split
        · exact bound_fail cfg c _
        · obtain ⟨hph, -, -, hep, -⟩ := receive_fields bytes c
          exact drain_bound cfg _ _ (fun b hb => by
            have := h b (by simpa [hph] using hb)
            simpa [hep] using this)
  | secured p a =>
    simp only [step]
    split
    · exact h
    · rcases secure_cases cfg c p a with ⟨w, e⟩ | ⟨_, _, e⟩ <;> rw [e]
      · exact bound_fail cfg c _
      · (apply bound_of; simp)
  | stop =>
    simp only [step]
    split
    · exact h
    · split <;> exact bound_fail cfg c .stopped
  | _ =>
    simp only [step]
    split
    · exact h
    · exact bound_fail cfg c _

/-- Over every run from the start, SCRAM's binding is to the certificate's hash that the handshake
gave (`Event.secured`), and with `channelBinding := require` it is bound. -/
theorem run_bound (events : List Event) : Bound cfg (run cfg (start cfg).1 events).1 := by
  have hs : Bound cfg (start cfg).1 := by
    apply bound_of
    unfold start
    split
    · simp
    · split <;> simp
  suffices ∀ c, Bound cfg c → Bound cfg (run cfg c events).1 from this _ hs
  induction events with
  | nil => exact fun c h => h
  | cons e rest ih => exact fun c h => ih _ (step_bound cfg c e h)

/-- In SCRAM's exchange with binding `b`, the client's last message binds `b`: its `c=` is
`b`'s GS2 header and binding data in base 64 (`Scram.Binding.data`), the certificate's hash for
`tls-server-end-point` (`Scram.Binding.data_endPoint`), which is the one the handshake gave
(`Conn.run_bound`). -/
theorem onMessage_binds {c : Conn} {b : Scram.Binding} {m : Backend} {bytes : ByteArray}
    (hc : c.phase = .sasl b) (h : .send bytes ∈ (onMessage cfg c m).2) :
    ∃ final nonce proof, bytes = (Frontend.saslResponse final.toUTF8).encode
      ∧ final = "c=" ++ Base64.encode .std b.data ++ ",r=" ++ nonce ++ ",p=" ++ proof := by
  simp only [onMessage, hc] at h
  unfold onSasl at h
  cases m <;> (try simp only at h) <;> (repeat' split at h) <;> (try simp [fail] at h)
  rename_i final signature hr
  obtain ⟨nonce, proof, hf⟩ := Scram.respond_binds hr
  exact ⟨final, nonce, proof, h, hf⟩

end Lanes.Postgres.Conn
