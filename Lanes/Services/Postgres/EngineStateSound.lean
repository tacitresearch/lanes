/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.EngineState

/-! Soundness of `Postgres.ResolverMap` refcounting and `Postgres.Wire` failover/probe/handshake transitions. -/

@[expose] public section

namespace Lanes.Postgres

theorem clampWaitMs_toNat (ms : Nat) :
    (clampWaitMs ms).toNat = min ms 2147483647 := by
  unfold clampWaitMs
  have hlt : min ms 2147483647 < UInt32.size := by
    have : min ms 2147483647 ≤ 2147483647 := Nat.min_le_right _ _
    have hsize : UInt32.size = 4294967296 := rfl
    omega
  simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem clampWaitMs_le (ms : Nat) :
    (clampWaitMs ms).toNat ≤ ms ∧ (clampWaitMs ms).toNat ≤ 2147483647 := by
  rw [clampWaitMs_toNat]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem literalAddress?_ipv4 (host : String) (n : Fin (2 ^ 32))
    (h : Address.of host = .ip (.v4 n)) :
    ∃ bs, literalAddress? host = some bs ∧ bs.size = 4 := by
  refine ⟨⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩, ?_, ?_⟩
  · simp [literalAddress?, h]
  · simp [ByteArray.size, Digits.length_split]

theorem literalAddress?_ipv6 (host : String) (n : Fin (2 ^ 128))
    (h : Address.of host = .ip (.v6 n)) :
    ∃ bs, literalAddress? host = some bs ∧ bs.size = 16 := by
  refine ⟨⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩, ?_, ?_⟩
  · simp [literalAddress?, h]
  · simp [ByteArray.size, Digits.length_split]

theorem literalAddress?_name (host s : String) (h : Address.of host = .name s) :
    literalAddress? host = none := by
  simp [literalAddress?, h]

namespace ResolverMap

variable {R : Type}

/-- Every live entry in `st` has a strictly positive reference count. -/
def Positive (st : ResolverMap R) : Prop :=
  ∀ (name : String) r refs, st.2[name]? = some (r, refs) → 0 < refs

theorem lookupAndInc_positive (name : String) {st : ResolverMap R} (h : Positive st) :
    Positive (lookupAndInc name st).2 := by
  rcases st with ⟨next, m⟩
  cases hm : m[name]? with
  | none => simpa [lookupAndInc, hm] using h
  | some p =>
    rcases p with ⟨r0, refs0⟩
    intro k r refs hk
    simp only [lookupAndInc, hm, Std.HashMap.getElem?_insert] at hk
    split at hk
    · cases hk; omega
    · exact h k r refs hk

theorem insertOrInc_positive (name : String) (mkFresh : Nat → R) {st : ResolverMap R}
    (h : Positive st) :
    Positive (insertOrInc name mkFresh st).2 := by
  rcases st with ⟨next, m⟩
  cases hm : m[name]? with
  | none =>
    intro k r refs hk
    simp only [insertOrInc, hm, Std.HashMap.getElem?_insert] at hk
    split at hk
    · cases hk; omega
    · exact h k r refs hk
  | some p =>
    rcases p with ⟨r0, refs0⟩
    intro k r refs hk
    simp only [insertOrInc, hm, Std.HashMap.getElem?_insert] at hk
    split at hk
    · cases hk; omega
    · exact h k r refs hk

theorem insertOrInc_fresh (name : String) (mkFresh : Nat → R) {st : ResolverMap R}
    (hnone : st.2[name]? = none) :
    (insertOrInc name mkFresh st).1 = (mkFresh st.1, false) ∧
    (insertOrInc name mkFresh st).2.1 = st.1 + 1 ∧
    (insertOrInc name mkFresh st).2.2[name]? = some (mkFresh st.1, 1) ∧
    ∀ k, k ≠ name → (insertOrInc name mkFresh st).2.2[k]? = st.2[k]? := by
  rcases st with ⟨next, m⟩
  refine ⟨by simp [insertOrInc, hnone], by simp [insertOrInc, hnone],
    by simp [insertOrInc, hnone], ?_⟩
  intro k hk
  simp only [insertOrInc, hnone, Std.HashMap.getElem?_insert]
  have hne : (name == k) = false := by
    simpa [beq_iff_eq] using Ne.symm hk
  simp [hne]

theorem decAndCheckLast_positive (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} (h : Positive st) :
    Positive (decAndCheckLast name idOf targetId st).2 := by
  rcases st with ⟨next, m⟩
  cases hm : m[name]? with
  | none => simpa [decAndCheckLast, hm] using h
  | some p =>
    rcases p with ⟨cur, refs0⟩
    by_cases hid : (idOf cur == targetId) = true
    · by_cases hle : refs0 ≤ 1
      · intro k r refs hk
        simp only [decAndCheckLast, hm, hid, ↓reduceIte, hle, Std.HashMap.getElem?_erase] at hk
        split at hk
        · cases hk
        · exact h k r refs hk
      · intro k r refs hk
        simp only [decAndCheckLast, hm, hid, ↓reduceIte, hle, Std.HashMap.getElem?_insert] at hk
        split at hk
        · cases hk; omega
        · exact h k r refs hk
    · simpa [decAndCheckLast, hm, hid] using h

theorem decAndCheckLast_true_erases (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} (h : (decAndCheckLast name idOf targetId st).1 = true) :
    (decAndCheckLast name idOf targetId st).2.2[name]? = none := by
  rcases st with ⟨next, m⟩
  cases hm : m[name]? with
  | none => simp [decAndCheckLast, hm] at h
  | some p =>
    rcases p with ⟨cur, refs0⟩
    by_cases hid : (idOf cur == targetId) = true
    · by_cases hle : refs0 ≤ 1
      · simp [decAndCheckLast, hm, hid, hle]
      · simp [decAndCheckLast, hm, hid, hle] at h
    · simp [decAndCheckLast, hm, hid] at h

theorem lookupAndInc_hit (name : String) {st : ResolverMap R} {r : R} {refs : Nat}
    (h : st.2[name]? = some (r, refs)) :
    (lookupAndInc name st).1 = some r ∧
    (lookupAndInc name st).2.1 = st.1 ∧
    (lookupAndInc name st).2.2[name]? = some (r, refs + 1) ∧
    ∀ k, k ≠ name → (lookupAndInc name st).2.2[k]? = st.2[k]? := by
  rcases st with ⟨next, m⟩
  refine ⟨by simp [lookupAndInc, h], by simp [lookupAndInc, h], by simp [lookupAndInc, h], ?_⟩
  intro k hk
  simp only [lookupAndInc, h, Std.HashMap.getElem?_insert]
  have hne : (name == k) = false := by
    simpa [beq_iff_eq] using Ne.symm hk
  simp [hne]

theorem lookupAndInc_miss (name : String) {st : ResolverMap R} (h : st.2[name]? = none) :
    lookupAndInc name st = (none, st) := by
  rcases st with ⟨next, m⟩
  simp [lookupAndInc, h]

theorem insertOrInc_hit (name : String) (mkFresh : Nat → R) {st : ResolverMap R}
    {r : R} {refs : Nat} (h : st.2[name]? = some (r, refs)) :
    (insertOrInc name mkFresh st).1 = (r, true) ∧
    (insertOrInc name mkFresh st).2.1 = st.1 ∧
    (insertOrInc name mkFresh st).2.2[name]? = some (r, refs + 1) ∧
    ∀ k, k ≠ name → (insertOrInc name mkFresh st).2.2[k]? = st.2[k]? := by
  rcases st with ⟨next, m⟩
  refine ⟨by simp [insertOrInc, h], by simp [insertOrInc, h], by simp [insertOrInc, h], ?_⟩
  intro k hk
  simp only [insertOrInc, h, Std.HashMap.getElem?_insert]
  have hne : (name == k) = false := by
    simpa [beq_iff_eq] using Ne.symm hk
  simp [hne]

theorem decAndCheckLast_last (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} {cur : R} {refs : Nat}
    (h : st.2[name]? = some (cur, refs)) (hid : idOf cur = targetId) (hle : refs ≤ 1) :
    (decAndCheckLast name idOf targetId st).1 = true ∧
    (decAndCheckLast name idOf targetId st).2.1 = st.1 ∧
    (decAndCheckLast name idOf targetId st).2.2[name]? = none ∧
    ∀ k, k ≠ name → (decAndCheckLast name idOf targetId st).2.2[k]? = st.2[k]? := by
  rcases st with ⟨next, m⟩
  refine ⟨by simp [decAndCheckLast, h, hid, hle], by simp [decAndCheckLast, h, hid, hle],
    by simp [decAndCheckLast, h, hid, hle], ?_⟩
  intro k hk
  simp only [decAndCheckLast, h, hid, beq_self_eq_true, ↓reduceIte, hle, Std.HashMap.getElem?_erase]
  have hne : (name == k) = false := by
    simpa [beq_iff_eq] using Ne.symm hk
  simp [hne]

theorem decAndCheckLast_dec (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} {cur : R} {refs : Nat}
    (h : st.2[name]? = some (cur, refs)) (hid : idOf cur = targetId) (hgt : 1 < refs) :
    (decAndCheckLast name idOf targetId st).1 = false ∧
    (decAndCheckLast name idOf targetId st).2.1 = st.1 ∧
    (decAndCheckLast name idOf targetId st).2.2[name]? = some (cur, refs - 1) ∧
    ∀ k, k ≠ name → (decAndCheckLast name idOf targetId st).2.2[k]? = st.2[k]? := by
  rcases st with ⟨next, m⟩
  have hnotle : ¬ refs ≤ 1 := by omega
  refine ⟨by simp [decAndCheckLast, h, hid, hnotle], by simp [decAndCheckLast, h, hid, hnotle],
    by simp [decAndCheckLast, h, hid, hnotle], ?_⟩
  intro k hk
  simp only [decAndCheckLast, h, hid, beq_self_eq_true, ↓reduceIte, hnotle,
    Std.HashMap.getElem?_insert]
  have hne : (name == k) = false := by
    simpa [beq_iff_eq] using Ne.symm hk
  simp [hne]

theorem decAndCheckLast_mismatch (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} {cur : R} {refs : Nat}
    (h : st.2[name]? = some (cur, refs)) (hne : idOf cur ≠ targetId) :
    decAndCheckLast name idOf targetId st = (false, st) := by
  rcases st with ⟨next, m⟩
  have hbeq : (idOf cur == targetId) = false := by simpa [beq_iff_eq] using hne
  simp [decAndCheckLast, h, hbeq]

theorem decAndCheckLast_absent (name : String) (idOf : R → Nat) (targetId : Nat)
    {st : ResolverMap R} (h : st.2[name]? = none) :
    decAndCheckLast name idOf targetId st = (false, st) := by
  rcases st with ⟨next, m⟩
  simp [decAndCheckLast, h]

end ResolverMap

namespace Wire

variable {S : Type}

theorem stepOpened_any (line : LineOf S) (now_ms : Nat) (h : line.want = .any) :
    stepOpened line now_ms = ({ line with opened := true }, [], some .opened) := by
  simp [stepOpened, h]

theorem stepOpened_probing (line : LineOf S) (now_ms : Nat) (h : line.want ≠ .any) :
    (stepOpened line now_ms).1.probing = some line.next ∧
    (stepOpened line now_ms).1.opened = line.opened ∧
    (stepOpened line now_ms).2.2 = none := by
  have hne : (line.want == .any) = false := by simpa [beq_iff_eq] using h
  simp [stepOpened, hne, submitStep, stepConn]

theorem stepReply_none_deliver (line : LineOf S) (replied : Nat) (reply : Reply)
    (h : line.probing = none) :
    stepReply line replied reply = .deliver line replied reply := by
  simp [stepReply, h]

theorem stepReply_probe_accepts (line : LineOf S) (probeId : Nat) (reply : Reply)
    (hprobe : line.probing = some probeId)
    (hacc : (ServerState.ofReply reply).any line.want.accepts = true) :
    stepReply line probeId reply = .opened { line with probing := none, opened := true } := by
  simp [stepReply, hprobe, hacc]

theorem stepReply_probe_rejects (line : LineOf S) (probeId : Nat) (reply : Reply)
    (hprobe : line.probing = some probeId)
    (hrej : (ServerState.ofReply reply).any line.want.accepts = false) :
    ∃ line' sends, stepReply line probeId reply = .redial line' sends ∧ line'.probing = none := by
  simp only [stepReply, hprobe, beq_self_eq_true, ↓reduceIte, hrej, Bool.false_eq_true]
  exact ⟨(stepConn { line with probing := none } .stop).1, _, rfl, by simp [stepConn]⟩

theorem stepClose_opened (line : LineOf S) (why : Closing) (h : line.opened = true) :
    stepClose line why = .closed why := by
  simp [stepClose, h]

theorem stepClose_redial (line : LineOf S) (why : Closing) (h : line.opened = false)
    (hrest : line.dialRest ≠ []) (hwhy : why ≠ .stopped) :
    stepClose line why = .redial line.dialRest why := by
  have hne : line.dialRest.isEmpty = false := by
    cases hd : line.dialRest with
    | nil => exact absurd hd hrest
    | cons _ _ => rfl
  cases why <;> simp_all [stepClose]

theorem stepClose_failed (line : LineOf S) (why : Closing) (h : line.opened = false)
    (hrest : line.dialRest = []) :
    stepClose line why = .failed why := by
  cases why <;> simp [stepClose, h, hrest]

/-- A line the client stops before it opened is not dialled again at its next host, whatever
hosts are left: a connection dropped at a stop opens no other. -/
theorem stepClose_stopped (line : LineOf S) (h : line.opened = false) :
    stepClose line .stopped = .failed .stopped := by
  simp [stepClose, h]

theorem classifyShake_failed (line : LineOf S) (err? : Option String) :
    ∃ msg, classifyShake line .failed err? = ({ line with phase := .failed }, some (.insecure msg)) := by
  cases err? with
  | none => exact ⟨"the handshake failed", rfl⟩
  | some e => exact ⟨e, rfl⟩

theorem allowedTimeoutMs_opened (cfg : Client.Config) :
    allowedTimeoutMs cfg true = cfg.timeout_ms := rfl

theorem allowedTimeoutMs_unopened (cfg : Client.Config) :
    allowedTimeoutMs cfg false = cfg.connectTimeout_ms.getD cfg.timeout_ms := rfl

theorem markClosed_spec (line : LineOf S) :
    (markClosed line).closed = true ∧
    (markClosed line).out = .empty ∧
    (markClosed line).sent = 0 := by
  simp [markClosed]

theorem startLine_init (socket : UInt32) (addr : ByteArray) (target : Target)
    (want : TargetSessionAttrs) (dialRest : List (TargetSessionAttrs × Target))
    (clientCfg : Client.Config) (nonce : String) (now_ms : Nat) (lastClosing : Option Closing) :
    let line := (startLine (S := S) socket addr target want dialRest clientCfg nonce now_ms lastClosing).1
    line.opened = false ∧ line.probing = none ∧ line.closed = false ∧
    line.next = 0 ∧ line.phase = .clear := by
  simp [startLine]

theorem submitStep_next (line : LineOf S) (req : Request) (now_ms : Nat) :
    (submitStep line req now_ms).1.next = line.next + 1 ∧
    (submitStep line req now_ms).2.1 = line.next := by
  simp [submitStep, stepConn]

theorem stepReply_probe_ne (line : LineOf S) (probeId replied : Nat) (reply : Reply)
    (hprobe : line.probing = some probeId) (hne : replied ≠ probeId) :
    stepReply line replied reply = .deliver line replied reply := by
  have hbeq : (replied == probeId) = false := by simpa [beq_iff_eq] using hne
  simp [stepReply, hprobe, hbeq]

theorem classifyShake_non_failed (line : LineOf S) (phase : Dial.Phase) (err? : Option String)
    (h : phase ≠ .failed) :
    (classifyShake line phase err?).2 = none ∧
    (classifyShake line phase err?).1.phase = phase := by
  cases phase with
  | failed => exact absurd rfl h
  | clear | shaking | up => simp [classifyShake]

end Wire

end Lanes.Postgres
