/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Message
public import Lanes.Proof.Utf8
public import Lanes.Proof.ByteArray
import all Lanes.Services.Postgres.Message

/-!
The decoders read back what the encoders write: every backend message within its bounds, in a
frame wherever it starts in a buffer and whatever follows it (`Backend.read_encode`), and every
frontend message (`Frontend.decode_encode`). Direct `ByteArray` decoding (`Backend.decode`) and
encoding (`Frontend.encode`) agree identically with the `List UInt8` specifications
(`Backend.decode_eq_decodeBody`, `Frontend.encode_eq_wire`). A frame is read only when it is all
there, and the reader waits only while fewer than `message_max` bytes are there (`Frame.read_more`).
-/

@[expose] public section

namespace Lanes.Postgres

/-! ## Direct `ByteArray` builder equivalence -/

private theorem toList_emptyWithCapacity (c : Nat) :
    (ByteArray.emptyWithCapacity c).data.toList = [] := rfl

private theorem toList_pushU16 (out : ByteArray) (n : Nat) :
    (pushU16 out n).data.toList = out.data.toList ++ putU16 n := by
  simp [pushU16, putU16, List.append_assoc]

private theorem toList_pushU32 (out : ByteArray) (n : Nat) :
    (pushU32 out n).data.toList = out.data.toList ++ putU32 n := by
  simp [pushU32, putU32, List.append_assoc]

private theorem toList_pushStr (out : ByteArray) (s : String) :
    (pushStr out s).data.toList = out.data.toList ++ putStr s := by
  simp [pushStr, putStr, ByteArray.data_append]

private theorem toList_pushParam (out : ByteArray) (p : String × String) :
    (pushParam out p).data.toList = out.data.toList ++ putParam p := by
  simp [pushParam, putParam, toList_pushStr, List.append_assoc]

private theorem toList_pushValue (out : ByteArray) (v : Option ByteArray) :
    (pushValue out v).data.toList = out.data.toList ++ putValue v := by
  cases v with
  | none => simp [pushValue, putValue, toList_pushU32]
  | some b => simp [pushValue, putValue, ByteArray.data_append, toList_pushU32, List.append_assoc]

private theorem toList_foldl_push {α : Type} (push : ByteArray → α → ByteArray)
    (enc : α → List UInt8) (h : ∀ out a, (push out a).data.toList = out.data.toList ++ enc a) :
    ∀ (as : List α) (out : ByteArray),
      (as.foldl push out).data.toList = out.data.toList ++ as.flatMap enc
  | [], out => by simp
  | a :: as, out => by
    simp only [List.foldl_cons, List.flatMap_cons, toList_foldl_push push enc h as (push out a),
      h out a, List.append_assoc]

private theorem toList_pushList16 {α : Type} (push : ByteArray → α → ByteArray)
    (enc : α → List UInt8) (h : ∀ out a, (push out a).data.toList = out.data.toList ++ enc a)
    (out : ByteArray) (as : List α) :
    (pushList16 push out as).data.toList = out.data.toList ++ putList16 enc as := by
  simp [pushList16, putList16, toList_foldl_push push enc h, toList_pushU16, List.append_assoc]

private theorem toList_pushTerminated {α : Type} (push : ByteArray → α → ByteArray)
    (enc : α → List UInt8) (h : ∀ out a, (push out a).data.toList = out.data.toList ++ enc a)
    (out : ByteArray) (as : List α) :
    (pushTerminated push out as).data.toList = out.data.toList ++ putTerminated enc as := by
  simp [pushTerminated, putTerminated, toList_foldl_push push enc h, List.append_assoc]

theorem Frontend.toList_encodeBody (m : Frontend) : m.encodeBody.data.toList = m.body := by
  cases m with
  | startup params =>
    simp [encodeBody, body, toList_pushTerminated pushParam putParam toList_pushParam, toList_pushU32]
  | password p => simp [encodeBody, body, toList_pushStr]
  | saslInitial mechanism data =>
    simp [encodeBody, body, ByteArray.data_append, toList_pushU32, toList_pushStr, List.append_assoc]
  | saslResponse data => rfl
  | query sql => simp [encodeBody, body, toList_pushStr]
  | parse statement sql types =>
    simp [encodeBody, body, toList_pushList16 pushU32 putU32 toList_pushU32, toList_pushStr,
      List.append_assoc]
  | bind portal statement formats params results =>
    simp [encodeBody, body,
      toList_pushList16 pushU16 putU16 toList_pushU16,
      toList_pushList16 pushValue putValue toList_pushValue,
      toList_pushStr, List.append_assoc]
  | describe portal name =>
    cases portal <;> simp [encodeBody, body, toList_pushStr, toList_emptyWithCapacity]
  | close portal name =>
    cases portal <;> simp [encodeBody, body, toList_pushStr, toList_emptyWithCapacity]
  | execute portal rows =>
    simp [encodeBody, body, toList_pushU32, toList_pushStr]
  | sync => rfl
  | terminate => rfl

theorem Frontend.size_encodeBody (m : Frontend) : m.encodeBody.size = m.body.length := by
  rw [← m.toList_encodeBody, Array.length_toList]; rfl

/-- Direct `ByteArray` frontend encoding produces the exact same bytes as `Frontend.wire`. -/
theorem Frontend.encode_eq_wire (m : Frontend) : m.encode = ⟨m.wire.toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext'
  cases m with
  | startup params =>
    simp [encode, wire, toList_pushU32, toList_emptyWithCapacity, toList_encodeBody, size_encodeBody]
  | _ =>
    simp [encode, wire, toList_pushU32, toList_emptyWithCapacity, toList_encodeBody, size_encodeBody]

theorem Frontend.toList_pushWire (out : ByteArray) (m : Frontend) :
    (m.pushWire out).data.toList = out.data.toList ++ m.wire := by
  cases m with
  | startup params =>
    simp [pushWire, wire, toList_pushU32, toList_encodeBody, size_encodeBody, List.append_assoc]
  | _ =>
    simp [pushWire, wire, toList_pushU32, toList_encodeBody, size_encodeBody, List.append_assoc]

/-! ## Direct `ByteArray` cursor reader equivalence -/

/-- `r` on `(b, pos)` matches `p` on `b.data.toList.drop pos` and stays within `b.size`. -/
private def BaMatch {α : Type} (r : BaRead α) (p : Parse α) : Prop :=
  ∀ (b : ByteArray) (pos : Nat), pos ≤ b.size →
    (match r b pos with
      | none => p (b.data.toList.drop pos) = none
      | some (a, pos') => pos' ≤ b.size ∧ p (b.data.toList.drop pos) = some (a, b.data.toList.drop pos'))

private theorem getElem?_ba (b : ByteArray) (pos : Nat) :
    b[pos]? = b.data.toList[pos]? := by
  have hlen : b.data.toList.length = b.size := Array.length_toList
  by_cases h : pos < b.size
  · have hl : pos < b.data.toList.length := by omega
    rw [getElem?_pos b pos h, List.getElem?_eq_getElem hl]
    rfl
  · have hl : b.data.toList.length ≤ pos := by omega
    rw [getElem?_neg b pos h, List.getElem?_eq_none hl]

private theorem drop_eq_cons_of_lt {α : Type} {l : List α} {pos : Nat} (h : pos < l.length) :
    l.drop pos = l[pos] :: l.drop (pos + 1) :=
  List.drop_eq_getElem_cons h

private theorem drop_eq_nil_of_ge {α : Type} {l : List α} {pos : Nat} (h : l.length ≤ pos) :
    l.drop pos = [] :=
  List.drop_eq_nil_of_le h

private theorem toList_extract_eq (b : ByteArray) (lo hi : Nat) :
    (b.extract lo hi).data.toList = (b.data.toList.drop lo).take (hi - lo) := by
  have hlen : b.data.toList.length = b.size := Array.length_toList
  apply List.ext_getElem
  · rw [Array.length_toList]
    change (b.extract lo hi).size = _
    rw [ByteArray.size_extract, List.length_take, List.length_drop, hlen]
    omega
  · intro i h1 h2
    have hi_lt : i < (b.extract lo hi).size := by
      have : (b.extract lo hi).data.toList.length = (b.extract lo hi).size := Array.length_toList
      omega
    change (b.extract lo hi)[i]'hi_lt = _
    rw [ByteArray.getElem_extract, List.getElem_take, List.getElem_drop]
    rfl

private theorem baMatch_byte : BaMatch baByte byte := by
  intro b pos hpos
  unfold baByte
  rw [getElem?_ba]
  have hlen : b.data.toList.length = b.size := Array.length_toList
  by_cases hlt : pos < b.size
  · have hl : pos < b.data.toList.length := by omega
    rw [List.getElem?_eq_getElem hl, drop_eq_cons_of_lt hl]
    exact ⟨by omega, rfl⟩
  · have hge : b.data.toList.length ≤ pos := by omega
    rw [List.getElem?_eq_none hge, drop_eq_nil_of_ge hge]
    rfl

private theorem baMatch_u16 : BaMatch baU16 getU16 := by
  intro b pos hpos
  unfold baU16
  rw [getElem?_ba b pos, getElem?_ba b (pos + 1)]
  have hlen : b.data.toList.length = b.size := Array.length_toList
  by_cases h1 : pos + 1 < b.size
  · have hl0 : pos < b.data.toList.length := by omega
    have hl1 : pos + 1 < b.data.toList.length := by omega
    rw [List.getElem?_eq_getElem hl0, List.getElem?_eq_getElem hl1,
      drop_eq_cons_of_lt hl0, drop_eq_cons_of_lt hl1]
    exact ⟨by omega, rfl⟩
  · by_cases h0 : pos < b.size
    · have hl0 : pos < b.data.toList.length := by omega
      have hge1 : b.data.toList.length ≤ pos + 1 := by omega
      rw [List.getElem?_eq_getElem hl0, List.getElem?_eq_none hge1,
        drop_eq_cons_of_lt hl0, drop_eq_nil_of_ge hge1]
      rfl
    · have hge0 : b.data.toList.length ≤ pos := by omega
      rw [List.getElem?_eq_none hge0, drop_eq_nil_of_ge hge0]
      rfl

private theorem baMatch_u32 : BaMatch baU32 getU32 := by
  intro b pos hpos
  unfold baU32
  rw [getElem?_ba b pos, getElem?_ba b (pos + 1), getElem?_ba b (pos + 2), getElem?_ba b (pos + 3)]
  have hlen : b.data.toList.length = b.size := Array.length_toList
  by_cases h3 : pos + 3 < b.size
  · have hl0 : pos < b.data.toList.length := by omega
    have hl1 : pos + 1 < b.data.toList.length := by omega
    have hl2 : pos + 2 < b.data.toList.length := by omega
    have hl3 : pos + 3 < b.data.toList.length := by omega
    rw [List.getElem?_eq_getElem hl0, List.getElem?_eq_getElem hl1,
      List.getElem?_eq_getElem hl2, List.getElem?_eq_getElem hl3,
      drop_eq_cons_of_lt hl0, drop_eq_cons_of_lt hl1,
      drop_eq_cons_of_lt hl2, drop_eq_cons_of_lt hl3]
    exact ⟨by omega, rfl⟩
  · have hlt_cases : pos ≥ b.size ∨ pos + 1 ≥ b.size ∨ pos + 2 ≥ b.size ∨ pos + 3 ≥ b.size := by omega
    rcases hlt_cases with h0 | h1 | h2 | h3'
    · rw [List.getElem?_eq_none (by omega), drop_eq_nil_of_ge (by omega)]; rfl
    · by_cases hp0 : pos < b.size
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega),
          drop_eq_cons_of_lt (by omega), drop_eq_nil_of_ge (by omega)]; rfl
      · rw [List.getElem?_eq_none (by omega), drop_eq_nil_of_ge (by omega)]; rfl
    · by_cases hp1 : pos + 1 < b.size
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_none (by omega),
          drop_eq_cons_of_lt (by omega), drop_eq_cons_of_lt (by omega),
          drop_eq_nil_of_ge (by omega)]; rfl
      · by_cases hp0 : pos < b.size
        · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega),
            drop_eq_cons_of_lt (by omega), drop_eq_nil_of_ge (by omega)]; rfl
        · rw [List.getElem?_eq_none (by omega), drop_eq_nil_of_ge (by omega)]; rfl
    · by_cases hp2 : pos + 2 < b.size
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega),
          drop_eq_cons_of_lt (by omega), drop_eq_cons_of_lt (by omega),
          drop_eq_cons_of_lt (by omega), drop_eq_nil_of_ge (by omega)]; rfl
      · by_cases hp1 : pos + 1 < b.size
        · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_none (by omega),
            drop_eq_cons_of_lt (by omega), drop_eq_cons_of_lt (by omega),
            drop_eq_nil_of_ge (by omega)]; rfl
        · by_cases hp0 : pos < b.size
          · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega),
              drop_eq_cons_of_lt (by omega), drop_eq_nil_of_ge (by omega)]; rfl
          · rw [List.getElem?_eq_none (by omega), drop_eq_nil_of_ge (by omega)]; rfl

private theorem baFindNul_spec (b : ByteArray) :
    ∀ (fuel pos : Nat), fuel = b.size - pos → pos ≤ b.size →
      match baFindNul b fuel pos with
      | none => untilNul (b.data.toList.drop pos) = none
      | some nul =>
        pos ≤ nul ∧ nul < b.size ∧
        untilNul (b.data.toList.drop pos) =
          some ((b.data.toList.drop pos).take (nul - pos), b.data.toList.drop (nul + 1))
  | 0, pos, hfuel, hpos => by
    have hlen : b.data.toList.length = b.size := Array.length_toList
    have heq : pos = b.size := by omega
    rw [heq, drop_eq_nil_of_ge (by omega)]
    rfl
  | fuel + 1, pos, hfuel, hpos => by
    have hlen : b.data.toList.length = b.size := Array.length_toList
    have hlt : pos < b.size := by omega
    have hl : pos < b.data.toList.length := by omega
    unfold baFindNul
    rw [getElem?_ba, List.getElem?_eq_getElem hl, drop_eq_cons_of_lt hl]
    dsimp only
    by_cases hz : b.data.toList[pos] = 0
    · simp only [hz, ↓reduceIte, untilNul, Nat.sub_self, List.take_zero]
      exact ⟨Nat.le_refl _, hlt, trivial⟩
    · simp only [hz, ↓reduceIte, untilNul]
      have ih := baFindNul_spec b fuel (pos + 1) (by omega) (by omega)
      cases hf : baFindNul b fuel (pos + 1) with
      | none =>
        rw [hf] at ih
        simp [ih]
      | some nul =>
        rw [hf] at ih
        obtain ⟨hle, hnul, hu⟩ := ih
        refine ⟨by omega, hnul, ?_⟩
        rw [hu]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        rw [show nul - pos = (nul - (pos + 1)) + 1 by omega, List.take_succ_cons]

private theorem baMatch_str : BaMatch baStr getStr := by
  intro b pos hpos
  unfold baStr getStr
  have h := baFindNul_spec b (b.size - pos) pos rfl hpos
  cases hf : baFindNul b (b.size - pos) pos with
  | none =>
    rw [hf] at h
    simp [h]
  | some nul =>
    rw [hf] at h
    obtain ⟨hle, hnul, hu⟩ := h
    rw [hu]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hba : (⟨((b.data.toList.drop pos).take (nul - pos)).toArray⟩ : ByteArray) = b.extract pos nul := by
      apply ByteArray.ext; apply Array.ext'
      rw [List.toList_toArray, toList_extract_eq]
    rw [hba]
    cases hs : String.fromUTF8? (b.extract pos nul) with
    | none => simp
    | some s => exact ⟨by omega, by simp⟩

private theorem baMatch_bind {α β : Type} {ra : BaRead α} {pa : Parse α}
    {rb : α → BaRead β} {pb : α → Parse β}
    (ha : BaMatch ra pa) (hb : ∀ a, BaMatch (rb a) (pb a)) :
    BaMatch (fun b pos => do let (a, pos) ← ra b pos; rb a b pos)
            (fun bs => do let (a, bs) ← pa bs; pb a bs) := by
  intro b pos hpos
  have h1 := ha b pos hpos
  cases hra : ra b pos with
  | none =>
    rw [hra] at h1
    simp [hra, h1]
  | some p =>
    rcases p with ⟨a, pos'⟩
    rw [hra] at h1
    obtain ⟨hpos', hpa⟩ := h1
    have h2 := hb a b pos' hpos'
    simp only [hra, Option.bind_eq_bind, Option.bind_some, hpa]
    cases hrb : rb a b pos' with
    | none => rw [hrb] at h2; exact h2
    | some q => rw [hrb] at h2; exact h2

private theorem baMatch_pure {α : Type} (a : α) :
    BaMatch (fun _ pos => some (a, pos)) (fun bs => some (a, bs)) :=
  fun _ _ hpos => ⟨hpos, rfl⟩

private theorem baMatch_param : BaMatch baParam getParam :=
  baMatch_bind baMatch_str fun name =>
    baMatch_bind baMatch_str fun value => baMatch_pure (name, value)

private theorem baMatch_value : BaMatch baValue getValue := by
  intro b pos hpos
  unfold baValue getValue
  have hu := baMatch_u32 b pos hpos
  cases h32 : baU32 b pos with
  | none => rw [h32] at hu; simp [hu]
  | some p =>
    rcases p with ⟨n, pos'⟩
    rw [h32] at hu
    obtain ⟨hpos', hgu⟩ := hu
    simp only [Option.bind_eq_bind, Option.bind_some, hgu]
    by_cases hff : n = 0xFFFFFFFF
    · simp only [hff, ↓reduceIte]; exact ⟨hpos', rfl⟩
    · simp only [hff, ↓reduceIte]
      have hlen : (b.data.toList.drop pos').length = b.size - pos' := by
        rw [List.length_drop, Array.length_toList]; rfl
      by_cases hfit : pos' + n ≤ b.size
      · have hle : n ≤ (b.data.toList.drop pos').length := by omega
        simp only [hfit, ↓reduceIte, take, hle, Option.map_some]
        refine ⟨hfit, ?_⟩
        congr 1; congr 1
        · congr 1
          apply ByteArray.ext; apply Array.ext'
          rw [List.toList_toArray, toList_extract_eq, Nat.add_sub_cancel_left]
        · rw [List.drop_drop]
      · have hgt : ¬ n ≤ (b.data.toList.drop pos').length := by omega
        simp [hfit, take, hlen]
        omega

private theorem baMatch_many {α : Type} {r : BaRead α} {p : Parse α} (h : BaMatch r p) :
    ∀ n, BaMatch (baMany r n) (many p n)
  | 0 => baMatch_pure []
  | n + 1 =>
    baMatch_bind h fun a =>
      baMatch_bind (baMatch_many h n) fun as => baMatch_pure (a :: as)

private theorem baMatch_list16 {α : Type} {r : BaRead α} {p : Parse α} (h : BaMatch r p) :
    BaMatch (baList16 r) (getList16 p) :=
  baMatch_bind baMatch_u16 (baMatch_many h)

private theorem baMatch_terminated {α : Type} {r : BaRead α} {p : Parse α} (h : BaMatch r p) :
    ∀ fuel, BaMatch (baTerminated r fuel) (getTerminated p fuel)
  | 0 => fun _ _ _ => rfl
  | fuel + 1 => by
    intro b pos hpos
    unfold baTerminated
    rw [getElem?_ba]
    have hlen : b.data.toList.length = b.size := Array.length_toList
    by_cases hlt : pos < b.size
    · have hl : pos < b.data.toList.length := by omega
      rw [List.getElem?_eq_getElem hl, drop_eq_cons_of_lt hl]
      dsimp only
      by_cases hz : b.data.toList[pos] = 0
      · simp only [hz, ↓reduceIte, getTerminated]
        exact ⟨by omega, trivial⟩
      · simp only [hz, ↓reduceIte, getTerminated]
        rw [← drop_eq_cons_of_lt hl]
        exact baMatch_bind h (fun a => baMatch_bind (baMatch_terminated h fuel) (fun as => baMatch_pure (a :: as))) b pos hpos
    · have hge : b.data.toList.length ≤ pos := by omega
      rw [List.getElem?_eq_none hge, drop_eq_nil_of_ge hge]
      rfl

private theorem baMatch_column : BaMatch Column.baGet Column.get := by
  unfold Column.baGet Column.get
  exact baMatch_bind baMatch_str fun name =>
    baMatch_bind baMatch_u32 fun table =>
    baMatch_bind baMatch_u16 fun position =>
    baMatch_bind baMatch_u32 fun type =>
    baMatch_bind baMatch_u16 fun size =>
    baMatch_bind baMatch_u32 fun modifier =>
    baMatch_bind baMatch_u16 fun format =>
    baMatch_pure ({ name, table, position, type, size, modifier, format } : Column)

private theorem baMatch_field : BaMatch Field.baGet Field.get := by
  unfold Field.baGet Field.get
  exact baMatch_bind baMatch_byte fun code =>
    baMatch_bind baMatch_str fun value =>
    baMatch_pure ({ code, value } : Field)

private theorem baWhole_eq_whole {α : Type} {r : BaRead α} {p : Parse α}
    (h : BaMatch r p) (b : ByteArray) (pos : Nat) (hpos : pos ≤ b.size) :
    baWhole r b pos = whole p (b.data.toList.drop pos) := by
  unfold baWhole whole
  have hm := h b pos hpos
  cases hr : r b pos with
  | none => rw [hr] at hm; simp [hm]
  | some q =>
    rcases q with ⟨a, endPos⟩
    rw [hr] at hm
    obtain ⟨hend, hp⟩ := hm
    rw [hp]
    have hlen : b.data.toList.length = b.size := Array.length_toList
    by_cases heq : endPos = b.size
    · subst heq
      rw [drop_eq_nil_of_ge (by omega)]
      simp
    · have hlt : endPos < b.data.toList.length := by omega
      rw [drop_eq_cons_of_lt hlt]
      simp [heq]

private theorem baWhole_zero {α : Type} {r : BaRead α} {p : Parse α}
    (h : BaMatch r p) (b : ByteArray) :
    baWhole r b 0 = whole p b.data.toList := by
  simpa using baWhole_eq_whole h b 0 (Nat.zero_le _)

private theorem decodeAuthBa_eq (b : ByteArray) :
    Backend.decodeAuthBa b = Backend.decodeAuth b.data.toList := by
  unfold Backend.decodeAuthBa Backend.decodeAuth
  have hu := baMatch_u32 b 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hu
  cases h32 : baU32 b 0 with
  | none => rw [h32] at hu; simp [hu]
  | some q =>
    rcases q with ⟨code, pos⟩
    rw [h32] at hu
    obtain ⟨hpos, hgu⟩ := hu
    rw [hgu]
    have hblen : b.data.toList.length = b.size := Array.length_toList
    have hlen : (b.data.toList.drop pos).length = b.size - pos := by
      rw [List.length_drop, hblen]
    have hextract : b.extract pos b.size = ⟨(b.data.toList.drop pos).toArray⟩ := by
      apply ByteArray.ext; apply Array.ext'
      rw [toList_extract_eq, List.toList_toArray, ← hlen, List.take_length]
    match code with
    | 0 =>
      by_cases heq : pos = b.size
      · subst heq; rw [drop_eq_nil_of_ge (by omega)]; simp
      · have hlt : pos < b.data.toList.length := by omega
        rw [drop_eq_cons_of_lt hlt]; simp [heq]
    | 3 =>
      by_cases heq : pos = b.size
      · subst heq; rw [drop_eq_nil_of_ge (by omega)]; simp
      · have hlt : pos < b.data.toList.length := by omega
        rw [drop_eq_cons_of_lt hlt]; simp [heq]
    | 5 => simp [hlen, hextract]
    | 10 =>
      simp only [getNames, hlen]
      rw [baWhole_eq_whole (baMatch_terminated baMatch_str (b.size - pos)) b pos hpos]
    | 11 => simp [hextract]
    | 12 => simp [hextract]
    | 1 | 2 | 4 | 6 | 7 | 8 | 9 | _ + 13 => rfl

/-- Direct `ByteArray` backend decoding produces the exact same result as `Backend.decodeBody`. -/
theorem Backend.decode_eq_decodeBody (tag : UInt8) (body : ByteArray) :
    Backend.decode tag body = Backend.decodeBody tag body.data.toList := by
  unfold Backend.decode Backend.decodeBody
  have hlen : body.data.toList.length = body.size := Array.length_toList
  by_cases h82 : tag = 82
  · simp [h82, decodeAuthBa_eq]
  simp only [h82, ↓reduceIte]
  by_cases h83 : tag = 83
  · simp [h83, baWhole_zero baMatch_param]
  simp only [h83, ↓reduceIte]
  by_cases h75 : tag = 75
  · simp only [h75, ↓reduceIte]
    congr 1
    exact baWhole_zero (baMatch_bind baMatch_u32 fun pid => baMatch_bind baMatch_u32 fun sec => baMatch_pure (pid, sec)) body
  simp only [h75, ↓reduceIte]
  by_cases h90 : tag = 90
  · simp only [h90, ↓reduceIte]
    cases hl : body.data.toList with
    | nil =>
      have : body.size = 0 := by rw [← hlen, hl]; rfl
      simp [this]
    | cons a rest =>
      cases rest with
      | nil =>
        have hs : body.size = 1 := by rw [← hlen, hl]; rfl
        have h0 : body[0]? = some a := by rw [getElem?_ba, hl]; rfl
        rw [hs, h0]
        rfl
      | cons _ _ =>
        have hs : body.size ≠ 1 := by rw [← hlen, hl]; simp
        simp [hs]
  simp only [h90, ↓reduceIte]
  by_cases h84 : tag = 84
  · simp [h84, baWhole_zero (baMatch_list16 baMatch_column)]
  simp only [h84, ↓reduceIte]
  by_cases h68 : tag = 68
  · simp [h68, baWhole_zero (baMatch_list16 baMatch_value)]
  simp only [h68, ↓reduceIte]
  by_cases h67 : tag = 67
  · simp [h67, baWhole_zero baMatch_str]
  simp only [h67, ↓reduceIte]
  by_cases h69 : tag = 69
  · simp [h69, getFields, hlen, baWhole_zero (baMatch_terminated baMatch_field body.size)]
  simp only [h69, ↓reduceIte]
  by_cases h78 : tag = 78
  · simp [h78, getFields, hlen, baWhole_zero (baMatch_terminated baMatch_field body.size)]
  simp only [h78, ↓reduceIte]
  by_cases h116 : tag = 116
  · simp [h116, baWhole_zero (baMatch_list16 baMatch_u32)]
  simp only [h116, ↓reduceIte]
  by_cases h65 : tag = 65
  · simp only [h65, ↓reduceIte]
    congr 1
    exact baWhole_zero (baMatch_bind baMatch_u32 fun pid => baMatch_bind baMatch_param fun p => baMatch_pure (pid, p)) body
  simp only [h65, ↓reduceIte]
  by_cases h118 : tag = 118
  · simp only [h118, ↓reduceIte]
    congr 1
    exact baWhole_zero (baMatch_bind baMatch_u32 fun m => baMatch_bind baMatch_u32 fun c =>
      baMatch_bind (baMatch_many baMatch_str c) fun u => baMatch_pure (m, u)) body
  simp only [h118, ↓reduceIte]
  cases hl : body.data.toList with
  | nil =>
    have : body.size = 0 := by rw [← hlen, hl]; rfl
    simp [this]
  | cons _ _ =>
    have : body.size ≠ 0 := by rw [← hlen, hl]; simp
    simp [this]

/-! ## Field round-trip laws -/

private theorem Column.inverse : Inverse Column.put Column.get Column.Ok := by
  intro c rest ⟨hname, htable, hpos, htype, hsize, hmod, hformat⟩
  simp only [Column.put, List.append_assoc, Column.get, inverse_str _ _ hname,
    inverse_u32 _ _ htable, inverse_u16 _ _ hpos, inverse_u32 _ _ htype, inverse_u16 _ _ hsize,
    inverse_u32 _ _ hmod, inverse_u16 _ _ hformat, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem Field.inverse : Inverse Field.put Field.get Field.Ok := by
  intro f rest ⟨_, hvalue⟩
  simp only [Field.put, List.cons_append, Field.get, byte, inverse_str _ _ hvalue,
    Option.bind_eq_bind, Option.bind_some]
  rfl

theorem Field.starts : StartsNonzero Field.put Field.Ok := by
  intro f ⟨hcode, _⟩
  exact ⟨f.code, putStr f.value, rfl, hcode⟩

theorem toByteArray_ne_nil {s : String} (h : s ≠ "") : s.toByteArray.data.toList ≠ [] := by
  rw [data_toList_toByteArray]
  match hs : s.toList with
  | [] => exact absurd (String.toList_eq_nil_iff.mp hs) h
  | c :: _ =>
    rw [List.flatMap_cons]
    exact fun hnil => String.utf8EncodeChar_ne_nil (List.append_eq_nil_iff.mp hnil).1

theorem putStr_starts : StartsNonzero putStr Named := by
  intro s ⟨hplain, hne⟩
  have hz := zero_not_mem_toByteArray hplain
  match hbytes : s.toByteArray.data.toList, toByteArray_ne_nil hne with
  | b :: bs, _ =>
    refine ⟨b, bs ++ [0], by simp [putStr, hbytes], ?_⟩
    intro hb
    apply hz
    rw [hbytes, hb]
    simp

theorem param_inverse : Inverse putParam getParam fun p => Plain p.1 ∧ Plain p.2 := by
  intro p rest ⟨h1, h2⟩
  simp only [putParam, List.append_assoc, getParam, inverse_str _ _ h1, inverse_str _ _ h2,
    Option.bind_eq_bind, Option.bind_some]
  rfl

theorem param_starts : StartsNonzero putParam fun p => Named p.1 ∧ Plain p.2 := by
  intro p ⟨h1, _⟩
  obtain ⟨b, bs, henc, hb⟩ := putStr_starts p.1 h1
  exact ⟨b, bs ++ putStr p.2, by simp [putParam, henc], hb⟩

theorem getTerminated_whole {α : Type} {enc : α → List UInt8} {p : Parse α} {ok : α → Prop}
    (law : Inverse enc p ok) (starts : StartsNonzero enc ok) (as : List α) (h : ∀ a ∈ as, ok a) :
    whole (getTerminated p (putTerminated enc as).length) (putTerminated enc as) = some as := by
  have hlen := length_le_flatMap starts as h
  have := getTerminated_append law starts as h [] (putTerminated enc as).length
    (by simp only [putTerminated, List.length_append, List.length_singleton]; omega)
  rw [List.append_nil] at this
  simp [whole, this]

theorem getFields_put (fields : List Field) (h : ∀ f ∈ fields, f.Ok) :
    getFields (putTerminated Field.put fields) = some fields :=
  getTerminated_whole Field.inverse Field.starts fields h

theorem getNames_put (names : List String) (h : ∀ s ∈ names, Named s) :
    getNames (putTerminated putStr names) = some names :=
  getTerminated_whole (ok := Named) (fun s rest hs => inverse_str s rest hs.1) putStr_starts names h

theorem TxStatus.ofByte_byte (s : TxStatus) : TxStatus.ofByte s.byte = some s := by
  cases s <;> rfl

theorem length_putU32 (n : Nat) : (putU32 n).length = 4 := rfl

/-- Every backend message within its bounds is read back from its body. -/
theorem getU32_put (n : Nat) (rest : List UInt8) (h : n < 4294967296) :
    getU32 (putU32 n ++ rest) = some (n, rest) :=
  inverse_u32 _ _ h

theorem whole_putU32 {n : Nat} (h : n < 4294967296) : getU32 (putU32 n) = some (n, []) := by
  rw [← List.append_nil (putU32 n)]
  exact inverse_u32 _ _ h

/-- Every backend message within its bounds is read back from its body. -/
theorem Backend.decodeBody_body (m : Backend) (h : m.Ok) : Backend.decodeBody m.tag m.body = some m := by
  cases m with
  | authOk =>
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      whole_putU32 (show 0 < 4294967296 by decide), ite_true]
  | authCleartext =>
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      whole_putU32 (show 3 < 4294967296 by decide), ite_true]
  | authMd5 salt =>
    have hl : salt.data.toList.length = 4 := by rw [Array.length_toList]; exact h
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      getU32_put 5 _ (by decide), hl, ite_true]
  | authSasl mechanisms =>
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      getU32_put 10 _ (by decide), getNames_put mechanisms h, ite_true, Option.map_some]
  | authSaslContinue data =>
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      getU32_put 11 _ (by decide), ite_true]
  | authSaslFinal data =>
    simp only [Backend.tag, Backend.body, Backend.decodeBody, Backend.decodeAuth,
      getU32_put 12 _ (by decide), ite_true]
  | parameterStatus name value =>
    have := whole_append param_inverse (a := (name, value)) h
    simp only [putParam] at this
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [this]
  | backendKeyData pid secret =>
    obtain ⟨h1, h2⟩ := h
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp only [whole, getU32_put pid _ h1, whole_putU32 h2, Option.bind_eq_bind, Option.bind_some]
    simp
  | readyForQuery status =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [TxStatus.ofByte_byte]
  | parseComplete => rfl
  | bindComplete => rfl
  | closeComplete => rfl
  | noData => rfl
  | portalSuspended => rfl
  | emptyQuery => rfl
  | rowDescription columns =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole_append (inverse_list16 Column.inverse) h]
  | dataRow values =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole_append (inverse_list16 inverse_value) h]
  | commandComplete tag =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole_append inverse_str (show Plain tag from h)]
  | errorResponse fields =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [getFields_put fields h]
  | noticeResponse fields =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [getFields_put fields h]
  | parameterDescription types =>
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole_append (inverse_list16 inverse_u32) h]
  | notificationResponse pid channel payload =>
    obtain ⟨h1, h2⟩ := h
    have hp : getParam (putParam (channel, payload)) = some ((channel, payload), []) := by
      simpa using param_inverse (channel, payload) [] h2
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole, getU32_put pid _ h1, hp]
  | negotiateProtocolVersion minor unrecognized =>
    obtain ⟨h1, h2, h3⟩ := h
    have hm := many_append inverse_str unrecognized h3 []
    rw [List.append_nil] at hm
    simp only [Backend.tag, Backend.body]
    unfold Backend.decodeBody
    simp [whole, List.append_assoc, getU32_put minor _ h1, getU32_put unrecognized.length _ h2, hm]

/-! ## Frames -/

theorem getElem?_frame (pre post : ByteArray) (bytes : List UInt8) (i : Nat) (h : i < bytes.length) :
    (pre ++ (⟨bytes.toArray⟩ ++ post))[pre.size + i]? = some bytes[i] := by
  rw [getElem?_append_front, ByteArray.data_append, Array.toList_append]
  simp [List.getElem?_append_left (show i < bytes.length from h)]

theorem size_mk (bytes : List UInt8) : (⟨bytes.toArray⟩ : ByteArray).size = bytes.length := by
  simp [ByteArray.size]

/-- A frame of type `tag` and body `body`, within `message_max`, is read whole, wherever it
starts and whatever follows it. -/
theorem Frame.read_frame (message_max : Nat) (pre post : ByteArray) (tag : UInt8) (body : List UInt8)
    (hmax : body.length + 4 ≤ message_max) (hbound : body.length + 4 < 4294967296) :
    Frame.read message_max (pre ++ (⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩ ++ post)) pre.size
      = .done tag ⟨body.toArray⟩ (pre.size + (body.length + 5)) := by
  have hlen : (tag :: putU32 (body.length + 4) ++ body).length = body.length + 5 := by
    simp [length_putU32]; omega
  have at_ (i : Nat) (hi : i < body.length + 5) := getElem?_frame pre post
    (tag :: putU32 (body.length + 4) ++ body) i (by omega)
  have h0 : (pre ++ (⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩ ++ post))[pre.size]?
      = some tag := by
    simpa using at_ 0 (by omega)
  have hsize : (pre ++ (⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩ ++ post)).size
      = pre.size + (body.length + 5) + post.size := by
    simp only [ByteArray.size_append, size_mk, hlen]; omega
  have hsplit : pre ++ (⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩ ++ post)
      = (pre ++ ⟨(tag :: putU32 (body.length + 4)).toArray⟩) ++ (⟨body.toArray⟩ ++ post) := by
    apply ByteArray.ext
    apply Array.ext'
    simp [ByteArray.data_append]
  have hextract : (pre ++ (⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩ ++ post)).extract
      (pre.size + 5) (pre.size + 1 + (body.length + 4)) = ⟨body.toArray⟩ := by
    rw [hsplit]
    have := extract_append_front (pre ++ ⟨(tag :: putU32 (body.length + 4)).toArray⟩)
      ⟨body.toArray⟩ post
    simp only [ByteArray.size_append, size_mk, List.length_cons, length_putU32] at this
    rw [show pre.size + 1 + (body.length + 4) = pre.size + (4 + 1) + body.length by omega]
    exact this
  unfold Frame.read
  rw [h0, at_ 1 (by omega), at_ 2 (by omega), at_ 3 (by omega), at_ 4 (by omega)]
  have b1 : (tag :: putU32 (body.length + 4) ++ body)[1]'(by omega)
      = ((body.length + 4) / 16777216 % 256).toUInt8 := rfl
  have b2 : (tag :: putU32 (body.length + 4) ++ body)[2]'(by omega)
      = ((body.length + 4) / 65536 % 256).toUInt8 := rfl
  have b3 : (tag :: putU32 (body.length + 4) ++ body)[3]'(by omega)
      = ((body.length + 4) / 256 % 256).toUInt8 := rfl
  have b4 : (tag :: putU32 (body.length + 4) ++ body)[4]'(by omega)
      = ((body.length + 4) % 256).toUInt8 := rfl
  have hval : (((((body.length + 4) / 16777216 % 256).toUInt8.toNat * 256
      + ((body.length + 4) / 65536 % 256).toUInt8.toNat) * 256
      + ((body.length + 4) / 256 % 256).toUInt8.toNat) * 256
      + ((body.length + 4) % 256).toUInt8.toNat) = body.length + 4 := by
    simp only [toNat_toUInt8]
    omega
  dsimp only
  rw [b1, b2, b3, b4, hval, ite_eq_right (by omega), ite_eq_left (by omega), hextract]
  congr 1
  omega

/-- Every backend message within its bounds, written as `Backend.encode` writes it, is read back
whole: its frame from wherever it starts, whatever follows, and the message from the frame. -/
theorem Backend.read_encode (message_max : Nat) (pre post : ByteArray) (m : Backend) (h : m.Ok)
    (hmax : m.body.length + 4 ≤ message_max) (hbound : message_max < 4294967296) :
    Frame.read message_max (pre ++ (m.encode ++ post)) pre.size
        = .done m.tag ⟨m.body.toArray⟩ (pre.size + m.encode.size)
      ∧ Backend.decode m.tag ⟨m.body.toArray⟩ = some m := by
  refine ⟨?_, ?_⟩
  · rw [Backend.encode, Backend.wire, Frame.read_frame message_max pre post m.tag m.body hmax (by omega)]
    simp [size_mk, length_putU32]
    omega
  · rw [Backend.decode_eq_decodeBody]
    simpa using Backend.decodeBody_body m h

/-- The reader waits for more only while fewer than `message_max` bytes from `pos` are there. -/
theorem Frame.read_more {message_max : Nat} {buffer : ByteArray} {pos : Nat} (hmin : 4 ≤ message_max)
    (h : Frame.read message_max buffer pos = .more) : buffer.size - pos ≤ message_max := by
  by_cases hs : buffer.size ≤ pos + 4
  · omega
  · unfold Frame.read at h
    rw [getElem?_pos buffer pos (by omega), getElem?_pos buffer (pos + 1) (by omega),
      getElem?_pos buffer (pos + 2) (by omega), getElem?_pos buffer (pos + 3) (by omega),
      getElem?_pos buffer (pos + 4) (by omega)] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · omega

/-- A frame read ends after where it starts and within the buffer. -/
theorem Frame.read_done {message_max : Nat} {buffer : ByteArray} {pos : Nat} {tag : UInt8}
    {body : ByteArray} {next : Nat} (h : Frame.read message_max buffer pos = .done tag body next) :
    pos < next ∧ next ≤ buffer.size ∧ body.size + 4 ≤ message_max := by
  unfold Frame.read at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · injection h with _ hbody hnext
        subst hbody hnext
        rw [ByteArray.size_extract]
        omega
      · cases h
  · cases h

/-! ## The frontend -/

theorem Frontend.decode_frame (e : Frontend.Expect) (he : e ≠ .startup) (tag : UInt8)
    (body : List UInt8) (hb : body.length + 4 < 4294967296) :
    Frontend.decode e ⟨(tag :: putU32 (body.length + 4) ++ body).toArray⟩
      = Frontend.decodeBody e tag body := by
  cases e with
  | startup => exact absurd rfl he
  | _ => simp [Frontend.decode, getU32_put _ _ hb]

theorem mk_toList (data : ByteArray) : (⟨data.data.toList.toArray⟩ : ByteArray) = data := by
  simp

theorem param_inverse' : Inverse putParam getParam fun p => Named p.1 ∧ Plain p.2 :=
  fun p rest h => param_inverse p rest ⟨h.1.1, h.2⟩

/-- Every frontend message within its bounds is read back by a server that expects it. -/
theorem Frontend.decode_encode (m : Frontend) (h : m.Ok) (hbound : m.body.length + 4 < 4294967296) :
    Frontend.decode m.expect m.encode = some m := by
  rw [Frontend.encode_eq_wire]
  cases m with
  | startup params =>
    have hbody : (Frontend.startup params).body = putU32 protocol30 ++ putTerminated putParam params := rfl
    have hp := getTerminated_whole param_inverse' param_starts params h
    simp only [Frontend.decode, Frontend.wire, Frontend.expect,
      Frontend.decodeStartup, getU32_put _ _ hbound, ↓reduceIte]
    rw [hbody, getU32_put _ _ (show protocol30 < 4294967296 by decide)]
    simp [hp]
  | password p =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole_append inverse_str (show Plain p from h)]
  | saslInitial mechanism data =>
    obtain ⟨h1, h2⟩ := h
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    have hlen : data.data.toList.length = data.size := Array.length_toList
    simp only [Frontend.decodeBody, Frontend.tag, Frontend.body, ite_true, whole, List.append_assoc,
      inverse_str _ _ h1, Option.bind_eq_bind, Option.bind_some,
      getU32_put _ _ (show data.size < 4294967296 by omega)]
    have ht : take data.data.toList.length data.data.toList = some (data.data.toList, []) := by
      simpa using take_append data.data.toList []
    rw [← hlen, ht]
    simp
  | saslResponse data =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body]
  | query sql =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole_append inverse_str (show Plain sql from h)]
  | parse statement sql types =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    have := inverse_list16 inverse_u32 types [] h3
    rw [List.append_nil] at this
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole, inverse_str _ _ h1,
      inverse_str _ _ h2, this]
  | bind portal statement formats params results =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    have := inverse_list16 inverse_u16 results [] h5
    rw [List.append_nil] at this
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole, inverse_str _ _ h1,
      inverse_str _ _ h2, inverse_list16 inverse_u16 _ _ h3, inverse_list16 inverse_value _ _ h4, this]
  | describe portal name =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    cases portal <;>
      simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole_append inverse_str (show Plain name from h)]
  | close portal name =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    cases portal <;>
      simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole_append inverse_str (show Plain name from h)]
  | execute portal rows =>
    obtain ⟨h1, h2⟩ := h
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body, whole, inverse_str _ _ h1, whole_putU32 h2]
  | sync =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body]
  | terminate =>
    simp only [Frontend.expect, Frontend.wire]
    rw [Frontend.decode_frame _ (by decide) _ _ hbound]
    simp [Frontend.decodeBody, Frontend.tag, Frontend.body]

end Lanes.Postgres
