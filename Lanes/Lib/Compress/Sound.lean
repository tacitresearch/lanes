/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Compress.Gzip

/-!
What the decoders are proved to do. What `inflate`, `Gzip.decompress` and `Zlib.decompress`
return is at most `max` bytes, by the bounds inside the loops (`Inflate.size_le`,
`Gzip.size_le`, `Zlib.size_le`), and a literal at the bound is refused
(`Inflate.symbols_refuses_literal`). What `Deflate.stored` writes, `Inflate` reads back as the
data, ending where the stream ends, whatever follows it (`Inflate.inflateFrom_stored`).
-/

@[expose] public section

namespace Lanes.Inflate

open Deflate (storedHeader storedFrom)

theorem bitAt_byte {data : ByteArray} {k i : Nat} (hlt : k < data.size) (hi : i < 8) :
    bitAt data (k * 8 + i) = (data[k].toNat >>> i) &&& 1 := by
  have hk : (k * 8 + i) >>> 3 = k := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hm : (k * 8 + i) &&& 7 = i := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp [bitAt, hk, hm, hlt]

theorem bits_flag {data : ByteArray} {k : Nat} (hlt : k < data.size) (last : Bool)
    (h : data[k] = if last then 1 else 0) :
    bits data (k * 8) 1 = .ok (if last then 1 else 0, k * 8 + 1)
      ∧ bits data (k * 8 + 1) 2 = .ok (0, k * 8 + 3) := by
  have h0 := bitAt_byte hlt (i := 0) (by omega)
  have h1 := bitAt_byte hlt (i := 1) (by omega)
  have h2 := bitAt_byte hlt (i := 2) (by omega)
  rw [h] at h0 h1 h2
  constructor
  · have : k * 8 + 1 ≤ data.size * 8 := by omega
    simp only [bits, this, ↓reduceIte]
    rw [bits.go, bits.go]
    cases last <;> simp_all
  · have : k * 8 + 1 + 2 ≤ data.size * 8 := by omega
    simp only [bits, this, ↓reduceIte]
    rw [bits.go, bits.go, bits.go]
    cases last <;> simp_all

theorem le16 {n : Nat} (h : n < 65536) : n % 256 ||| ((n >>> 8) % 256) <<< 8 = n := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  omega

theorem extract_mid (a m r : ByteArray) :
    (a ++ m ++ r).extract a.size (a.size + m.size) = m := by
  rw [ByteArray.append_assoc]
  have := ByteArray.extract_append_size_add (a := a) (b := m ++ r) (i := 0) (j := m.size)
  rw [Nat.add_zero] at this
  rw [this, ByteArray.extract_append_eq_left rfl]

theorem stored_block {max : Nat} {data : ByteArray} {k len : Nat} {last : Bool}
    {out : ByteArray} (hlen : len ≤ 65535) (hsize : k + 5 + len ≤ data.size)
    (hhead : data.extract k (k + 5) = storedHeader last len) (hmax : out.size + len ≤ max) :
    stored max data (k * 8 + 3) out =
      .ok (out ++ data.extract (k + 5) (k + 5 + len), (k + 5 + len) * 8) := by
  have hs : (storedHeader last len).size = 5 := rfl
  have byte (j : Nat) (hj : j < 5) : data[k + j]! = (storedHeader last len)[j]'(by omega) := by
    have h1 : j < (data.extract k (k + 5)).size := by rw [ByteArray.size_extract]; omega
    rw [getElem!_pos data (k + j) (by omega), ← ByteArray.getElem_extract (h := h1)]
    simp [hhead]
  have b1 := byte 1 (by omega)
  have b2 := byte 2 (by omega)
  have b3 := byte 3 (by omega)
  have b4 := byte 4 (by omega)
  simp [storedHeader, ByteArray.getElem_eq_getElem_data] at b1 b2 b3 b4
  have e1 : data[k + 1]!.toNat ||| data[k + 2]!.toNat <<< 8 = len := by
    rw [b1, b2]; simpa using le16 (n := len) (by omega)
  have e2 : data[k + 3]!.toNat ||| data[k + 4]!.toNat <<< 8 = 65535 - len := by
    rw [b3, b4]; simpa using le16 (n := 65535 - len) (by omega)
  have hbyte : (k * 8 + 3 + 7) / 8 = k + 1 := by omega
  have h1 : ¬ k + 5 > data.size := by omega
  have h2 : ¬ k + 5 + len > data.size := by omega
  have h3 : ¬ out.size + len > max := by omega
  have h4 : len + (65535 - len) = 65535 := by omega
  simp [stored, hbyte, e1, e2, h1, h2, h3, h4, pure, Except.pure]

theorem blocks_stored {max : Nat} {data : ByteArray} {all fuel k len : Nat} {last : Bool}
    {out : ByteArray} (hlen : len ≤ 65535) (hsize : k + 5 + len ≤ data.size)
    (hhead : data.extract k (k + 5) = storedHeader last len) (hmax : out.size + len ≤ max) :
    blocks max data all (fuel + 1) (k * 8) out =
      if last then .ok (out ++ data.extract (k + 5) (k + 5 + len), (k + 5 + len) * 8)
      else blocks max data all fuel ((k + 5 + len) * 8)
        (out ++ data.extract (k + 5) (k + 5 + len)) := by
  have b0 : data[k] = if last then 1 else 0 := by
    have h1 : 0 < (data.extract k (k + 5)).size := by rw [ByteArray.size_extract]; omega
    have := (ByteArray.getElem_extract (h := h1)).symm
    simpa [hhead, storedHeader, ByteArray.getElem_eq_getElem_data] using this
  obtain ⟨f1, f2⟩ := bits_flag (by omega) last b0
  rw [blocks]
  simp only [f1, f2, stored_block hlen hsize hhead hmax, bind, Except.bind]
  cases last <;> simp [pure, Except.pure]

theorem blocks_stored_append {max : Nat} {whole : ByteArray} (a chunk r : ByteArray)
    {all fuel : Nat} (last : Bool) {out : ByteArray}
    (hw : whole = a ++ storedHeader last chunk.size ++ chunk ++ r) (hlen : chunk.size ≤ 65535)
    (hmax : out.size + chunk.size ≤ max) :
    blocks max whole all (fuel + 1) (a.size * 8) out =
      if last then .ok (out ++ chunk, (a ++ storedHeader last chunk.size ++ chunk).size * 8)
      else blocks max whole all fuel
        ((a ++ storedHeader last chunk.size ++ chunk).size * 8) (out ++ chunk) := by
  subst hw
  have hs : (storedHeader last chunk.size).size = 5 := rfl
  have hhead : (a ++ storedHeader last chunk.size ++ chunk ++ r).extract a.size (a.size + 5) =
      storedHeader last chunk.size := by
    rw [ByteArray.append_assoc (c := r), ← hs, extract_mid]
  have hchunk : (a ++ storedHeader last chunk.size ++ chunk ++ r).extract (a.size + 5)
      (a.size + 5 + chunk.size) = chunk := by
    have := extract_mid (a ++ storedHeader last chunk.size) chunk r
    rwa [ByteArray.size_append, hs] at this
  have := blocks_stored (max := max) (all := all) (fuel := fuel) (out := out) hlen
    (by simp only [ByteArray.size_append, hs]; omega) hhead hmax
  rw [hchunk] at this
  simpa only [ByteArray.size_append, hs] using this

theorem storedFrom_step (data : ByteArray) (start : Nat) (out : ByteArray) :
    storedFrom data start out =
      if start + min 65535 (data.size - start) < data.size then
        storedFrom data (start + min 65535 (data.size - start))
          (out ++ storedHeader false (min 65535 (data.size - start))
            ++ data.extract start (start + min 65535 (data.size - start)))
      else out ++ storedHeader true (min 65535 (data.size - start))
        ++ data.extract start (start + min 65535 (data.size - start)) := by
  rw [storedFrom]

theorem storedFrom_append (data : ByteArray) : ∀ (n start : Nat) (out : ByteArray),
    data.size - start = n → storedFrom data start out = out ++ storedFrom data start .empty := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro start out hn
    rw [storedFrom_step data start out, storedFrom_step data start .empty]
    split
    · rw [ih _ (by omega) _ _ rfl, ih _ (by omega) _ (.empty ++ _ ++ _) rfl]
      simp [ByteArray.append_assoc]
    · simp [ByteArray.append_assoc]

theorem size_storedFrom (data : ByteArray) : ∀ (n start : Nat), data.size - start = n →
    data.size - start < (storedFrom data start .empty).size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro start hn
    have hs (last : Bool) (len : Nat) : (storedHeader last len).size = 5 := rfl
    rw [storedFrom_step data start .empty]
    split
    · have := ih _ (by omega) (start + min 65535 (data.size - start)) rfl
      rw [storedFrom_append data _ _ _ rfl]
      simp only [ByteArray.size_append, ByteArray.size_extract, hs]
      omega
    · simp only [ByteArray.size_append, ByteArray.size_extract, hs]
      omega

theorem blocks_storedFrom {max : Nat} {data : ByteArray} {all : Nat} : ∀ (n start : Nat),
    data.size - start = n → start ≤ data.size → ∀ (a b acc : ByteArray) (fuel : Nat), n < fuel →
    acc.size + n ≤ max →
    blocks max (a ++ storedFrom data start .empty ++ b) all fuel (a.size * 8) acc =
      .ok (acc ++ data.extract start data.size,
        (a.size + (storedFrom data start .empty).size) * 8) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro start hn hstart a b acc fuel hfuel hmax
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsize : (data.extract start (start + min 65535 (data.size - start))).size =
        min 65535 (data.size - start) := by rw [ByteArray.size_extract]; omega
    have hcat := (ByteArray.extract_eq_extract_append_extract (a := data) (i := start)
      (k := data.size) (start + min 65535 (data.size - start)) (by omega) (by omega)).symm
    rw [storedFrom_step data start .empty]
    generalize hl : min 65535 (data.size - start) = len at *
    generalize hc : data.extract start (start + len) = chunk at *
    subst hsize
    split
    · rename_i hmore
      generalize hrest : storedFrom data (start + chunk.size) .empty = more at *
      rw [storedFrom_append data _ _ _ rfl, hrest, ByteArray.empty_append,
        blocks_stored_append a chunk (more ++ b) false (by simp only [ByteArray.append_assoc])
          (by omega) (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show a ++ (storedHeader false chunk.size ++ chunk ++ more) ++ b =
          a ++ storedHeader false chunk.size ++ chunk ++ more ++ b by
            simp only [ByteArray.append_assoc], ← hrest,
        ih _ (by omega) _ rfl (by omega) _ b _ fuel (by omega)
          (by rw [ByteArray.size_append]; omega),
        ByteArray.append_assoc (a := acc), hcat]
      simp only [ByteArray.size_append]
      congr 2; omega
    · rename_i hlast
      rw [show start + chunk.size = data.size by omega,
        show data.extract data.size data.size = .empty by simp] at hcat
      rw [ByteArray.empty_append, blocks_stored_append a chunk b true
        (by simp only [ByteArray.append_assoc]) (by omega) (by omega)]
      simp only [↓reduceIte, ByteArray.size_append, ← hcat, ByteArray.append_empty]
      congr 2; omega

/-- A stored stream reads back as its data and ends where it ends, whatever is around it. -/
theorem inflateFrom_stored {max : Nat} (pre data rest : ByteArray) (h : data.size ≤ max) :
    inflateFrom max (pre ++ Deflate.stored data ++ rest) pre.size =
      .ok (data, pre.size + (Deflate.stored data).size) := by
  have hsize := size_storedFrom data data.size 0 rfl
  have := blocks_storedFrom (max := max) (data := data)
    (all := (pre ++ Deflate.stored data ++ rest).size * 8 + 1) data.size 0 rfl (Nat.zero_le _)
    pre rest .empty ((pre ++ Deflate.stored data ++ rest).size * 8 + 1)
    (by simp only [ByteArray.size_append, Deflate.stored]; omega) (by simpa using h)
  simp only [Deflate.stored] at this ⊢
  simp only [inflateFrom, this, bind, Except.bind]
  have hall : data.extract 0 data.size = data := by simp
  simp only [ByteArray.empty_append, hall, pure, Except.pure]
  congr 2; omega

theorem size_copy (dist : Nat) : ∀ (n : Nat) (out : ByteArray),
    (copy out dist n).size = out.size + n := by
  intro n
  induction n with
  | zero => intro out; rfl
  | succ n ih => intro out; rw [copy, ih, ByteArray.size_push]; omega

theorem symbols_size_le {max : Nat} {data : ByteArray} {lit dist : Code} : ∀ (fuel pos : Nat)
    (out out' : ByteArray) (p : Nat), out.size ≤ max →
    symbols max data lit dist fuel pos out = .ok (out', p) → out'.size ≤ max := by
  intro fuel
  induction fuel with
  | zero => intro pos out out' p _ h; cases h
  | succ fuel ih =>
    intro pos out out' p hle h
    rw [symbols] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals try cases h
    · exact ih _ _ _ _ (by rw [ByteArray.size_push]; omega) h
    · exact hle
    · exact ih _ _ _ _ (by rw [size_copy]; omega) h

theorem stored_size_le {max : Nat} {data : ByteArray} {pos : Nat} {out out' : ByteArray}
    {p : Nat} (h : stored max data pos out = .ok (out', p)) : out'.size ≤ max := by
  simp only [stored, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals try contradiction
  rw [ByteArray.size_append, ByteArray.size_extract]
  omega

theorem blocks_size_le {max : Nat} {data : ByteArray} {all : Nat} : ∀ (fuel pos : Nat)
    (out out' : ByteArray) (p : Nat), out.size ≤ max →
    blocks max data all fuel pos out = .ok (out', p) → out'.size ≤ max := by
  intro fuel
  induction fuel with
  | zero => intro pos out out' p _ h; cases h
  | succ fuel ih =>
    intro pos out out' p hle h
    rw [blocks] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals try cases h
    all_goals
      first
      | exact stored_size_le (by assumption)
      | exact symbols_size_le _ _ _ _ _ hle (by assumption)
      | exact ih _ _ _ _ (stored_size_le (by assumption)) h
      | exact ih _ _ _ _ (symbols_size_le _ _ _ _ _ hle (by assumption)) h
      | contradiction

theorem inflateFrom_size_le {max : Nat} {data : ByteArray} {start : Nat} {out : ByteArray}
    {p : Nat} (h : inflateFrom max data start = .ok (out, p)) : out.size ≤ max := by
  simp only [inflateFrom, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v heq
    cases h
    exact blocks_size_le _ _ _ _ _ (Nat.zero_le _) heq

/-- What `inflate` returns has at most `max` bytes. -/
theorem size_le {max : Nat} {data out : ByteArray} (h : inflate max data = .ok out) :
    out.size ≤ max := by
  unfold inflate at h
  cases hr : inflateFrom max data with
  | error e => rw [hr] at h; cases h
  | ok v => rw [hr] at h; cases h; exact inflateFrom_size_le hr

/-- A literal that would be the byte past `max` is refused, and not added. -/
theorem symbols_refuses_literal {max : Nat} {data : ByteArray} {lit dist : Code}
    {fuel pos s p : Nat} {out : ByteArray} (hs : lit.decode data pos = .ok (s, p))
    (hlit : s < 256) (hfull : max ≤ out.size) :
    symbols max data lit dist (fuel + 1) pos out = .error .tooLarge := by
  have : ¬ out.size < max := by omega
  simp [symbols, hs, hlit, this, bind, Except.bind]

end Lanes.Inflate

namespace Lanes

theorem Gzip.members_size_le {max : Nat} {data : ByteArray} : ∀ (fuel i : Nat)
    (out out' : ByteArray), out.size ≤ max → Gzip.members max data fuel i out = .ok out' →
    out'.size ≤ max := by
  intro fuel
  induction fuel with
  | zero => intro i out out' _ h; cases h
  | succ fuel ih =>
    intro i out out' hle h
    simp only [Gzip.members, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure] at h
    repeat' split at h
    all_goals try cases h
    all_goals try contradiction
    all_goals
      have hb := Inflate.inflateFrom_size_le (by assumption)
      first
      | (rw [ByteArray.size_append]; omega)
      | exact ih _ _ _ (by rw [ByteArray.size_append]; omega) h

/-- What `Gzip.decompress` returns has at most `max` bytes, over all its members. -/
theorem Gzip.size_le {max : Nat} {data out : ByteArray} (h : Gzip.decompress max data = .ok out) :
    out.size ≤ max :=
  Gzip.members_size_le _ _ _ _ (Nat.zero_le _) h

/-- What `Zlib.decompress` returns has at most `max` bytes. -/
theorem Zlib.size_le {max : Nat} {data out : ByteArray} (h : Zlib.decompress max data = .ok out) :
    out.size ≤ max := by
  simp only [Zlib.decompress, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals try contradiction
  all_goals exact Inflate.inflateFrom_size_le (by assumption)

end Lanes
