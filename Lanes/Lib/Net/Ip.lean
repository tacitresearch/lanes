/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Net.Addr
public import Lanes.Lib.Encoding.Digits

/-!
IP addresses and prefixes as Go's `net/netip` reads and writes them: IPv4 in dotted decimal with
no leading zeros, IPv6 in the text forms of RFC 4291 §2.2 (hex groups of one to four digits in
either case, one `::`, an IPv4 address in place of the last two groups), CIDR prefixes
(RFC 4632), and which addresses are the host's own (`Addr.isLoopback`). Zones (`fe80::1%eth0`)
are refused.

`print` writes RFC 5952: lowercase, no leading zeros (`Digits.head_toChars`), `::` for the
leftmost longest run of two or more zero groups (`longestZeroRun_some`, `longestZeroRun_none`),
and an IPv4-mapped address as `::ffff:a.b.c.d` (§5). `parse (print a) = some a`.
-/

@[expose] public section

namespace Lanes.Ip

private theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self,
      mapM_some fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

private theorem mem_intercalate {α : Type} {sep : List α} {ls : List (List α)} {x : α}
    (h : x ∈ sep.intercalate ls) : x ∈ sep ∨ ∃ l ∈ ls, x ∈ l := by
  match ls with
  | [] => cases h
  | [l] => exact .inr ⟨l, by simp, by simpa using h⟩
  | l :: l' :: rest =>
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inr ⟨l, by simp, h⟩
    · exact .inl h
    · rcases mem_intercalate h with h | ⟨m, hm, hx⟩
      · exact .inl h
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hx⟩

private theorem mem_intercalate_of_two_le {α : Type} {sep : List α} {ls : List (List α)} {x : α}
    (hx : x ∈ sep) (h : 2 ≤ ls.length) : x ∈ sep.intercalate ls := by
  match ls, h with
  | _ :: _ :: _, _ => rw [List.intercalate_cons_cons]; simp [hx]

open Digits

inductive Addr where
  | v4 (n : Fin (2 ^ 32))
  | v6 (n : Fin (2 ^ 128))
  deriving DecidableEq, Repr

instance : Hashable Addr where
  hash
    | .v4 n => mixHash 4 (hash n.val)
    | .v6 n => mixHash 6 (hash n.val)

def Addr.localhost : Addr := .v4 ⟨0x7f000001, by decide⟩

private def octet? (cs : List Char) : Option Nat :=
  if cs = [] ∨ 3 < cs.length ∨ (cs.head? = some '0' ∧ 1 < cs.length) then none
  else (ofChars? 10 cs).filter (· < 256)

@[no_expose] def parse4 (cs : List Char) : Option (Fin (2 ^ 32)) := do
  let fields := cs.splitOn '.'
  if fields.length ≠ 4 then none
  let n := join 256 (← fields.mapM octet?)
  if h : n < 2 ^ 32 then some ⟨n, h⟩ else none

def print4 (n : Nat) : List Char := ['.'].intercalate ((split 256 4 n).map (toChars 10))

private def hexGroup? (cs : List Char) : Option Nat :=
  if cs = [] ∨ 4 < cs.length then none else ofChars? 16 cs

/-- Hex groups, the last of which may be an IPv4 address standing for two. -/
private def groups? : List (List Char) → Option (List Nat)
  | [] => some []
  | [f] =>
    if '.' ∈ f then (parse4 f).map fun x => [x.val / 65536, x.val % 65536]
    else (hexGroup? f).map ([·])
  | f :: g :: rest => do return (← hexGroup? f) :: (← groups? (g :: rest))

/-- The groups around a `::`, which stands for at least one zero group. -/
private def expand (l r : List Nat) : Option (List Nat) :=
  if l.length + r.length ≤ 7 then some (l ++ List.replicate (8 - l.length - r.length) 0 ++ r)
  else none

/-- The fields between colons: an empty one is where `::` was, two of them at either end. -/
private def fields? (fs : List (List Char)) : Option (List Nat) :=
  match fs.splitOn [] with
  | [all] => do
    let g ← groups? all
    if g.length = 8 then some g else none
  | [l, r] => if l ≠ [] ∧ r ≠ [] then do expand (← l.mapM hexGroup?) (← groups? r) else none
  | [[], [], r] => if r ≠ [] then do expand [] (← groups? r) else none
  | [l, [], []] => if l ≠ [] then do expand (← l.mapM hexGroup?) [] else none
  | [[], [], [], []] => expand [] []
  | _ => none

@[no_expose] def parse6 (cs : List Char) : Option (Fin (2 ^ 128)) := do
  let n := join 65536 (← fields? (cs.splitOn ':'))
  if h : n < 2 ^ 128 then some ⟨n, h⟩ else none

def parse (s : String) : Option Addr :=
  if ':' ∈ s.toList then (parse6 s.toList).map .v6 else (parse4 s.toList).map .v4

/-- The number of zero groups from the start of `g`. -/
private def zeroRun : List Nat → Nat
  | 0 :: rest => zeroRun rest + 1
  | _ => 0

@[no_expose] def runAt (g : List Nat) (i : Nat) : Nat := zeroRun (g.drop i)

/-- Where the longest run of two or more zero groups starts and how long it is; the leftmost
of the longest (RFC 5952 §4.2). -/
def longestZeroRun (g : List Nat) : Option (Nat × Nat) :=
  (List.range g.length).foldl (init := none) fun best i =>
    if 2 ≤ runAt g i ∧ best.all (·.2 < runAt g i) then some (i, runAt g i) else best

private def withEllipsis : List (List Char) → List (List Char) → List (List Char)
  | [], [] => [[], [], []]
  | [], r => [] :: [] :: r
  | l, [] => l ++ [[], []]
  | l, r => l ++ [] :: r

private def hexFields (g : List Nat) : List (List Char) := g.map (toChars 16)

@[no_expose] def fields (g : List Nat) : List (List Char) :=
  match longestZeroRun g with
  | none => hexFields g
  | some (i, n) => withEllipsis (hexFields (g.take i)) (hexFields (g.drop (i + n)))

private def mappedPrefix : List Nat := [0, 0, 0, 0, 0, 0xffff]

@[no_expose] def print6 (n : Nat) : List Char :=
  if (split 65536 8 n).take 6 = mappedPrefix then
    [':', ':', 'f', 'f', 'f', 'f', ':'] ++ print4 (n % 2 ^ 32)
  else [':'].intercalate (fields (split 65536 8 n))

def print : Addr → String
  | .v4 n => String.ofList (print4 n.val)
  | .v6 n => String.ofList (print6 n.val)

/-! ### The run `::` stands for -/

private theorem zeroRun_spec (l : List Nat) :
    l = List.replicate (zeroRun l) 0 ++ l.drop (zeroRun l) := by
  match l with
  | [] => rfl
  | 0 :: rest =>
    simp only [zeroRun, List.replicate_succ, List.cons_append, List.drop_succ_cons]
    exact congrArg _ (zeroRun_spec rest)
  | (_ + 1) :: _ => rfl

private theorem zeroRun_le (l : List Nat) : zeroRun l ≤ l.length := by
  match l with
  | [] => exact Nat.le_refl _
  | 0 :: rest => simpa [zeroRun] using zeroRun_le rest
  | (_ + 1) :: _ => exact Nat.zero_le _

theorem runAt_spec (g : List Nat) (i : Nat) :
    g = g.take i ++ List.replicate (runAt g i) 0 ++ g.drop (i + runAt g i) := by
  conv => lhs; rw [← List.take_append_drop i g, zeroRun_spec (g.drop i)]
  simp [runAt, List.drop_drop, List.append_assoc]

theorem runAt_le (g : List Nat) (i : Nat) : i + runAt g i ≤ g.length ∨ runAt g i = 0 := by
  have := zeroRun_le (g.drop i)
  simp only [List.length_drop] at this
  unfold runAt; omega

/-- What `longestZeroRun` has found after looking at the first `k` positions. -/
def Found (g : List Nat) (k : Nat) : Option (Nat × Nat) → Prop
  | none => ∀ j < k, runAt g j < 2
  | some (i, n) => i < k ∧ runAt g i = n ∧ 2 ≤ n ∧ (∀ j < k, runAt g j ≤ n) ∧ ∀ j < i, runAt g j < n

theorem found_step {g : List Nat} {k : Nat} {best : Option (Nat × Nat)} (ih : Found g k best) :
    Found g (k + 1)
      (if 2 ≤ runAt g k ∧ best.all (·.2 < runAt g k) then some (k, runAt g k) else best) := by
  have last : ∀ j, j < k + 1 → j < k ∨ j = k := fun j hj => by omega
  cases best with
  | none =>
    simp only [Option.all_none, and_true]
    split
    · rename_i h
      refine ⟨by omega, rfl, h, fun j hj => ?_, fun j hj => ?_⟩
      · rcases last j hj with hj | rfl
        · have := ih j hj; omega
        · exact Nat.le_refl _
      · have := ih j hj; omega
    · rename_i h
      intro j hj
      rcases last j hj with hj | rfl
      · exact ih j hj
      · omega
  | some p =>
    obtain ⟨i, n⟩ := p
    obtain ⟨hik, hi, hn, hmax, hleft⟩ := ih
    simp only [Option.all_some, decide_eq_true_eq]
    split
    · rename_i h
      refine ⟨by omega, rfl, h.1, fun j hj => ?_, fun j hj => ?_⟩
      · rcases last j hj with hj | rfl
        · have := hmax j hj; omega
        · exact Nat.le_refl _
      · have := hmax j hj; omega
    · rename_i h
      refine ⟨by omega, hi, hn, fun j hj => ?_, hleft⟩
      rcases last j hj with hj | rfl
      · exact hmax j hj
      · by_cases h2 : 2 ≤ runAt g j
        · have : ¬ n < runAt g j := fun hlt => h ⟨h2, hlt⟩
          omega
        · omega

theorem found_range (g : List Nat) (k : Nat) :
    Found g k ((List.range k).foldl (init := none) fun best i =>
      if 2 ≤ runAt g i ∧ best.all (·.2 < runAt g i) then some (i, runAt g i) else best) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact found_step ih

theorem runAt_of_length_le {g : List Nat} {j : Nat} (h : g.length ≤ j) : runAt g j = 0 := by
  simp [runAt, List.drop_eq_nil_of_le h, zeroRun]

/-- RFC 5952 §4.2.2 and §4.2.3: the run chosen is a longest one, of two groups at least, and no
run as long starts before it. -/
theorem longestZeroRun_some {g : List Nat} {i n : Nat} (h : longestZeroRun g = some (i, n)) :
    runAt g i = n ∧ 2 ≤ n ∧ (∀ j, runAt g j ≤ n) ∧ ∀ j < i, runAt g j < n := by
  have := found_range g g.length
  rw [← longestZeroRun, h] at this
  obtain ⟨_, hi, hn, hmax, hleft⟩ := this
  refine ⟨hi, hn, fun j => ?_, hleft⟩
  by_cases hj : j < g.length
  · exact hmax j hj
  · rw [runAt_of_length_le (by omega)]; omega

/-- RFC 5952 §4.2.2: a single zero group is not shortened to `::`. -/
theorem longestZeroRun_none {g : List Nat} (h : longestZeroRun g = none) : ∀ j, runAt g j < 2 := by
  have := found_range g g.length
  rw [← longestZeroRun, h] at this
  intro j
  by_cases hj : j < g.length
  · exact this j hj
  · rw [runAt_of_length_le (by omega)]; omega

/-! ### Reading back what `print` writes -/

theorem mem_lower_ne {c : Char} (h : c ∈ lower) : c ≠ ':' ∧ c ≠ '.' ∧ c ≠ '/' := by
  revert c h; decide

private theorem octet?_toChars {d : Nat} (hd : d < 256) : octet? (toChars 10 d) = some d := by
  have hne := toChars_ne_nil 10 d
  have hlen := length_toChars_le (b := 10) (k := 3) (by omega) (by omega)
    (show d < 10 ^ 3 by omega)
  unfold octet?
  rw [ite_eq_right]
  · simp [ofChars?_toChars (b := 10) (by omega) (by omega), hd]
  · rintro (h | h | ⟨h0, h1⟩)
    · exact hne h
    · omega
    · have := head_toChars (b := 10) (by omega) (by omega) h0
      subst this
      simp [toChars, digits] at h1

theorem parse4_print4 (x : Fin (2 ^ 32)) : parse4 (print4 x.val) = some x := by
  have hfields : (print4 x.val).splitOn '.' = (split 256 4 x.val).map (toChars 10) := by
    apply List.splitOn_intercalate
    · intro l hl hdot
      simp only [List.mem_map] at hl
      obtain ⟨d, _, rfl⟩ := hl
      exact (mem_lower_ne (mem_toChars (by omega) (by omega) hdot)).2.1 rfl
    · simp [length_split, ← List.length_eq_zero_iff]
  have hoct : ((split 256 4 x.val).map (toChars 10)).mapM octet? = some (split 256 4 x.val) := by
    rw [List.mapM_map]
    have := mapM_some (l := split 256 4 x.val) (f := octet? ∘ toChars 10) (g := id)
      fun d hd => octet?_toChars (lt_of_mem_split (by omega) hd)
    simpa using this
  have hj : join 256 (split 256 4 x.val) = x.val := by
    rw [join_split]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  simp only [parse4, hfields, List.length_map, length_split, hoct]
  simp only [ne_eq, not_true_eq_false, ite_false, Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left (by rw [hj]; exact x.isLt)]
  exact congrArg some (Fin.ext hj)

theorem not_colon_print4 (n : Nat) : ':' ∉ print4 n := by
  intro h
  rcases mem_intercalate h with h | ⟨l, hl, hc⟩
  · simp at h
  · simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    exact (mem_lower_ne (mem_toChars (by omega) (by omega) hc)).1 rfl

theorem dot_print4 (n : Nat) : '.' ∈ print4 n :=
  mem_intercalate_of_two_le (by simp) (by simp [length_split])

private theorem hexGroup?_toChars {d : Nat} (hd : d < 65536) : hexGroup? (toChars 16 d) = some d := by
  have hlen := length_toChars_le (b := 16) (k := 4) (by omega) (by omega) (show d < 16 ^ 4 by omega)
  unfold hexGroup?
  rw [ite_eq_right fun h => h.elim (toChars_ne_nil 16 d) (by omega)]
  exact ofChars?_toChars (by omega) (by omega) d

theorem not_dot_toChars (d : Nat) : '.' ∉ toChars 16 d :=
  fun h => (mem_lower_ne (mem_toChars (by omega) (by omega) h)).2.1 rfl

private theorem groups?_hexFields {g : List Nat} (h : ∀ d ∈ g, d < 65536) : groups? (hexFields g) = some g := by
  match g with
  | [] => rfl
  | [d] => simp [hexFields, groups?, not_dot_toChars, hexGroup?_toChars (h d (by simp))]
  | d :: e :: rest =>
    have ih := groups?_hexFields (g := e :: rest) fun x hx => h x (by simp [hx])
    simp only [hexFields, List.map_cons] at ih ⊢
    simp [groups?, ih, hexGroup?_toChars (h d (by simp))]

private theorem mapM_hexFields {g : List Nat} (h : ∀ d ∈ g, d < 65536) :
    (hexFields g).mapM hexGroup? = some g := by
  rw [hexFields, List.mapM_map]
  simpa using mapM_some (l := g) (f := hexGroup? ∘ toChars 16) (g := id)
    fun d hd => hexGroup?_toChars (h d hd)

private theorem hexFields_ne_nil (g : List Nat) : ∀ f ∈ hexFields g, f ≠ [] := by
  intro f hf
  simp only [hexFields, List.mem_map] at hf
  obtain ⟨d, _, rfl⟩ := hf
  exact toChars_ne_nil 16 d

private theorem nil_not_mem_hexFields (g : List Nat) : [] ∉ hexFields g :=
  fun h => hexFields_ne_nil g [] h rfl

theorem splitOn_colon {fs : List (List Char)} (h : ∀ f ∈ fs, ':' ∉ f) (hne : fs ≠ []) :
    ([':'].intercalate fs).splitOn ':' = fs :=
  List.splitOn_intercalate ':' h hne

private theorem mem_withEllipsis {l r : List (List Char)} {f : List Char} (h : f ∈ withEllipsis l r) :
    f = [] ∨ f ∈ l ∨ f ∈ r := by
  have sub : withEllipsis l r ⊆ [] :: (l ++ r) := by
    intro x hx
    rcases l with _ | ⟨a, l⟩ <;> rcases r with _ | ⟨b, r⟩ <;>
      simp only [withEllipsis, List.mem_cons, List.mem_append, List.not_mem_nil, List.nil_append,
        List.append_nil, List.cons_append, or_false] at hx ⊢ <;>
      (try (rcases hx with hx | hx | hx | hx <;> simp [hx])) <;>
      (try (rcases hx with hx | hx | hx <;> exact hx))
  simpa using sub h

private theorem withEllipsis_ne_nil (l r : List (List Char)) : withEllipsis l r ≠ [] := by
  unfold withEllipsis; split <;> simp

private theorem two_le_length_withEllipsis (l r : List (List Char)) : 2 ≤ (withEllipsis l r).length := by
  rcases l with _ | ⟨a, l⟩ <;> rcases r with _ | ⟨b, r⟩ <;> simp [withEllipsis] <;> omega

private theorem fields?_withEllipsis {l r : List (List Char)} (hl : [] ∉ l) (hr : [] ∉ r) :
    fields? (withEllipsis l r) =
      (l.mapM hexGroup?).bind fun gl => (groups? r).bind fun gr => expand gl gr := by
  have split : ∀ segs : List (List (List Char)), (∀ s ∈ segs, [] ∉ s) → segs ≠ [] →
      ([[]].intercalate segs).splitOn [] = segs :=
    fun segs h hne => List.splitOn_intercalate [] h hne
  have nonEmpty : ∀ {f : List Char} {l : List (List Char)}, [] ∉ f :: l → ¬ f = [] ∧ [] ∉ l :=
    fun h => ⟨fun hf => h (hf ▸ List.mem_cons_self), fun hl => h (List.mem_cons_of_mem _ hl)⟩
  match l, r with
  | [], [] =>
    have := split [[], [], [], []] (by simp) (by simp)
    rw [show withEllipsis [] [] = [[]].intercalate [[], [], [], []] by
      simp [withEllipsis, List.intercalate_cons_cons], fields?, this]
    rfl
  | [], f :: r =>
    have := split [[], [], f :: r] (by simpa using nonEmpty hr) (by simp)
    rw [show withEllipsis [] (f :: r) = [[]].intercalate [[], [], f :: r] by
      simp [withEllipsis, List.intercalate_cons_cons], fields?, this]
    simp
  | f :: l, [] =>
    have := split [f :: l, [], []] (by simpa using nonEmpty hl) (by simp)
    rw [show withEllipsis (f :: l) [] = [[]].intercalate [f :: l, [], []] by
      simp [withEllipsis, List.intercalate_cons_cons], fields?, this]
    simp [groups?]
  | f :: l, g :: r =>
    have := split [f :: l, g :: r] (by simpa using ⟨nonEmpty hl, nonEmpty hr⟩) (by simp)
    rw [show withEllipsis (f :: l) (g :: r) = [[]].intercalate [f :: l, g :: r] by
      simp [withEllipsis, List.intercalate_cons_cons], fields?, this]
    simp

private theorem expand_run {g : List Nat} {i n : Nat} (hg : g.length = 8) (hn : 1 ≤ n) (hi : i + n ≤ 8)
    (hrun : g = g.take i ++ List.replicate n 0 ++ g.drop (i + n)) :
    expand (g.take i) (g.drop (i + n)) = some g := by
  unfold expand
  rw [ite_eq_left (by simp [hg]; omega)]
  have : 8 - (g.take i).length - (g.drop (i + n)).length = n := by simp [hg]; omega
  rw [this, ← hrun]

theorem split_lt (n : Nat) : ∀ d ∈ split 65536 8 n, d < 65536 :=
  fun _ hd => lt_of_mem_split (by omega) hd

private theorem fields?_fields (n : Nat) :
    fields? (([':'].intercalate (fields (split 65536 8 n))).splitOn ':') = some (split 65536 8 n) := by
  have hg := length_split 65536 8 n
  have hlt := split_lt n
  have noColon : ∀ g, ∀ f ∈ hexFields g, ':' ∉ f := fun g f hf hc => by
    simp only [hexFields, List.mem_map] at hf
    obtain ⟨d, _, rfl⟩ := hf
    exact (mem_lower_ne (mem_toChars (by omega) (by omega) hc)).1 rfl
  unfold fields
  split
  · rename_i hnone
    rw [splitOn_colon (noColon _) (by simp [hexFields, ← List.length_eq_zero_iff, hg])]
    have hseg : (hexFields (split 65536 8 n)).splitOn [] = [hexFields (split 65536 8 n)] :=
      List.splitOn_intercalate (ls := [hexFields (split 65536 8 n)]) []
        (by simpa using nil_not_mem_hexFields _) (by simp)
    simp [fields?, hseg, groups?_hexFields hlt, hg]
  · rename_i i k hsome
    obtain ⟨hrun, hk, _, _⟩ := longestZeroRun_some hsome
    have hle : i + k ≤ 8 := by have := runAt_le (split 65536 8 n) i; omega
    have hfs : ∀ f ∈ withEllipsis (hexFields ((split 65536 8 n).take i))
        (hexFields ((split 65536 8 n).drop (i + k))), ':' ∉ f := fun f hf => by
      rcases mem_withEllipsis hf with rfl | hf | hf
      · exact List.not_mem_nil
      · exact noColon _ f hf
      · exact noColon _ f hf
    rw [splitOn_colon hfs (withEllipsis_ne_nil _ _),
      fields?_withEllipsis (nil_not_mem_hexFields _) (nil_not_mem_hexFields _),
      mapM_hexFields fun d hd => hlt d (List.mem_of_mem_take hd),
      groups?_hexFields fun d hd => hlt d (List.mem_of_mem_drop hd)]
    exact expand_run hg (by omega) hle (hrun ▸ runAt_spec _ i)

private theorem split_mapped {x : Nat} (h : (split 65536 8 x).take 6 = mappedPrefix) :
    split 65536 8 x = mappedPrefix ++ [x / 65536 % 65536, x % 65536] := by
  have hs := split_add 65536 6 2 x
  simp only [Nat.reduceAdd] at hs
  rw [hs, List.take_left' (length_split _ _ _)] at h
  rw [hs, h]
  simp [split]

theorem parse6_print6 (x : Fin (2 ^ 128)) : parse6 (print6 x.val) = some x := by
  have hj : join 65536 (split 65536 8 x.val) = x.val := by
    rw [join_split]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  have finish : ∀ g, fields? ((print6 x.val).splitOn ':') = some g → g = split 65536 8 x.val →
      parse6 (print6 x.val) = some x := by
    rintro g hg rfl
    simp only [parse6, hg, Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left (by rw [hj]; exact x.isLt)]
    exact congrArg some (Fin.ext hj)
  by_cases hm : (split 65536 8 x.val).take 6 = mappedPrefix
  · let low : Fin (2 ^ 32) := ⟨x.val % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    have htext : [':', ':', 'f', 'f', 'f', 'f', ':'] ++ print4 (x.val % 2 ^ 32)
        = [':'].intercalate (withEllipsis [] [['f', 'f', 'f', 'f'], print4 low.val]) := by
      simp [withEllipsis, List.intercalate_cons_cons, low]
    have hcolon : ∀ f ∈ withEllipsis [] [['f', 'f', 'f', 'f'], print4 low.val], ':' ∉ f := by
      intro f hf
      simp only [withEllipsis, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact List.not_mem_nil
      · exact List.not_mem_nil
      · decide
      · exact not_colon_print4 _
    have hnil : [] ∉ [['f', 'f', 'f', 'f'], print4 low.val] := by
      have : print4 low.val ≠ [] := fun h => by have := dot_print4 low.val; simp [h] at this
      simp [this]
    refine finish _ ?_ (split_mapped hm).symm
    rw [print6, ite_eq_left hm, htext, splitOn_colon hcolon (withEllipsis_ne_nil _ _), fields?_withEllipsis (by simp) hnil]
    simp only [List.mapM_nil, groups?, dot_print4, ite_true, parse4_print4,
      show hexGroup? ['f', 'f', 'f', 'f'] = some 65535 by decide]
    simp only [pure, Option.bind_eq_bind, Option.bind_some, Option.map_some, expand, mappedPrefix,
      low, List.length_nil, List.length_cons]
    rw [ite_eq_left (by decide)]
    simp only [Option.some.injEq, Nat.reduceSub, Nat.reducePow, List.replicate, List.nil_append,
      List.cons_append, List.cons.injEq, true_and, and_true]
    constructor <;> omega
  · exact finish _ (by rw [print6, ite_eq_right hm]; exact fields?_fields x.val) rfl

theorem colon_print6 (n : Nat) : ':' ∈ print6 n := by
  unfold print6
  split
  · simp
  · apply mem_intercalate_of_two_le (by simp)
    unfold fields
    split
    · simp [hexFields, length_split]
    · exact two_le_length_withEllipsis _ _

theorem parse_print (a : Addr) : parse (print a) = some a := by
  cases a with
  | v4 n => simp [parse, print, not_colon_print4, parse4_print4]
  | v6 n => simp [parse, print, colon_print6, parse6_print6]

/-! ### Prefixes (RFC 4632) -/

def Addr.width : Addr → Nat
  | .v4 _ => 32
  | .v6 _ => 128

def Addr.toNat : Addr → Nat
  | .v4 n => n.val
  | .v6 n => n.val

/-- The first `bits` bits of `n`, out of `w`, and zeros after them. -/
private def mask (w bits n : Nat) : Nat := n / 2 ^ (w - bits) * 2 ^ (w - bits)

private theorem mask_le (w bits n : Nat) : mask w bits n ≤ n := Nat.div_mul_le_self n _

private theorem mask_mask (w bits n : Nat) : mask w bits (mask w bits n) = mask w bits n := by
  simp [mask, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private def Addr.masked (a : Addr) (bits : Nat) : Addr :=
  match a with
  | .v4 n => .v4 ⟨mask 32 bits n, Nat.lt_of_le_of_lt (mask_le ..) n.isLt⟩
  | .v6 n => .v6 ⟨mask 128 bits n, Nat.lt_of_le_of_lt (mask_le ..) n.isLt⟩

private theorem width_masked (a : Addr) (bits : Nat) : (a.masked bits).width = a.width := by
  cases a <;> rfl

private theorem masked_masked (a : Addr) (bits : Nat) : (a.masked bits).masked bits = a.masked bits := by
  cases a <;> simp [Addr.masked, mask_mask]

structure Prefix where
  addr : Addr
  bits : Nat
  le : bits ≤ addr.width
  deriving DecidableEq

instance : Repr Prefix where
  reprPrec p prec := Repr.addAppParen (Std.Format.text s!"Ip.Prefix {Ip.print p.addr}/{p.bits}") prec

/-- A CIDR network prefix (`Ip.Prefix`). -/
abbrev Cidr := Prefix

@[no_expose] def Prefix.masked (p : Prefix) : Prefix := ⟨p.addr.masked p.bits, p.bits, by
  rw [width_masked]; exact p.le⟩

@[no_expose] def Prefix.contains (p : Prefix) (a : Addr) : Bool :=
  a.width == p.addr.width && a.masked p.bits == p.addr.masked p.bits

theorem Prefix.masked_masked (p : Prefix) : p.masked.masked = p.masked := by
  simp [Prefix.masked, Ip.masked_masked]

theorem Prefix.contains_masked (p : Prefix) (a : Addr) : p.masked.contains a = p.contains a := by
  simp [Prefix.contains, Prefix.masked, width_masked, Ip.masked_masked]

theorem Prefix.contains_addr (p : Prefix) : p.contains p.addr := by
  simp [Prefix.contains]

private theorem mask_eq_iff {w bits m n : Nat} : mask w bits m = mask w bits n ↔
    m / 2 ^ (w - bits) = n / 2 ^ (w - bits) :=
  ⟨fun h => Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h, fun h => by simp [mask, h]⟩

/-- An address is in a prefix when it is of the same family and its first `bits` bits are the
prefix's. -/
theorem Prefix.contains_iff (p : Prefix) (a : Addr) : p.contains a ↔
    a.width = p.addr.width ∧ a.toNat / 2 ^ (a.width - p.bits) = p.addr.toNat / 2 ^ (a.width - p.bits) := by
  obtain ⟨b, bits, le⟩ := p
  cases a <;> cases b <;> simp [Prefix.contains, Addr.width, Addr.masked, Addr.toNat, Fin.ext_iff,
    mask_eq_iff]

def Prefix.print (p : Prefix) : String :=
  Ip.print p.addr ++ "/" ++ String.ofList (toChars 10 p.bits)

private def decimal? (cs : List Char) : Option Nat :=
  if cs = [] ∨ (cs.head? = some '0' ∧ 1 < cs.length) then none else ofChars? 10 cs

@[no_expose] def Prefix.parse (s : String) : Option Prefix :=
  match s.toList.splitOn '/' with
  | [a, b] => do
    let addr ← Ip.parse (String.ofList a)
    let bits ← decimal? b
    if h : bits ≤ addr.width then some ⟨addr, bits, h⟩ else none
  | _ => none

theorem mem_print4 {n : Nat} {c : Char} (h : c ∈ print4 n) : c ∈ lower ∨ c = '.' := by
  rcases mem_intercalate h with h | ⟨l, hl, hc⟩
  · exact .inr (by simpa using h)
  · simp only [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    exact .inl (mem_toChars (by omega) (by omega) hc)

theorem mem_print {a : Addr} {c : Char} (h : c ∈ (print a).toList) :
    c ∈ lower ∨ c = '.' ∨ c = ':' := by
  have hex : ∀ {g f}, f ∈ hexFields g → c ∈ f → c ∈ lower := fun hf hc => by
    simp only [hexFields, List.mem_map] at hf
    obtain ⟨d, _, rfl⟩ := hf
    exact mem_toChars (by omega) (by omega) hc
  cases a with
  | v4 n =>
    simp only [print, String.toList_ofList] at h
    exact (mem_print4 h).elim .inl (.inr ∘ .inl)
  | v6 n =>
    simp only [print, String.toList_ofList, print6] at h
    split at h
    · simp only [List.cons_append, List.mem_cons, List.nil_append] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first | exact (mem_print4 h).elim .inl (.inr ∘ .inl) | simp [lower]
    · rcases mem_intercalate h with h | ⟨f, hf, hc⟩
      · exact .inr (.inr (by simpa using h))
      · unfold fields at hf
        split at hf
        · exact .inl (hex hf hc)
        · rcases mem_withEllipsis hf with rfl | hf | hf
          · cases hc
          · exact .inl (hex hf hc)
          · exact .inl (hex hf hc)

private theorem decimal?_toChars (n : Nat) : decimal? (toChars 10 n) = some n := by
  unfold decimal?
  rw [ite_eq_right]
  · exact ofChars?_toChars (by omega) (by omega) n
  · rintro (h | ⟨h0, h1⟩)
    · exact toChars_ne_nil 10 n h
    · have := head_toChars (b := 10) (by omega) (by omega) h0
      subst this
      simp [toChars, digits] at h1

theorem Prefix.parse_print (p : Prefix) : Prefix.parse p.print = some p := by
  obtain ⟨a, bits, le⟩ := p
  have hsplit : (Prefix.print ⟨a, bits, le⟩).toList.splitOn '/' = [(Ip.print a).toList, toChars 10 bits] := by
    rw [show (Prefix.print ⟨a, bits, le⟩).toList = ['/'].intercalate [(Ip.print a).toList, toChars 10 bits]
      by simp [Prefix.print, List.intercalate_cons_cons]]
    apply List.splitOn_intercalate
    · intro l hl hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rcases mem_print hc with h | h | h
        · exact (mem_lower_ne h).2.2 rfl
        · cases h
        · cases h
      · exact (mem_lower_ne (mem_toChars (by omega) (by omega) hc)).2.2 rfl
    · simp
  simp only [Prefix.parse, hsplit, String.ofList_toList, Ip.parse_print, decimal?_toChars,
    Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left le]

/-! ### Loopback -/

/-- Whether the address is the host's own: in `127.0.0.0/8`, `::1`, or in `127.0.0.0/8` mapped
into IPv6 (`::ffff:127.0.0.1`), as Go's `netip.Addr.IsLoopback` reads it. -/
def Addr.isLoopback : Addr → Bool
  | .v4 n => n.val / 2 ^ 24 == 127
  | .v6 n => n.val == 1 || n.val / 2 ^ 24 == 0xffff7f

theorem isLoopback_v4 (n : Fin (2 ^ 32)) :
    (Addr.v4 n).isLoopback ↔ 127 * 2 ^ 24 ≤ n.val ∧ n.val < 128 * 2 ^ 24 := by
  simp only [Addr.isLoopback, beq_iff_eq]
  omega

theorem isLoopback_v6 (n : Fin (2 ^ 128)) :
    (Addr.v6 n).isLoopback ↔
      n.val = 1 ∨ 0xffff7f * 2 ^ 24 ≤ n.val ∧ n.val < 0xffff80 * 2 ^ 24 := by
  simp only [Addr.isLoopback, Bool.or_eq_true, beq_iff_eq]
  omega

/-- Whether an IPv4 address (as a number) is of a private or shared network (RFC 1918
`10.0.0.0/8`, `172.16.0.0/12`, `192.168.0.0/16`; RFC 6598 `100.64.0.0/10`; RFC 3927 link-local
`169.254.0.0/16`). -/
def private4 (x : Nat) : Bool :=
  x / 2 ^ 24 == 10 || x / 2 ^ 20 == 0xac1 || x / 2 ^ 16 == 0xc0a8 || x / 2 ^ 22 == 401
    || x / 2 ^ 16 == 0xa9fe

/-- Whether the address is of a network not routed on the internet, where a proxy in front of a
server commonly sits: a private or shared IPv4 network (`private4`), also mapped into IPv6, an IPv6
unique local address (`fc00::/7`) or link-local one (`fe80::/10`). -/
def Addr.isPrivate : Addr → Bool
  | .v4 n => private4 n.val
  | .v6 n => n.val / 2 ^ 121 == 0x7e || n.val / 2 ^ 118 == 0x3fa
      || (n.val / 2 ^ 32 == 0xffff && private4 (n.val % 2 ^ 32))

/-- The prefixes of the host's own addresses (`Addr.isLoopback`): `127.0.0.0/8`, `::1`, and
`127.0.0.0/8` mapped into IPv6. -/
def Prefix.loopback : List Prefix :=
  [⟨.v4 ⟨127 * 2 ^ 24, by decide⟩, 8, by decide⟩, ⟨.v6 ⟨1, by decide⟩, 128, by decide⟩,
    ⟨.v6 ⟨0xffff7f * 2 ^ 24, by decide⟩, 104, by decide⟩]

/-! ### The address a client is counted under -/

/-- The address a client is counted under, by a rate limit or a share of live connections: an
IPv4 address as it is, also one a dual-stack listener reads as IPv4-mapped (`::ffff:a.b.c.d`),
and any other IPv6 address by its `/64` (the network, its last 64 bits zero), which one client is
commonly given whole, so that it cannot escape a count by the addresses of its own network. -/
def Addr.clientKey : Addr → Addr
  | .v4 n => .v4 n
  | .v6 n =>
    if n.val / 2 ^ 32 = 0xffff then .v4 ⟨n.val % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    else .v6 ⟨n.val / 2 ^ 64 * 2 ^ 64, Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.isLt⟩

@[simp] theorem clientKey_v4 (n : Fin (2 ^ 32)) : (Addr.v4 n).clientKey = .v4 n := rfl

/-- An IPv4-mapped address (`::ffff:a.b.c.d`) is counted as its IPv4 address. -/
theorem clientKey_mapped (x : Fin (2 ^ 32)) :
    (Addr.v6 ⟨0xffff * 2 ^ 32 + x.val, by omega⟩).clientKey = .v4 x := by
  have h : (0xffff * 2 ^ 32 + x.val) / 2 ^ 32 = 0xffff := by omega
  simp only [Addr.clientKey, h, ↓reduceIte, Addr.v4.injEq]
  apply Fin.ext
  simp only
  omega

/-- Two IPv6 addresses of one `/64`, neither IPv4-mapped, are counted as one client. -/
theorem clientKey_same_net {n m : Fin (2 ^ 128)} (hnet : n.val / 2 ^ 64 = m.val / 2 ^ 64)
    (hn : n.val / 2 ^ 32 ≠ 0xffff) (hm : m.val / 2 ^ 32 ≠ 0xffff) :
    (Addr.v6 n).clientKey = (Addr.v6 m).clientKey := by
  simp only [Addr.clientKey, hn, hm, ↓reduceIte, hnet]

/-- Two IPv6 addresses of different `/64`s, neither IPv4-mapped, are counted apart. -/
theorem clientKey_other_net {n m : Fin (2 ^ 128)} (hnet : n.val / 2 ^ 64 ≠ m.val / 2 ^ 64)
    (hn : n.val / 2 ^ 32 ≠ 0xffff) (hm : m.val / 2 ^ 32 ≠ 0xffff) :
    (Addr.v6 n).clientKey ≠ (Addr.v6 m).clientKey := by
  simp only [Addr.clientKey, hn, hm, ↓reduceIte, ne_eq, Addr.v6.injEq, Fin.mk.injEq]
  omega

/-- Counting a counted address again changes nothing. -/
@[simp] theorem clientKey_clientKey (a : Addr) : a.clientKey.clientKey = a.clientKey := by
  cases a with
  | v4 n => rfl
  | v6 n =>
    by_cases h : n.val / 2 ^ 32 = 0xffff
    · simp only [Addr.clientKey, h, ↓reduceIte]
    · have h' : n.val / 2 ^ 64 * 2 ^ 64 / 2 ^ 32 ≠ 0xffff := by omega
      simp only [Addr.clientKey, h, h', ↓reduceIte, Addr.v6.injEq, Fin.mk.injEq]
      omega

/-- A stable text key for client limits. IPv4 includes mapped addresses. IPv6 networks
carry an explicit prefix length so they cannot be mistaken for an individual host. -/
def Addr.clientKeyText (addr : Addr) : String :=
  match addr.clientKey with
  | .v4 a => print (.v4 a)
  | .v6 net => print (.v6 net) ++ "/64"

/-! ### Canonical conversions (`Std.Net.IPAddr` and big-endian `ByteArray`) -/

def Addr.toBytes : Addr → ByteArray
  | .v4 n => ⟨((split 256 4 n.val).map Nat.toUInt8).toArray⟩
  | .v6 n => ⟨((split 256 16 n.val).map Nat.toUInt8).toArray⟩

def Addr.ofBytes? (b : ByteArray) : Option Addr :=
  if h4 : b.size = 4 then
    let n := join 256 (b.data.toList.map UInt8.toNat)
    some (.v4 ⟨n, by
      have hlt := join_lt (b := 256) (ds := b.data.toList.map UInt8.toNat) (fun d hd => by
        simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt)
      simp only [List.length_map, Array.length_toList, ByteArray.size_data] at hlt
      rw [h4] at hlt; exact hlt⟩)
  else if h16 : b.size = 16 then
    let n := join 256 (b.data.toList.map UInt8.toNat)
    some (.v6 ⟨n, by
      have hlt := join_lt (b := 256) (ds := b.data.toList.map UInt8.toNat) (fun d hd => by
        simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt)
      simp only [List.length_map, Array.length_toList, ByteArray.size_data] at hlt
      rw [h16] at hlt; exact hlt⟩)
  else none

def Addr.toStd : Addr → Std.Net.IPAddr
  | .v4 n =>
    .v4 ⟨⟨((split 256 4 n.val).map Nat.toUInt8).toArray, by simp [length_split]⟩⟩
  | .v6 n =>
    .v6 ⟨⟨((split 65536 8 n.val).map Nat.toUInt16).toArray, by simp [length_split]⟩⟩

def Addr.ofStd : Std.Net.IPAddr → Addr
  | .v4 a =>
    let n := join 256 (a.octets.toArray.toList.map UInt8.toNat)
    .v4 ⟨n, by
      have hlt := join_lt (b := 256) (ds := a.octets.toArray.toList.map UInt8.toNat) (fun d hd => by
        simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt)
      simp only [List.length_map, Array.length_toList, Vector.size_toArray] at hlt
      exact hlt⟩
  | .v6 a =>
    let n := join 65536 (a.segments.toArray.toList.map UInt16.toNat)
    .v6 ⟨n, by
      have hlt := join_lt (b := 65536) (ds := a.segments.toArray.toList.map UInt16.toNat) (fun d hd => by
        simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt)
      simp only [List.length_map, Array.length_toList, Vector.size_toArray] at hlt
      exact hlt⟩

def Addr.toSocketAddress (a : Addr) (port : UInt16) : Std.Net.SocketAddress :=
  match a.toStd with
  | .v4 addr => .v4 ⟨addr, port⟩
  | .v6 addr => .v6 ⟨addr, port⟩

theorem Addr.size_toBytes (a : Addr) : a.toBytes.size = if a matches .v4 _ then 4 else 16 := by
  cases a <;> simp [Addr.toBytes, ByteArray.size, length_split]

private theorem map_toNat_toUInt8 {ds : List Nat} (h : ∀ d ∈ ds, d < 256) :
    (ds.map Nat.toUInt8).map UInt8.toNat = ds := by
  rw [List.map_map]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    refine ⟨?_, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    have hd := h d List.mem_cons_self
    simpa [Nat.toUInt8] using Nat.mod_eq_of_lt hd

private theorem map_toNat_toUInt16 {ds : List Nat} (h : ∀ d ∈ ds, d < 65536) :
    (ds.map Nat.toUInt16).map UInt16.toNat = ds := by
  rw [List.map_map]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    refine ⟨?_, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    have hd := h d List.mem_cons_self
    simpa [Nat.toUInt16] using Nat.mod_eq_of_lt hd

private theorem map_toUInt8_toNat (bs : List UInt8) :
    (bs.map UInt8.toNat).map Nat.toUInt8 = bs := by
  rw [List.map_map]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    exact ⟨UInt8.ofNat_toNat, ih⟩

private theorem map_toUInt16_toNat (ws : List UInt16) :
    (ws.map UInt16.toNat).map Nat.toUInt16 = ws := by
  rw [List.map_map]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    exact ⟨UInt16.ofNat_toNat, ih⟩

private theorem pow256_4 : (256 : Nat) ^ 4 = 2 ^ 32 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem pow256_16 : (256 : Nat) ^ 16 = 2 ^ 128 := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem pow65536_8 : (65536 : Nat) ^ 8 = 2 ^ 128 := by
  rw [show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.pow_mul]

theorem Addr.ofBytes?_toBytes (a : Addr) : Addr.ofBytes? a.toBytes = some a := by
  cases a with
  | v4 n =>
    have hlt : ∀ d ∈ split 256 4 n.val, d < 256 := fun _ hd => lt_of_mem_split (by omega) hd
    have hsz : (Addr.v4 n).toBytes.size = 4 := by simp [Addr.size_toBytes]
    rw [Addr.ofBytes?]
    simp only [hsz, ↓reduceDIte]
    simp only [Addr.toBytes, List.toList_toArray, map_toNat_toUInt8 hlt,
      join_split, Option.some.injEq, Addr.v4.injEq, Fin.ext_iff, pow256_4]
    exact Nat.mod_eq_of_lt n.isLt
  | v6 n =>
    have hlt : ∀ d ∈ split 256 16 n.val, d < 256 := fun _ hd => lt_of_mem_split (by omega) hd
    have hsz : (Addr.v6 n).toBytes.size = 16 := by simp [Addr.size_toBytes]
    rw [Addr.ofBytes?]
    simp only [hsz, show ¬(16 = 4) by decide, ↓reduceDIte]
    simp only [Addr.toBytes, List.toList_toArray, map_toNat_toUInt8 hlt,
      join_split, Option.some.injEq, Addr.v6.injEq, Fin.ext_iff, pow256_16]
    exact Nat.mod_eq_of_lt n.isLt

theorem Addr.toBytes_ofBytes? {b : ByteArray} {a : Addr} (h : Addr.ofBytes? b = some a) :
    a.toBytes = b := by
  have hlt : ∀ d ∈ b.data.toList.map UInt8.toNat, d < 256 := fun d hd => by
    simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt
  unfold Addr.ofBytes? at h
  split at h
  · rename_i h4
    cases h
    have hlen : (b.data.toList.map UInt8.toNat).length = 4 := by
      simp only [List.length_map, Array.length_toList, ByteArray.size_data, h4]
    simp only [Addr.toBytes]
    rw [← hlen, split_join hlt, map_toUInt8_toNat, Array.toArray_toList]
  · split at h
    · rename_i h16
      cases h
      have hlen : (b.data.toList.map UInt8.toNat).length = 16 := by
        simp only [List.length_map, Array.length_toList, ByteArray.size_data, h16]
      simp only [Addr.toBytes]
      rw [← hlen, split_join hlt, map_toUInt8_toNat, Array.toArray_toList]
    · cases h

theorem Addr.ofStd_toStd (a : Addr) : Addr.ofStd a.toStd = a := by
  cases a with
  | v4 n =>
    have hlt : ∀ d ∈ split 256 4 n.val, d < 256 := fun _ hd => lt_of_mem_split (by omega) hd
    simp only [Addr.toStd, Addr.ofStd, map_toNat_toUInt8 hlt, join_split,
      Addr.v4.injEq, Fin.ext_iff, pow256_4]
    exact Nat.mod_eq_of_lt n.isLt
  | v6 n =>
    have hlt : ∀ d ∈ split 65536 8 n.val, d < 65536 := fun _ hd => lt_of_mem_split (by omega) hd
    simp only [Addr.toStd, Addr.ofStd, map_toNat_toUInt16 hlt, join_split,
      Addr.v6.injEq, Fin.ext_iff, pow65536_8]
    exact Nat.mod_eq_of_lt n.isLt

theorem Addr.toStd_ofStd (a : Std.Net.IPAddr) : (Addr.ofStd a).toStd = a := by
  cases a with
  | v4 addr =>
    obtain ⟨⟨arr, hsz⟩⟩ := addr
    have hlt : ∀ d ∈ arr.toList.map UInt8.toNat, d < 256 := fun d hd => by
      simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt
    have hlen : (arr.toList.map UInt8.toNat).length = 4 := by simpa using hsz
    simp only [Addr.ofStd, Addr.toStd, Std.Net.IPAddr.v4.injEq, Std.Net.IPv4Addr.mk.injEq,
      Vector.mk.injEq]
    rw [← hlen, split_join hlt, map_toUInt8_toNat, Array.toArray_toList]
  | v6 addr =>
    obtain ⟨⟨arr, hsz⟩⟩ := addr
    have hlt : ∀ d ∈ arr.toList.map UInt16.toNat, d < 65536 := fun d hd => by
      simp only [List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.toNat_lt
    have hlen : (arr.toList.map UInt16.toNat).length = 8 := by simpa using hsz
    simp only [Addr.ofStd, Addr.toStd, Std.Net.IPAddr.v6.injEq, Std.Net.IPv6Addr.mk.injEq,
      Vector.mk.injEq]
    rw [← hlen, split_join hlt, map_toUInt16_toNat, Array.toArray_toList]

end Lanes.Ip

namespace Lanes.Net

/-- A host as a client reaches it: an IP address, or a name resolved on connect. -/
inductive Address where
  | ip (a : Ip.Addr)
  | name (name : String)
  deriving DecidableEq, Repr

namespace Address

def localhost : Ip.Addr := .v4 ⟨127 * 2 ^ 24 + 1, by decide⟩

/-- An address as `Ip.parse` reads it, and `localhost` as `127.0.0.1` (RFC 6761). -/
def of (host : String) : Address :=
  match Ip.parse host with
  | some a => .ip a
  | none =>
    if host.toLower == "localhost" || host.toLower == "localhost." then .ip localhost
    else .name host

/-- Which of the addresses DNS gives a name, in its order, a connection goes to: the first IPv4
one, or the first IPv6 one when the name has none. -/
def preferred {α : Type} (isV4 : α → Bool) (found : List α) : Option α :=
  found.find? isV4 <|> found.head?

theorem preferred_spec {α : Type} {isV4 : α → Bool} {found : List α} {a : α}
    (h : preferred isV4 found = some a) :
    a ∈ found ∧ (isV4 a = true ∨ ∀ b ∈ found, isV4 b = false) := by
  unfold preferred at h
  cases hf : found.find? isV4 with
  | some b =>
    rw [hf] at h
    cases h
    exact ⟨List.mem_of_find?_eq_some hf, .inl (List.find?_some hf)⟩
  | none =>
    rw [hf] at h
    refine ⟨List.mem_of_head? h, .inr fun b hb => ?_⟩
    simpa using List.find?_eq_none.mp hf b hb

theorem preferred_isSome {α : Type} (isV4 : α → Bool) {found : List α} (h : found ≠ []) :
    (preferred isV4 found).isSome := by
  cases found with
  | nil => exact absurd rfl h
  | cons a rest => cases hf : (a :: rest).find? isV4 <;> simp [preferred, hf]

/-- An address on this machine (`Ip.Addr.isLoopback`). A name never is. -/
def loopback : Address → Bool
  | .ip a => a.isLoopback
  | .name _ => false

end Address

end Lanes.Net
