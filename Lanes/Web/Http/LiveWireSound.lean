/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.LiveWire
import all Lanes.Web.Http.LiveWire
import all Lanes.Db.LiveCodec

/-! # Live routes' decisions are sound: a watch kept because it covers what a response read misses no write to it, and a pull loses no change or refusal waiting for its stream -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

theorem within_meets {n o : Span} {c : Change} (h : Span.within n o = true) (hn : c.meets n = true) :
    c.meets o = true := by
  cases n with
  | key t k =>
    cases o with
    | key t' k' =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hn
    | range t' conds =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hn ⊢
      refine ⟨hn.1, fun ⟨i, cond⟩ hi => ?_⟩
      have hk := hc ⟨i, cond⟩ hi
      simp only [Option.any_eq_true] at hk
      obtain ⟨v, hv, hholds⟩ := hk
      have hlt : i < k.length := (List.getElem?_eq_some_iff.mp hv).1
      have hcell := hn.2 i hlt
      cases hci : c.cell i with
      | none => rfl
      | some x =>
        rw [hci] at hcell
        simp only [Option.all_some, beq_iff_eq] at hcell
        rw [List.getD_eq_getElem?_getD, hv, Option.getD_some] at hcell
        simp only [Option.all_some]
        rw [hcell]
        exact hholds
    | wholeTable t' =>
      simp only [Span.within, Span.table, beq_iff_eq] at h
      subst h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq] at hn ⊢
      exact hn.1
  | range t cs =>
    cases o with
    | key t' k' => simp [Span.within] at h
    | range t' ds =>
      simp only [Span.within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨rfl, hd⟩ := h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hn ⊢
      exact ⟨hn.1, fun d hdm => hn.2 d (hd d hdm)⟩
    | wholeTable t' =>
      simp only [Span.within, Span.table, beq_iff_eq] at h
      subst h
      simp only [Change.meets, Bool.and_eq_true, beq_iff_eq] at hn ⊢
      exact hn.1
  | wholeTable t =>
    cases o with
    | key t' k' => simp [Span.within] at h
    | range t' ds =>
      cases ds with
      | cons _ _ => simp [Span.within] at h
      | nil =>
        simp only [Span.within, List.isEmpty_nil, Bool.and_true, beq_iff_eq] at h
        subst h
        simp only [Change.meets, Bool.and_eq_true, beq_iff_eq, List.all_nil, and_true] at hn ⊢
        exact hn
    | wholeTable t' =>
      simp only [Span.within, Span.table, beq_iff_eq] at h
      subst h
      exact hn

/-- A watch kept because its spans cover what a response read is touched by every commit that
touches what the response read. -/
theorem covered_touches {old new : List Span} {cs : List Change} (h : covered old new = true)
    (ht : Change.touches cs new = true) : Change.touches cs old = true := by
  simp only [covered, List.all_eq_true, List.any_eq_true] at h
  simp only [Change.touches, List.any_eq_true] at ht ⊢
  obtain ⟨c, hc, n, hn, hmeets⟩ := ht
  obtain ⟨o, ho, hwithin⟩ := h n hn
  exact ⟨c, hc, o, ho, within_meets hwithin hmeets⟩

/-- A `Span.wholeTable` wire encoding decodes back to itself whenever the table name contains no `'|'`. -/
theorem span?_wholeTable {t : String} (ht : '|' ∉ t.toList) :
    span? (span (.wholeTable t)) = some (.wholeTable t) := by
  unfold span span? splitChar
  have hmem : ∀ l ∈ (["t", t] : List String).map String.toList, '|' ∉ l := by
    intro l hl
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨s, rfl | rfl, rfl⟩
    · decide
    · exact ht
  have hjoin : ("t|" ++ t).toList = List.intercalate ['|'] (["t", t].map String.toList) := by
    simp [List.intercalate]
  rw [hjoin, List.splitOn_intercalate '|' hmem (by simp)]
  simp

/-- Every subscription handle extracted by `subHandle?` satisfies `validHandle`. -/
theorem subHandle?_valid {r : Request} {h : String} (hs : subHandle? r = some h) :
    validHandle h = true := by
  unfold subHandle? at hs
  cases hm : (r.query.filter (·.1 == "sub")).map (·.2) with
  | nil => simp [hm] at hs
  | cons a rest =>
    cases rest with
    | cons _ _ => simp [hm] at hs
    | nil =>
      rw [hm] at hs
      dsimp only at hs
      cases hv : validHandle a with
      | false => simp [hv] at hs
      | true =>
        simp only [hv, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        exact hv

private theorem mapM_subWatch_roundtrip (ws : List SubWatch) :
    (ws.map SubWatch.toJson).mapM SubWatch.ofJson? = .ok ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : SubWatch.ofJson? (SubWatch.toJson w) = .ok w := by
      cases w with
      | mk id tok =>
        have h1 : (Json.obj #[("id", .num id), ("token", .str tok)]).getObjValD "id" = .num id := rfl
        have h2 : (Json.obj #[("id", .num id), ("token", .str tok)]).getObjValD "token" = .str tok := rfl
        simp [SubWatch.toJson, SubWatch.ofJson?, Json.getObjValAs?, fromJson?, Json.getNat?,
          Json.getStr?, h1, h2, Bind.bind, Except.bind, pure, Except.pure]
    simp only [List.map_cons, List.mapM_cons, hw, ih, Bind.bind, Except.bind, pure, Except.pure]

private theorem mapM_nat_roundtrip (ns : List Nat) :
    (ns.map (fun n : Nat => Json.num n)).mapM Json.getNat? = .ok ns := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    have hn : Json.getNat? (.num n) = .ok n := by
      simp [Json.getNat?]
    simp only [List.map_cons, List.mapM_cons, hn, ih, Bind.bind, Except.bind, pure, Except.pure]

/-- **POST subscription request JSON roundtrip**: every `SubRequest` encodes and decodes back
losslessly. -/
theorem SubRequest.ofJson?_toJson (req : SubRequest) :
    SubRequest.ofJson? (SubRequest.toJson req) = .ok req := by
  cases req with
  | create ws =>
    unfold SubRequest.toJson SubRequest.ofJson?
    have hop : (Json.obj #[("op", .str "create"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]).getObjValAs? String "op" = .ok "create" := rfl
    have hws : (Json.obj #[("op", .str "create"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]).getObjVal? "watches" = .ok (.arr (ws.map SubWatch.toJson).toArray) := rfl
    rw [hop, hws]
    simp only [Json.getArr?, Bind.bind, Except.bind, pure, Except.pure]
    change (do let v ← (ws.map SubWatch.toJson).mapM SubWatch.ofJson?; pure (create v)) = .ok (create ws)
    rw [mapM_subWatch_roundtrip]
    rfl
  | upsert h ws =>
    unfold SubRequest.toJson SubRequest.ofJson?
    have hop : (Json.obj #[("handle", .str h), ("op", .str "upsert"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]).getObjValAs? String "op" = .ok "upsert" := rfl
    have hh : (Json.obj #[("handle", .str h), ("op", .str "upsert"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]).getObjValAs? String "handle" = .ok h := rfl
    have hws : (Json.obj #[("handle", .str h), ("op", .str "upsert"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]).getObjVal? "watches" = .ok (.arr (ws.map SubWatch.toJson).toArray) := rfl
    rw [hop, hh, hws]
    simp only [Json.getArr?, Bind.bind, Except.bind, pure, Except.pure]
    change (do let v ← (ws.map SubWatch.toJson).mapM SubWatch.ofJson?; pure (upsert h v)) = .ok (upsert h ws)
    rw [mapM_subWatch_roundtrip]
    rfl
  | remove h ids =>
    unfold SubRequest.toJson SubRequest.ofJson?
    have hop : (Json.obj #[("handle", .str h), ("ids", .arr (ids.map fun n => .num n).toArray), ("op", .str "remove")]).getObjValAs? String "op" = .ok "remove" := rfl
    have hh : (Json.obj #[("handle", .str h), ("ids", .arr (ids.map fun n => .num n).toArray), ("op", .str "remove")]).getObjValAs? String "handle" = .ok h := rfl
    have hids : (Json.obj #[("handle", .str h), ("ids", .arr (ids.map fun n => .num n).toArray), ("op", .str "remove")]).getObjVal? "ids" = .ok (.arr (ids.map fun n => .num n).toArray) := rfl
    rw [hop, hh, hids]
    simp only [Json.getArr?, Bind.bind, Except.bind, pure, Except.pure]
    change (do let v ← (ids.map fun n : Nat => Json.num n).mapM Json.getNat?; pure (remove h v)) = .ok (remove h ids)
    rw [mapM_nat_roundtrip]
    rfl
  | close h =>
    unfold SubRequest.toJson SubRequest.ofJson?
    have hop : (Json.obj #[("handle", .str h), ("op", .str "close")]).getObjValAs? String "op" = .ok "close" := rfl
    have hh : (Json.obj #[("handle", .str h), ("op", .str "close")]).getObjValAs? String "handle" = .ok h := rfl
    simp [hop, hh, Bind.bind, Except.bind, pure, Except.pure]

/-- **POST subscription response JSON roundtrip**: every `SubResponse` encodes and decodes back
losslessly. -/
theorem SubResponse.ofJson?_toJson (resp : SubResponse) :
    SubResponse.ofJson? (SubResponse.toJson resp) = .ok resp := by
  cases resp with
  | subscribed h count refused tok =>
    cases tok with
    | none =>
      unfold SubResponse.toJson SubResponse.ofJson?
      let j := Json.obj #[("count", .num count), ("handle", .str h), ("ok", .bool true),
        ("op", .str "subscribed"), ("refused", .arr (refused.map fun n => .num n).toArray)]
      have hok : j.getObjValAs? Bool "ok" = .ok true := rfl
      have hop : j.getObjValAs? String "op" = .ok "subscribed" := rfl
      have hh : j.getObjValAs? String "handle" = .ok h := rfl
      have ht : j.getObjValAs? String "token" = .error "string expected" := rfl
      have hc : j.getObjValAs? Nat "count" = .ok count := by
        simp [j, Json.getObjValAs?, fromJson?, Json.getNat?,
          show j.getObjValD "count" = .num count from rfl]
      have hr : j.getObjVal? "refused" = .ok (.arr (refused.map fun n => .num n).toArray) := rfl
      dsimp only [j] at hok hop hh ht hc hr
      rw [hok, hop, hh, ht, hc, hr]
      simp only [Json.getArr?, Bind.bind, Except.bind, pure, Except.pure, ↓reduceIte]
      change (do let v ← (refused.map fun n : Nat => Json.num n).mapM Json.getNat?; pure (subscribed h count v none)) = .ok (subscribed h count refused none)
      rw [mapM_nat_roundtrip]
      rfl
    | some t =>
      unfold SubResponse.toJson SubResponse.ofJson?
      let j := Json.obj #[("count", .num count), ("handle", .str h), ("ok", .bool true),
        ("op", .str "subscribed"), ("refused", .arr (refused.map fun n => .num n).toArray),
        ("token", .str t)]
      have hok : j.getObjValAs? Bool "ok" = .ok true := rfl
      have hop : j.getObjValAs? String "op" = .ok "subscribed" := rfl
      have hh : j.getObjValAs? String "handle" = .ok h := rfl
      have ht : j.getObjValAs? String "token" = .ok t := rfl
      have hc : j.getObjValAs? Nat "count" = .ok count := by
        simp [j, Json.getObjValAs?, fromJson?, Json.getNat?,
          show j.getObjValD "count" = .num count from rfl]
      have hr : j.getObjVal? "refused" = .ok (.arr (refused.map fun n => .num n).toArray) := rfl
      dsimp only [j] at hok hop hh ht hc hr
      rw [hok, hop, hh, ht, hc, hr]
      simp only [Json.getArr?, Bind.bind, Except.bind, pure, Except.pure, ↓reduceIte]
      change (do let v ← (refused.map fun n : Nat => Json.num n).mapM Json.getNat?; pure (subscribed h count v (some t))) = .ok (subscribed h count refused (some t))
      rw [mapM_nat_roundtrip]
      rfl
  | removed h count tok =>
    cases tok with
    | none =>
      unfold SubResponse.toJson SubResponse.ofJson?
      let j := Json.obj #[("count", .num count), ("handle", .str h), ("ok", .bool true), ("op", .str "removed")]
      have hok : j.getObjValAs? Bool "ok" = .ok true := rfl
      have hop : j.getObjValAs? String "op" = .ok "removed" := rfl
      have hh : j.getObjValAs? String "handle" = .ok h := rfl
      have ht : j.getObjValAs? String "token" = .error "string expected" := rfl
      have hc : j.getObjValAs? Nat "count" = .ok count := by
        simp [j, Json.getObjValAs?, fromJson?, Json.getNat?,
          show j.getObjValD "count" = .num count from rfl]
      dsimp only [j] at hok hop hh ht hc
      rw [hok, hop, hh, ht, hc]
      rfl
    | some t =>
      unfold SubResponse.toJson SubResponse.ofJson?
      let j := Json.obj #[("count", .num count), ("handle", .str h), ("ok", .bool true),
        ("op", .str "removed"), ("token", .str t)]
      have hok : j.getObjValAs? Bool "ok" = .ok true := rfl
      have hop : j.getObjValAs? String "op" = .ok "removed" := rfl
      have hh : j.getObjValAs? String "handle" = .ok h := rfl
      have ht : j.getObjValAs? String "token" = .ok t := rfl
      have hc : j.getObjValAs? Nat "count" = .ok count := by
        simp [j, Json.getObjValAs?, fromJson?, Json.getNat?,
          show j.getObjValD "count" = .num count from rfl]
      dsimp only [j] at hok hop hh ht hc
      rw [hok, hop, hh, ht, hc]
      rfl
  | closed h =>
    unfold SubResponse.toJson SubResponse.ofJson?
    let j := Json.obj #[("handle", .str h), ("ok", .bool true), ("op", .str "closed")]
    have hok : j.getObjValAs? Bool "ok" = .ok true := rfl
    have hop : j.getObjValAs? String "op" = .ok "closed" := rfl
    have hh : j.getObjValAs? String "handle" = .ok h := rfl
    have ht : j.getObjValAs? String "token" = .error "string expected" := rfl
    dsimp only [j] at hok hop hh ht
    rw [hok, hop, hh, ht]
    rfl
  | err code message =>
    unfold SubResponse.toJson SubResponse.ofJson?
    let j := Json.obj #[("code", .str code), ("error", .str message), ("ok", .bool false)]
    have hok : j.getObjValAs? Bool "ok" = .ok false := rfl
    have hc : j.getObjValAs? String "code" = .ok code := rfl
    have hm : j.getObjValAs? String "error" = .ok message := rfl
    dsimp only [j] at hok hc hm
    rw [hok, hc, hm]
    rfl

/-- Stateless live subscription cookies are strictly scoped to `Path=/_lanes/live` (`HttpOnly`,
`SameSite=Lax`) so they are never sent on normal application requests. -/
theorem subCookie_scoped (token : String) (maxAge_s : Option Nat) (secure : Bool) :
    (subCookie token maxAge_s secure).path = "/_lanes/live"
      ∧ (subCookie token maxAge_s secure).httpOnly = true
      ∧ (subCookie token maxAge_s secure).sameSite = .lax := by
  exact ⟨rfl, rfl, rfl⟩

private theorem mem_addNew {l : List Nat} {q p : Nat} : p ∈ addNew l q ↔ p ∈ l ∨ p = q := by
  unfold addNew
  split
  · next h => simp only [List.contains_iff_mem] at h; constructor
              · exact .inl
              · rintro (h' | rfl) <;> assumption
  · simp

/-- A change waiting for a stream is told by the event its pull sends, or waits for the next. -/
theorem next_changed {p rest : Pending} {e : String × String} {q : Nat} (hq : q ∈ p.changed)
    (h : p.next = some (e, rest)) :
    e.1 = "full" ∨ e.1 = "resync" ∨ e.1 = "changed" ∨ q ∈ p.refused ∨ q ∈ p.share ∨ q ∈ rest.changed := by
  unfold Pending.next at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl (by rw [← h.1])
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inl (by rw [← h.1]))
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        by_cases hr : q ∈ p.refused
        · exact .inr (.inr (.inr (.inl hr)))
        · refine .inr (.inr (.inr (.inr (.inr ?_))))
          simp only [List.mem_filter, hq, true_and, Bool.not_eq_true']
          simpa using hr
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          by_cases hr : q ∈ p.share
          · exact .inr (.inr (.inr (.inr (.inl hr))))
          · refine .inr (.inr (.inr (.inr (.inr ?_))))
            simp only [List.mem_filter, hq, true_and, Bool.not_eq_true']
            simpa using hr
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inr (.inl (by rw [← h.1])))
          · simp at h

/-- A refusal waiting for a stream is told by the event its pull sends, or waits for the next. -/
theorem next_refused {p rest : Pending} {e : String × String} {q : Nat} (hq : q ∈ p.refused)
    (h : p.next = some (e, rest)) : e.1 = "full" ∨ e.1 = "refused" ∨ q ∈ rest.refused := by
  unfold Pending.next at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl (by rw [← h.1])
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inr (.inr hq)
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inl (by rw [← h.1]))
      · next hne => simp_all

/-- A watch over its client's share waiting for a stream is told by the event its pull sends, or
waits for the next. -/
theorem next_share {p rest : Pending} {e : String × String} {q : Nat} (hq : q ∈ p.share)
    (h : p.next = some (e, rest)) :
    e.1 = "full" ∨ e.1 = "refused" ∨ e.1 = "share" ∨ q ∈ rest.share := by
  unfold Pending.next at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl (by rw [← h.1])
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .inr (.inr (.inr hq))
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inl (by rw [← h.1]))
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inr (.inr (.inl (by rw [← h.1])))
        · next hne => simp_all

/-- A pull with something waiting sends an event. -/
theorem next_some {p : Pending}
    (h : p.full.isSome ∨ p.resync ∨ p.refused ≠ [] ∨ p.share ≠ [] ∨ p.changed ≠ []) :
    p.next.isSome := by
  unfold Pending.next
  cases hf : p.full with
  | some _ => rfl
  | none =>
    simp only [hf, Option.isSome_none, Bool.false_eq_true, false_or] at h
    by_cases hr : p.resync <;> simp_all <;>
      by_cases hd : p.refused = [] <;> simp_all <;>
      by_cases hs : p.share = [] <;> simp_all

end Lanes.Http.Live
