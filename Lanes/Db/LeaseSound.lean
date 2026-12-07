/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceSound
public import Lanes.Db.Lease

/-! The lease worker issues two transactions, so an invariant both preserve holds of every state of a service it runs in. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs
open Lanes.Check (Service.Keeps)

variable {W Db E A : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow) (cfg : Config A)
  (onFinish : Job W → Verdict → TxnME Db E Unit) {I : Db → Prop}

theorem finish_keeps
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I)
    (job : Job W) (verdict : Verdict) :
    ∀ tries, Service.Keeps I (finish (A := A) q ref cfg onFinish job verdict tries)
  | 0 => trivial
  | tries + 1 => by
    refine ⟨hfinish _ _ _, fun o => ?_⟩
    cases o
    · trivial
    · trivial
    · exact finish_keeps hfinish job verdict tries
    · exact finish_keeps hfinish job verdict tries

/-- A worker's task keeps what its claim and its finish preserve (`Service.invariant`). -/
theorem program_keeps (start : Start W)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    (hclaim : ∀ limit,
      (claimDueM (E := E) q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid).Preserves I)
    (hfinish : ∀ id lease verdict, (finishM q ref cfg.jobs onFinish id lease verdict).Preserves I) :
    Service.Keeps I
      (program q ref cfg onFinish start hdueGet hdueSet hdueValid hstGet hstSet hstValid) := by
  cases start with
  | round limit =>
    refine ⟨hclaim limit, fun o => ?_⟩
    cases o <;> trivial
  | attempt job =>
    intro reply
    cases reply
    · exact finish_keeps q ref cfg onFinish hfinish job _ _
    · exact finish_keeps q ref cfg onFinish hfinish job _ _

end Lanes.Db.Lease
