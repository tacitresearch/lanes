/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Loopback

/-! A route program in `Loopback`, one step at a time, and per-route read confidentiality (`Loopback.runProgram_read_congr`, `Loopback.withLiveQuery_congr`). -/

@[expose] public section

namespace Lanes.Http

universe v w

namespace Loopback

variable {S E : Type} [Db.Tables S] {Cmd : Type → Type v} {C A β : Type} {α : Type w}
  (lb : Loopback S E Cmd C A)

@[simp] theorem runProgram_done (a : α) : lb.runProgram (.done a) = (lb, a) := rfl

@[simp] theorem runProgram_pure (a : α) :
    lb.runProgram (pure a : RouteProgram.Of S E Cmd C A α) = (lb, a) := rfl

@[simp] theorem runProgram_query (q : Db.QueryM S E β) (k : Db.Outcome E β → RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (.query q k) = lb.runProgram (k (lb.runQuery lb.moment lb.db q)) := rfl

@[simp] theorem runProgram_watch (q : Db.QueryM S E β)
    (k : Db.Outcome E (β × Db.Version × List Db.Span) → RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (.watch q k) = (lb.answer (.watch q)).1.runProgram (k (lb.answer (.watch q)).2) :=
  rfl

@[simp] theorem runProgram_txn (c : Cmd β) (k : Db.Outcome E β → RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (.txn c k) = (lb.answer (.txn c)).1.runProgram (k (lb.answer (.txn c)).2) := rfl

@[simp] theorem runProgram_call (req : C) (deadline_ms : Nat)
    (k : Lanes.Rpc.Reply A → RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (.call req deadline_ms k) =
      (lb.answer (.call req deadline_ms)).1.runProgram (k (lb.answer (.call req deadline_ms)).2) := rfl

@[simp] theorem runProgram_offload (op : OffloadOp β) (k : β → RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (.offload op k) = (lb.evalOffload op).1.runProgram (k (lb.evalOffload op).2) := rfl

@[simp] theorem runProgram_map {α' : Type w} (f : α → α') (p : RouteProgram.Of S E Cmd C A α) :
    lb.runProgram (p.map f) = ((lb.runProgram p).1, f (lb.runProgram p).2) := by
  induction p generalizing lb with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih => exact ih _ _

end Loopback

@[simp] theorem LiveToken.applyHeaders_body (tok : LiveToken) (r : Response) :
    (tok.applyHeaders r).body = r.body := by
  unfold LiveToken.applyHeaders
  cases tok.token <;> cases tok.versionHeader <;> simp [Response.withHeader, apply_ite]

@[simp] theorem LiveToken.applyHeaders_status (tok : LiveToken) (r : Response) :
    (tok.applyHeaders r).status = r.status := by
  unfold LiveToken.applyHeaders
  cases tok.token <;> cases tok.versionHeader <;> simp [Response.withHeader, apply_ite]

/-! ## Per-route read confidentiality (`Loopback.runProgram_read_congr`) -/

namespace Loopback

/-- A read program makes no live `.watch` query (so it never observes `lb.commits`). -/
def NoWatch {S E C A : Type} [Db.Tables S] {α : Type w} :
    ReadProgram.Of S E C A α → Prop
  | .done _ => True
  | .query _ k => ∀ o, NoWatch (k o)
  | .watch _ _ => False
  | .txn c _ => nomatch c
  | .call _ _ k => ∀ r, NoWatch (k r)
  | .offload _ k => ∀ b, NoWatch (k b)

/-- Every `.query q` (or `.watch q`) that `p` asks at `now_ms` and the current `rngCounter`
evaluates to the same `Db.Outcome E β` under `q₁` and `q₂`. -/
def ReadQueriesAgree {S E C A : Type} [Db.Tables S] {α : Type w}
    (now_ms : Nat)
    (q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β) :
    Nat → ReadProgram.Of S E C A α → Prop
  | _, .done _ => True
  | rng, .query q k =>
    let m : Moment := { now_ms, seed := UInt64.ofNat rng }
    q₁ m q = q₂ m q ∧ ReadQueriesAgree now_ms q₁ q₂ rng (k (q₁ m q))
  | rng, .watch q k =>
    let m : Moment := { now_ms, seed := UInt64.ofNat rng }
    q₁ m q = q₂ m q ∧ ∀ v spans, ReadQueriesAgree now_ms q₁ q₂ rng (k (match q₁ m q with
      | .ok a => .ok (a, v, spans)
      | .aborted e => .aborted e
      | .failed why => .failed why
      | .unknown why => .unknown why))
  | _, .txn c _ => nomatch c
  | rng, .call _ _ k => ∀ r, ReadQueriesAgree now_ms q₁ q₂ rng (k r)
  | rng, .offload (.randomBytes n) k =>
    ∀ (b : { b : ByteArray // b.size = n }), ReadQueriesAgree now_ms q₁ q₂ (rng + 1) (k b)
  | rng, .offload (.liveToken ..) k => ∀ tok, ReadQueriesAgree now_ms q₁ q₂ rng (k tok)
  | rng, .offload (.compute f) k => ReadQueriesAgree now_ms q₁ q₂ rng (k (f ()))

theorem NoWatch.map {S E C A : Type} [Db.Tables S] {α α' : Type w} (f : α → α') :
    ∀ {p : ReadProgram.Of S E C A α}, NoWatch p → NoWatch (p.map f)
  | .done _, _ => trivial
  | .query _ _, h => fun o => NoWatch.map f (h o)
  | .watch _ _, h => h
  | .txn c _, _ => nomatch c
  | .call _ _ _, h => fun r => NoWatch.map f (h r)
  | .offload _ _, h => fun b => NoWatch.map f (h b)

theorem ReadQueriesAgree.map {S E C A : Type} [Db.Tables S] {α α' : Type w}
    {now_ms : Nat} {q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β}
    (f : α → α') {rng : Nat} {p : ReadProgram.Of S E C A α}
    (h : ReadQueriesAgree now_ms q₁ q₂ rng p) :
    ReadQueriesAgree now_ms q₁ q₂ rng (p.map f) := by
  induction p generalizing rng with
  | done _ => trivial
  | query _ _ ih => exact ⟨h.1, ih _ h.2⟩
  | watch _ _ ih => exact ⟨h.1, fun v s => ih _ (h.2 v s)⟩
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun r => ih r (h r)
  | offload op _ ih =>
    cases op with
    | randomBytes _ => exact fun b => ih b (h b)
    | liveToken _ _ _ => exact fun tok => ih tok (h tok)
    | compute _ => exact ih _ h

/-- **Per-route read confidentiality (`Loopback.runProgram_read_congr`).**
For any non-live `ReadProgram.Of` (`NoWatch p`), if `lb₁` and `lb₂` share the same request time
(`now_ms`), random draw counter (`rngCounter`), outside call counter/handler (`nextCall`, `runCall`),
and token minter (`mint`) — even when their databases `db`, commit counts `commits`, and `nextId`
counters differ arbitrarily — and every `.query` asked by `p` agrees between `lb₁.db` and `lb₂.db`,
then `runProgram` returns the **exact same value** (e.g. full `Http.Response` equality including
status, `Location`, `Set-Cookie`, and body). -/
theorem runProgram_read_congr {S E : Type} [Db.Tables S] {Cmd : Type → Type v} {C A : Type}
    {α : Type w} (lb₁ lb₂ : Loopback S E Cmd C A)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (hrunCall : lb₁.runCall = lb₂.runCall)
    (hmint : lb₁.mint = lb₂.mint)
    (p : ReadProgram.Of S E C A α)
    (hnowatch : NoWatch p)
    (hagree : ReadQueriesAgree lb₁.now_ms
      (fun m q => lb₁.runQuery m lb₁.db q)
      (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter p) :
    (lb₁.runProgram (p.mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (p.mapCmd fun c => nomatch c)).2 := by
  induction p generalizing lb₁ lb₂ with
  | done _ => rfl
  | txn c _ => exact nomatch c
  | watch _ _ => exact False.elim hnowatch
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hagree
    have hq' : lb₁.runQuery lb₁.moment lb₁.db q = lb₂.runQuery lb₂.moment lb₂.db q := by
      simpa [moment, hnow, hrng] using hq
    dsimp only [Db.Program.Of.mapCmd, runProgram_query]
    rw [← hq']
    exact ih _ lb₁ lb₂ hnow hrng hcall hrunCall hmint (hnowatch _) (by simpa [moment] using hk)
  | call req deadline_ms k ih =>
    dsimp only [Db.Program.Of.mapCmd, runProgram_call, answer]
    have hreply : lb₁.runCall lb₁.nextCall req deadline_ms = lb₂.runCall lb₂.nextCall req deadline_ms := by
      rw [hrunCall, hcall]
    rw [← hreply]
    exact ih _ { lb₁ with nextCall := lb₁.nextCall + 1 } { lb₂ with nextCall := lb₂.nextCall + 1 }
      hnow hrng (congrArg (· + 1) hcall) hrunCall hmint (hnowatch _) (hagree _)
  | offload op k ih =>
    dsimp only [Db.Program.Of.mapCmd, runProgram_offload]
    cases op with
    | liveToken topic v spans =>
      dsimp only [evalOffload]
      rw [← hmint]
      exact ih _ lb₁ lb₂ hnow hrng hcall hrunCall hmint (hnowatch _) (hagree _)
    | randomBytes n =>
      dsimp only [evalOffload]
      have hdraw : OffloadOp.seededBytes lb₁.rngCounter n = OffloadOp.seededBytes lb₂.rngCounter n := by
        rw [hrng]
      rw [← hdraw]
      exact ih _ { lb₁ with rngCounter := lb₁.rngCounter + 1 }
        { lb₂ with rngCounter := lb₂.rngCounter + 1 }
        hnow (congrArg (· + 1) hrng) hcall hrunCall hmint (hnowatch _)
        (hagree (OffloadOp.seededBytes lb₁.rngCounter n))
    | compute f =>
      dsimp only [evalOffload]
      exact ih _ lb₁ lb₂ hnow hrng hcall hrunCall hmint (hnowatch _) hagree

/-- **Live-query response congruence (`Loopback.withLiveQuery_congr`).**
When a live route's watched query `q` evaluates identically on `lb₁` and `lb₂` and `lb₁.commits =
lb₂.commits`, `RouteProgram.withLiveQuery` produces the exact same `Http.Response`. -/
theorem withLiveQuery_congr {S E : Type} [Db.Tables S] {Cmd : Type → Type v} {C A β : Type}
    (lb₁ lb₂ : Loopback S E Cmd C A)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (hrunCall : lb₁.runCall = lb₂.runCall)
    (hmint : lb₁.mint = lb₂.mint)
    (hcommits : lb₁.commits = lb₂.commits)
    (q : Db.QueryM S E β) (topic : String)
    (k : Except E β → Option LiveToken → ReadProgram.Of S E C A Response)
    (hq : lb₁.runQuery lb₁.moment lb₁.db q = lb₂.runQuery lb₂.moment lb₂.db q)
    (hnowatch : ∀ r tok, NoWatch (k r tok))
    (hagree : ∀ r tok, ReadQueriesAgree lb₁.now_ms
      (fun m q' => lb₁.runQuery m lb₁.db q')
      (fun m q' => lb₂.runQuery m lb₂.db q') lb₁.rngCounter (k r tok))
    (request : Option Request := none) :
    (lb₁.runProgram ((RouteProgram.withLiveQuery q topic k request).mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram ((RouteProgram.withLiveQuery q topic k request).mapCmd fun c => nomatch c)).2 := by
  unfold RouteProgram.withLiveQuery
  dsimp only [Db.Program.Of.mapCmd, runProgram_watch, answer]
  rw [← hq, ← hcommits]
  cases lb₁.runQuery lb₁.moment lb₁.db q with
  | ok a =>
    dsimp only [Db.Program.Of.mapCmd, runProgram_offload, evalOffload]
    rw [← hmint]
    let tok := lb₁.mint topic (Db.Version.ofCount lb₁.commits) []
    change (lb₁.runProgram (((k (.ok a) (some tok)).map tok.applyHeaders).mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (((k (.ok a) (some tok)).map tok.applyHeaders).mapCmd fun c => nomatch c)).2
    exact runProgram_read_congr lb₁ lb₂ hnow hrng hcall hrunCall hmint
      ((k (.ok a) (some tok)).map tok.applyHeaders)
      (NoWatch.map _ (hnowatch _ _))
      (ReadQueriesAgree.map _ (hagree _ _))
  | aborted e =>
    exact runProgram_read_congr lb₁ lb₂ hnow hrng hcall hrunCall hmint
      (k (.error e) none) (hnowatch _ _) (hagree _ _)
  | failed _ => rfl
  | unknown _ => rfl

end Loopback

end Lanes.Http
