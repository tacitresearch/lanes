/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Loopback
public import Lanes.Web.Http.RouterSound
public import Lanes.Db.DbMSound

/-! A route program in `Loopback`, one step at a time, a send without rate limits as the run of the router's handler (`Loopback.send_eq_execProgram`), per-route read confidentiality (`Loopback.runProgram_read_congr`, `Loopback.live_congr`, `Loopback.read_confidential`, `Loopback.liveRead_confidential`), the SQL-level read confidentiality bridge (`Loopback.runProgram_read_sql_congr`, `Loopback.read_confidential_sql`), a route of no memory lifted into an application's run as it did, whatever the memory (`Loopback.runProgram_liftMem`), and a route whose memory operations are mapped into an application's run as it runs on the memory seen through the map (`Loopback.runProgram_mapMem`). -/

@[expose] public section

namespace Lanes.Http

universe v w

namespace Loopback

variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type} {α : Type w}
  (lb : Loopback S E Cmd C A L)

@[simp] theorem runProgram_done (a : α) : lb.runProgram (.done a) = (lb, a) := rfl

@[simp] theorem runProgram_pure (a : α) :
    lb.runProgram (pure a : RouteM.Of S E Cmd C A L α) = (lb, a) := rfl

@[simp] theorem runProgram_query (q : Db.QueryM S E β) (k : Db.Outcome E β → RouteM.Of S E Cmd C A L α) :
    lb.runProgram (.query q k) = lb.runProgram (k (lb.runQuery lb.moment lb.db q)) := rfl

@[simp] theorem runProgram_watch (q : Db.QueryM S E β)
    (k : Db.Outcome E (β × Db.Version × List Db.Span) → RouteM.Of S E Cmd C A L α) :
    lb.runProgram (.watch q k) = (lb.answer (.watch q)).1.runProgram (k (lb.answer (.watch q)).2) :=
  rfl

@[simp] theorem runProgram_txn (c : Cmd β) (k : Db.Outcome E β → RouteM.Of S E Cmd C A L α) :
    lb.runProgram (.txn c k) = (lb.answer (.txn c)).1.runProgram (k (lb.answer (.txn c)).2) := rfl

@[simp] theorem runProgram_call (req : C) (deadline_ms : Nat)
    (k : Lanes.Rpc.Reply A → RouteM.Of S E Cmd C A L α) :
    lb.runProgram (.call req deadline_ms k) =
      (lb.answer (.call req deadline_ms)).1.runProgram (k (lb.answer (.call req deadline_ms)).2) := rfl

@[simp] theorem runProgram_offload (op : OffloadOp L β) (k : β → RouteM.Of S E Cmd C A L α) :
    lb.runProgram (.offload op k) = (lb.evalOffload op).1.runProgram (k (lb.evalOffload op).2) := rfl

@[simp] theorem answer_query (q : Db.QueryM S E β) :
    lb.answer (.query q) = (lb, lb.runQuery lb.moment lb.db q) := rfl

@[simp] theorem answer_watch (q : Db.QueryM S E β) :
    lb.answer (.watch q) = (lb, match lb.runQuery lb.moment lb.db q with
      | .ok a => .ok (a, Db.Version.ofCount lb.commits, [])
      | .aborted e => .aborted e
      | .failed why => .failed why
      | .unknown why => .unknown why) := by
  simp only [answer]; split <;> simp_all

/-- A call is the outside fake's step: it answers, and the fake moves on. -/
@[simp] theorem answer_call (req : C) (deadline_ms : Nat) :
    lb.answer (.call req deadline_ms) =
      let step := lb.outside.step (.call ⟨lb.nextCall, deadline_ms, req⟩)
      ({ lb with nextCall := lb.nextCall + 1, outside := step.2 }, step.1) := rfl

@[simp] theorem answer_offload (op : OffloadOp L β) : lb.answer (.offload op) = lb.evalOffload op := rfl

@[simp] theorem evalOffload_liveToken (route : String) (v : Db.Version) (spans : List Db.Span) :
    lb.evalOffload (.liveToken route v spans) = (lb, lb.mint route v spans) := rfl

@[simp] theorem evalOffload_randomBytes (n : Nat) :
    lb.evalOffload (.randomBytes n) =
      ({ lb with rngCounter := lb.rngCounter + 1 }, OffloadOp.seededBytes lb.rngCounter n) := rfl

@[simp] theorem evalOffload_compute (f : Unit → β) : lb.evalOffload (.compute f) = (lb, f ()) := rfl

/-- A memory step is the instance's `Mem` step: the memory moves on and nothing else does. -/
@[simp] theorem evalOffload_mem (op : L β) :
    lb.evalOffload (.mem op) = ({ lb with memory := (lb.memory.step op).2 }, (lb.memory.step op).1) :=
  rfl

/-- A restart puts the memory back at its start and keeps the database and the clock. -/
@[simp] theorem restart_memory : lb.restart.memory = lb.memory.restart := rfl
@[simp] theorem restart_db : lb.restart.db = lb.db := rfl
/-- The outside service is not the instance: a restart leaves its fake as it was. -/
@[simp] theorem restart_outside : lb.restart.outside = lb.outside := rfl
@[simp] theorem restart_now : lb.restart.now_ms = lb.now_ms := rfl

@[simp] theorem runProgram_map {α' : Type w} (f : α → α') (p : RouteM.Of S E Cmd C A L α) :
    lb.runProgram (p.map f) = ((lb.runProgram p).1, f (lb.runProgram p).2) := by
  induction p generalizing lb with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih => exact ih _ _

/-- The instance with the router `router` and the memory `h`, of the operations `L'`, in place of
its own. -/
private def withMem {L' : Type → Type} (router : Router S E Cmd C A L') (h : Mem.Held L') :
    Loopback S E Cmd C A L' :=
  { router, memory := h, runQuery := lb.runQuery, runCmd := lb.runCmd, cmdWrote := lb.cmdWrote,
    outside := lb.outside, db := lb.db, now_ms := lb.now_ms, nextId := lb.nextId,
    nextCall := lb.nextCall, rngCounter := lb.rngCounter, commits := lb.commits,
    streamChunks_max := lb.streamChunks_max, mint := lb.mint, rateLimitTable := lb.rateLimitTable,
    subRateLimitTables := lb.subRateLimitTables, nextWsId := lb.nextWsId }

section WithMem
variable {L' : Type → Type} (router : Router S E Cmd C A L') (h : Mem.Held L')

/-- A read, a transaction and a call answer whatever the router and the memory are, and leave
them as they were. -/
private theorem answer_withMem_watch (q : Db.QueryM S E β) :
    (lb.withMem router h).answer (.watch q) =
      ((lb.answer (.watch q)).1.withMem router h, (lb.answer (.watch q)).2) := by
  cases lb; simp only [answer, withMem, moment]; split <;> rfl

private theorem answer_withMem_txn (c : Cmd β) :
    (lb.withMem router h).answer (.txn c) =
      ((lb.answer (.txn c)).1.withMem router h, (lb.answer (.txn c)).2) := by
  cases lb; simp only [answer, withMem, moment]; split <;> rfl

private theorem answer_withMem_call (req : C) (deadline_ms : Nat) :
    (lb.withMem router h).answer (.call req deadline_ms) =
      ((lb.answer (.call req deadline_ms)).1.withMem router h, (lb.answer (.call req deadline_ms)).2) :=
  rfl

/-- Every local step of a route of no memory answers whatever the router and the memory are, and
leaves them as they were. -/
private theorem evalOffload_withMem (lb : Loopback S E Cmd C A Mem.None) (op : OffloadOp Mem.None β) :
    (lb.withMem router h).evalOffload (OffloadOp.mapMem Mem.None.elim op) =
      ((lb.evalOffload op).1.withMem router h, (lb.evalOffload op).2) := by
  cases op with
  | mem op => exact nomatch (op : Empty)
  | liveToken | compute | randomBytes => rfl

/-- A route of no memory, lifted, runs on the instance with any router and memory as it runs on
the instance itself. -/
private theorem runProgram_withMem (lb : Loopback S E Cmd C A Mem.None)
    (p : RouteM.Of S E Cmd C A Mem.None α) :
    (lb.withMem router h).runProgram (RouteM.mapMem Mem.None.elim p) =
      ((lb.runProgram p).1.withMem router h, (lb.runProgram p).2) := by
  induction p generalizing lb with
  | done => rfl
  | query q k ih => exact ih (lb.runQuery lb.moment lb.db q) lb
  | watch q k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_watch]
    rw [answer_withMem_watch]; exact ih _ _
  | txn c k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_txn]
    rw [answer_withMem_txn]; exact ih _ _
  | call req deadline_ms k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_call]
    rw [answer_withMem_call]; exact ih _ _
  | offload op k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_offload]
    rw [evalOffload_withMem]; exact ih _ _

end WithMem

/-- **A route written with no memory, lifted into an application that keeps one
(`RouteM.mapMem`), runs as it did with none**: run on an instance that keeps any memory, it gives
the answer the unlifted route gives on that instance keeping none (under any router `r` of no
memory), and leaves the instance as that run leaves it, with its own router and memory as they
were. -/
theorem runProgram_liftMem (r : Router S E Cmd C A Mem.None) (p : RouteM.Of S E Cmd C A Mem.None α) :
    lb.runProgram (RouteM.mapMem Mem.None.elim p) =
      let none : Loopback S E Cmd C A Mem.None := { lb with router := r, memory := Mem.held Mem.none }
      ({ (none.runProgram p).1 with router := lb.router, memory := lb.memory }, (none.runProgram p).2) := by
  have h := runProgram_withMem lb.router lb.memory (lb.withMem r (Mem.held Mem.none)) p
  have heta : (lb.withMem r (Mem.held Mem.none)).withMem lb.router lb.memory = lb := by cases lb; rfl
  rw [heta] at h
  exact h

/-- A route lifted from no memory leaves the instance's memory as it was. -/
theorem runProgram_liftMem_memory (p : RouteM.Of S E Cmd C A Mem.None α) :
    (lb.runProgram (RouteM.mapMem Mem.None.elim p)).1.memory = lb.memory := by
  rw [runProgram_liftMem lb (Router.of []) p]

section MapMem
variable {L₀ : Type → Type} (g : ∀ {β : Type}, L₀ β → L β) (r : Router S E Cmd C A L₀)

/-- Each ask of a route of operations `L₀` is answered, on the instance seen through `g`, as the
ask mapped by `g` is answered on the instance, which is then seen through `g`. -/
private theorem answer_comap {γ : Type} (ask : Db.Workflow.Ask (Db.QueryM S E) Cmd (OffloadOp L₀) E C A γ) :
    (lb.withMem r (lb.memory.comap g)).answer ask =
      ((lb.answer (ask.mapOp (OffloadOp.mapMem g))).1.withMem r
          ((lb.answer (ask.mapOp (OffloadOp.mapMem g))).1.memory.comap g),
        (lb.answer (ask.mapOp (OffloadOp.mapMem g))).2) := by
  cases ask with
  | query => rfl
  | watch q => cases lb; simp only [answer, withMem, moment, Db.Workflow.Ask.mapOp]; split <;> rfl
  | txn c => cases lb; simp only [answer, withMem, moment, Db.Workflow.Ask.mapOp]; split <;> rfl
  | call => rfl
  | offload op => cases op <;> rfl

/-- **A route whose memory operations `g` maps into an instance's own (`RouteM.mapMem g`) runs as
it runs on the instance seen through `g`**: on the instance with the memory it holds taken by `g`
(`Mem.Held.comap`) and any router `r` of the route's operations, the route gives the answer the
mapped route gives on the instance, and leaves it as the mapped run leaves the instance, seen
through `g`. So whatever is proved of a route run on a memory of its own operations holds of it
mapped into an application's, of the memory seen through the map (`Mem.Preserves.comap`). -/
theorem runProgram_mapMem (p : RouteM.Of S E Cmd C A L₀ α) :
    let seen : Loopback S E Cmd C A L₀ := { lb with router := r, memory := lb.memory.comap g }
    let out := lb.runProgram (RouteM.mapMem g p)
    seen.runProgram p = ({ out.1 with router := r, memory := out.1.memory.comap g }, out.2) := by
  show (lb.withMem r (lb.memory.comap g)).runProgram p =
    ((lb.runProgram (RouteM.mapMem g p)).1.withMem r ((lb.runProgram (RouteM.mapMem g p)).1.memory.comap g),
      (lb.runProgram (RouteM.mapMem g p)).2)
  induction p generalizing lb with
  | done => rfl
  | query q k ih => exact ih _ lb
  | watch q k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_watch]
    rw [answer_comap]; exact ih _ _
  | txn c k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_txn]
    rw [answer_comap]; exact ih _ _
  | call req deadline_ms k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_call]
    rw [answer_comap]; exact ih _ _
  | offload op k ih =>
    simp only [RouteM.mapMem, Db.Workflow.Of.mapOp, runProgram_offload]
    rw [← answer_offload, answer_comap]; exact ih _ _

end MapMem

section OfSchema
variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
  (router : Router S E Cmd C A L) (runCmd : ∀ {β : Type}, Cmd β → Db.TxnM S E β) (init : S)
  (outside : Mem.Held (Rpc.Calls C A)) (memory : Mem.Kept L)

@[simp] theorem ofSchema_db : (ofSchema router runCmd init outside memory).db = init := rfl
@[simp] theorem ofSchema_router : (ofSchema router runCmd init outside memory).router = router := rfl
@[simp] theorem ofSchema_outside : (ofSchema router runCmd init outside memory).outside = outside := rfl
@[simp] theorem ofSchema_memory : (ofSchema router runCmd init outside memory).memory = memory.held := rfl

/-- A query in `ofSchema` is its run on the database: its value, or its abort. -/
@[simp] theorem ofSchema_runQuery {β : Type} (m : Moment) (db : S) (q : Db.QueryM S E β) :
    (ofSchema router runCmd init outside memory).runQuery m db q =
      match q.runQuery m db with
      | .ok a => .ok a
      | .error e => .aborted e := rfl

end OfSchema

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
def NoWatch {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} :
    ReadRouteM.Of S E C A L α → Prop
  | .done _ => True
  | .query _ k => ∀ o, NoWatch (k o)
  | .watch _ _ => False
  | .txn c _ => nomatch c
  | .call _ _ k => ∀ r, NoWatch (k r)
  | .offload _ k => ∀ b, NoWatch (k b)

/-- Every `.query q` (or `.watch q`) that `p` asks at `now_ms` and the current `rngCounter`
evaluates to the same `Db.Outcome E β` under `q₁` and `q₂`. -/
def ReadQueriesAgree {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    (now_ms : Nat)
    (q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β) :
    Nat → ReadRouteM.Of S E C A L α → Prop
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
  | rng, .offload (.mem _) k => ∀ b, ReadQueriesAgree now_ms q₁ q₂ rng (k b)

theorem NoWatch.map.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {α' : Type w'} (f : α → α') :
    ∀ {p : ReadRouteM.Of S E C A L α}, NoWatch p → NoWatch (p.map f)
  | .done _, _ => trivial
  | .query _ _, h => fun o => NoWatch.map f (h o)
  | .watch _ _, h => h
  | .txn c _, _ => nomatch c
  | .call _ _ _, h => fun r => NoWatch.map f (h r)
  | .offload _ _, h => fun b => NoWatch.map f (h b)

theorem ReadQueriesAgree.map.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {α' : Type w'}
    {now_ms : Nat} {q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β}
    (f : α → α') {rng : Nat} {p : ReadRouteM.Of S E C A L α}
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
    | mem _ => exact fun b => ih b (h b)

theorem NoWatch.bind.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {β : Type w'}
    {p : ReadRouteM.Of S E C A L α} {k : α → ReadRouteM.Of S E C A L β}
    (hp : NoWatch p) (hk : ∀ a, NoWatch (k a)) : NoWatch (p.bind k) := by
  induction p with
  | done a => exact hk a
  | query _ _ ih => exact fun o => ih o (hp o)
  | watch _ _ => exact hp
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload _ _ ih => exact fun b => ih b (hp b)

theorem ReadQueriesAgree.bind.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {β : Type w'}
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} {p : ReadRouteM.Of S E C A L α} {k : α → ReadRouteM.Of S E C A L β}
    (hp : ReadQueriesAgree now_ms q₁ q₂ rng p)
    (hk : ∀ a rng', ReadQueriesAgree now_ms q₁ q₂ rng' (k a)) :
    ReadQueriesAgree now_ms q₁ q₂ rng (p.bind k) := by
  induction p generalizing rng with
  | done a => exact hk a rng
  | query _ _ ih => exact ⟨hp.1, ih _ hp.2⟩
  | watch _ _ ih => exact ⟨hp.1, fun v s => ih _ (hp.2 v s)⟩
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload op _ ih =>
    cases op with
    | randomBytes _ => exact fun b => ih b (hp b)
    | liveToken _ _ _ => exact fun tok => ih tok (hp tok)
    | compute _ => exact ih _ hp
    | mem _ => exact fun b => ih b (hp b)

theorem NoWatch.bindFrom.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {β : Type w'}
    {e : Effects} {p : ReadRouteM.Of S E C A L α} {k : Effects → α → ReadRouteM.Of S E C A L β}
    (hp : NoWatch p) (hk : ∀ e a, NoWatch (k e a)) : NoWatch (HandlerM.bindFrom e p k) := by
  induction p generalizing e with
  | done a => exact hk e a
  | query _ _ ih => exact fun o => ih o (hp o)
  | watch _ _ => exact hp
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload _ _ ih => exact fun b => ih b (hp b)

theorem ReadQueriesAgree.bindFrom.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {β : Type w'}
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} {e : Effects} {p : ReadRouteM.Of S E C A L α}
    {k : Effects → α → ReadRouteM.Of S E C A L β}
    (hp : ReadQueriesAgree now_ms q₁ q₂ rng p)
    (hk : ∀ e a rng', ReadQueriesAgree now_ms q₁ q₂ rng' (k e a)) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.bindFrom e p k) := by
  induction p generalizing rng e with
  | done a => exact hk e a rng
  | query _ _ ih => exact ⟨hp.1, ih _ hp.2⟩
  | watch _ _ ih => exact ⟨hp.1, fun v s => ih _ (hp.2 v s)⟩
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload op _ ih =>
    cases op with
    | randomBytes _ => exact fun b => ih b (hp b)
    | liveToken _ _ _ => exact fun tok => ih tok (hp tok)
    | compute _ => exact ih _ hp
    | mem _ => exact fun b => ih b (hp b)

/-! ### A read handler's program (`HandlerM`) -/

theorem NoWatch.handlerPure {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} (a : α) :
    NoWatch (HandlerM.run (pure a : ReadHandlerM.Of S E C A L α)) := trivial

theorem ReadQueriesAgree.handlerPure {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {now_ms : Nat} {q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β}
    {rng : Nat} (a : α) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (pure a : ReadHandlerM.Of S E C A L α)) :=
  trivial

theorem NoWatch.handlerAndThen.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} {β : Type w'}
    {m : ReadHandlerM.Of S E C A L α} {f : α → ReadHandlerM.Of S E C A L β}
    (hm : NoWatch (HandlerM.run m)) (hf : ∀ a, NoWatch (HandlerM.run (f a))) :
    NoWatch (HandlerM.run (HandlerM.andThen m f)) :=
  NoWatch.bind hm fun
    | .ok a => hf a
    | .error _ => trivial

theorem ReadQueriesAgree.handlerAndThen.{w'} {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {β : Type w'}
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} {m : ReadHandlerM.Of S E C A L α} {f : α → ReadHandlerM.Of S E C A L β}
    (hm : ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run m))
    (hf : ∀ a rng', ReadQueriesAgree now_ms q₁ q₂ rng' (HandlerM.run (f a))) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.andThen m f)) :=
  ReadQueriesAgree.bind hm fun
    | .ok a, rng' => hf a rng'
    | .error _, _ => trivial

theorem NoWatch.handlerBind {S E C A : Type} {L : Type → Type} [Db.DbState S] {α β : Type w}
    {m : ReadHandlerM.Of S E C A L α} {f : α → ReadHandlerM.Of S E C A L β}
    (hm : NoWatch (HandlerM.run m)) (hf : ∀ a, NoWatch (HandlerM.run (f a))) :
    NoWatch (HandlerM.run (m >>= f)) :=
  NoWatch.handlerAndThen hm hf

theorem ReadQueriesAgree.handlerBind {S E C A : Type} {L : Type → Type} [Db.DbState S] {α β : Type w}
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} {m : ReadHandlerM.Of S E C A L α} {f : α → ReadHandlerM.Of S E C A L β}
    (hm : ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run m))
    (hf : ∀ a rng', ReadQueriesAgree now_ms q₁ q₂ rng' (HandlerM.run (f a))) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (m >>= f)) :=
  ReadQueriesAgree.handlerAndThen hm hf

@[simp] theorem NoWatch.handlerStreamResponse {S E C A : Type} {L : Type → Type} [Db.DbState S] (status : Nat)
    (headers : List (String × String)) (chunks : List ByteArray) :
    NoWatch (HandlerM.run (HandlerM.streamResponse status headers chunks : ReadHandlerM.Of S E C A L _)) :=
  trivial

@[simp] theorem NoWatch.handlerStreamPullResponse {S E C A : Type} {L : Type → Type} [Db.DbState S] (status : Nat)
    (headers : List (String × String)) (source : StreamSource C A) :
    NoWatch (HandlerM.run
      (HandlerM.streamPullResponse status headers source : ReadHandlerM.Of S E C A L _)) :=
  trivial

@[simp] theorem ReadQueriesAgree.handlerStreamResponse {S E C A : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    ReadQueriesAgree now_ms q₁ q₂ rng
      (HandlerM.run (HandlerM.streamResponse status headers chunks : ReadHandlerM.Of S E C A L _)) :=
  trivial

@[simp] theorem ReadQueriesAgree.handlerStreamPullResponse {S E C A : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (status : Nat) (headers : List (String × String)) (source : StreamSource C A) :
    ReadQueriesAgree now_ms q₁ q₂ rng
      (HandlerM.run (HandlerM.streamPullResponse status headers source : ReadHandlerM.Of S E C A L _)) :=
  trivial

theorem NoWatch.handlerFail {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w} (fault : StoreFault) :
    NoWatch (HandlerM.run (HandlerM.fail fault : ReadHandlerM.Of S E C A L α)) := trivial

theorem ReadQueriesAgree.handlerFail {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {now_ms : Nat} {q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β}
    {rng : Nat} (fault : StoreFault) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.fail fault : ReadHandlerM.Of S E C A L α)) :=
  trivial

@[simp] theorem NoWatch.handlerRandomBytes {S E C A : Type} {L : Type → Type} [Db.DbState S] (n : Nat) :
    NoWatch (HandlerM.run (HandlerM.randomBytes n : ReadHandlerM.Of S E C A L _)) := fun _ => trivial

@[simp] theorem ReadQueriesAgree.handlerRandomBytes {S E C A : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {β : Type}, Moment → Db.QueryM S E β → Db.Outcome E β}
    {rng : Nat} (n : Nat) :
    ReadQueriesAgree now_ms q₁ q₂ rng
      (HandlerM.run (HandlerM.randomBytes n : ReadHandlerM.Of S E C A L _)) := fun _ => trivial

@[simp] theorem NoWatch.handlerCompute {S E C A β : Type} {L : Type → Type} [Db.DbState S] (f : Unit → β) :
    NoWatch (HandlerM.run (HandlerM.compute f : ReadHandlerM.Of S E C A L β)) := fun _ => trivial

@[simp] theorem ReadQueriesAgree.handlerCompute {S E C A β : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (f : Unit → β) :
    ReadQueriesAgree now_ms q₁ q₂ rng
      (HandlerM.run (HandlerM.compute f : ReadHandlerM.Of S E C A L β)) := trivial

@[simp] theorem NoWatch.handlerCall {S E C A : Type} {L : Type → Type} [Db.DbState S] (request : C)
    (deadline_ms : Nat) :
    NoWatch (HandlerM.run (HandlerM.call request deadline_ms : ReadHandlerM.Of S E C A L _)) :=
  fun _ => trivial

@[simp] theorem ReadQueriesAgree.handlerCall {S E C A : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (request : C) (deadline_ms : Nat) :
    ReadQueriesAgree now_ms q₁ q₂ rng
      (HandlerM.run (HandlerM.call request deadline_ms : ReadHandlerM.Of S E C A L _)) :=
  fun _ => trivial

/-- A `RouteM` step lifted into a handler asks what the step asks. -/
theorem NoWatch.handlerLift {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {p : ReadRouteM.Of S E C A L α} (h : NoWatch p) :
    NoWatch (HandlerM.run (monadLift p : ReadHandlerM.Of S E C A L α)) :=
  NoWatch.map _ h

theorem ReadQueriesAgree.handlerLift {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} {p : ReadRouteM.Of S E C A L α} (h : ReadQueriesAgree now_ms q₁ q₂ rng p) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (monadLift p : ReadHandlerM.Of S E C A L α)) :=
  ReadQueriesAgree.map _ h

@[simp] theorem NoWatch.handlerQuery {S E C A β : Type} {L : Type → Type} [Db.DbState S] (q : Db.QueryM S E β) :
    NoWatch (HandlerM.run (HandlerM.query q : ReadHandlerM.Of S E C A L _)) :=
  fun _ => trivial

@[simp] theorem ReadQueriesAgree.handlerQuery {S E C A β : Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (q : Db.QueryM S E β)
    (hq : q₁ { now_ms, seed := UInt64.ofNat rng } q = q₂ { now_ms, seed := UInt64.ofNat rng } q) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.query q : ReadHandlerM.Of S E C A L _)) :=
  ⟨hq, trivial⟩

@[simp] theorem NoWatch.handlerTotal {S E C A β : Type} {L : Type → Type} [Db.DbState S] (q : Db.QueryM S Empty β) :
    NoWatch (HandlerM.run (HandlerM.total q : ReadHandlerM.Of S E C A L _)) :=
  fun o => by cases o <;> trivial

@[simp] theorem ReadQueriesAgree.handlerTotal {S E C A β : Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (q : Db.QueryM S Empty β)
    (hq : q₁ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun) =
      q₂ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun)) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.total q : ReadHandlerM.Of S E C A L _)) :=
  ⟨hq, by
    dsimp only
    cases q₁ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun) <;> trivial⟩

@[simp] theorem ReadQueriesAgree.handlerLive {S E C A β : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (request : Request) (q : Db.QueryM S E β)
    (k : Except E (β × LiveToken) → ReadHandlerM.Of S E C A L Response)
    (hq : q₁ { now_ms, seed := UInt64.ofNat rng } q = q₂ { now_ms, seed := UInt64.ofNat rng } q)
    (hk : ∀ r, ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (k r))) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.live request q k)) := by
  refine ⟨hq, fun v spans => ?_⟩
  dsimp only
  cases q₁ { now_ms, seed := UInt64.ofNat rng } q with
  | ok a => exact fun tok => ReadQueriesAgree.map _ (hk (.ok (a, tok)))
  | aborted e => exact hk (.error e)
  | failed _ => trivial
  | unknown _ => trivial

@[simp] theorem ReadQueriesAgree.handlerLiveTotal {S E C A β : Type} {L : Type → Type} [Db.DbState S]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (request : Request) (q : Db.QueryM S Empty β)
    (k : β → LiveToken → ReadHandlerM.Of S E C A L Response)
    (hq : q₁ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun) =
      q₂ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun))
    (hk : ∀ a tok, ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (k a tok))) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run (HandlerM.liveTotal request q k)) := by
  refine ⟨hq, fun v spans => ?_⟩
  dsimp only
  cases q₁ { now_ms, seed := UInt64.ofNat rng } (q.mapError nofun) with
  | ok a => exact fun tok => ReadQueriesAgree.map _ (hk a tok)
  | aborted _ => trivial
  | failed _ => trivial
  | unknown _ => trivial

/-- The endpoint's program for a read handler asks no live query when the handler asks none. -/
theorem NoWatch.handlerAnswer {S E C A : Type} {L : Type → Type} [Db.DbState S] {Cmd : Type → Type v}
    {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request)
    {m : ReadHandlerM.Of S E C A L R} (h : NoWatch (HandlerM.run m)) :
    NoWatch (HandlerM.answer (Cmd := Cmd) formatError request m) :=
  NoWatch.bindFrom h fun _ _ => trivial

/-- The endpoint's program for a read handler asks the handler's queries and no other. -/
theorem ReadQueriesAgree.handlerAnswer {S E C A : Type} {L : Type → Type} [Db.DbState S] {Cmd : Type → Type v}
    {R : Type r} [RouteEnd S E Cmd C A L R]
    {now_ms : Nat} {q₁ q₂ : ∀ {γ : Type}, Moment → Db.QueryM S E γ → Db.Outcome E γ}
    {rng : Nat} (formatError : Request → Nat → String → Response) (request : Request)
    {m : ReadHandlerM.Of S E C A L R} (h : ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.run m)) :
    ReadQueriesAgree now_ms q₁ q₂ rng (HandlerM.answer (Cmd := Cmd) formatError request m) :=
  ReadQueriesAgree.bindFrom h fun _ _ _ => trivial

private theorem runProgram_read_congr_aux {S E : Type} [Db.DbState S] {Cmd : Type → Type v}
    {C A : Type} {L : Type → Type} {α : Type w} (lb₁ lb₂ : Loopback S E Cmd C A L)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (houtside : lb₁.outside = lb₂.outside)
    (hmint : lb₁.mint = lb₂.mint)
    (hmemory : lb₁.memory = lb₂.memory)
    (p : ReadRouteM.Of S E C A L α)
    (hwatch : NoWatch p ∨ lb₁.commits = lb₂.commits)
    (hagree : ReadQueriesAgree lb₁.now_ms
      (fun m q => lb₁.runQuery m lb₁.db q)
      (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter p) :
    (lb₁.runProgram (p.mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (p.mapCmd fun c => nomatch c)).2 := by
  induction p generalizing lb₁ lb₂ with
  | done _ => rfl
  | txn c _ => exact nomatch c
  | watch q k ih =>
    rcases hwatch with hnowatch | hcommits
    · exact False.elim hnowatch
    · obtain ⟨hq, hk⟩ := hagree
      have hq' : lb₁.runQuery lb₁.moment lb₁.db q = lb₂.runQuery lb₂.moment lb₂.db q := by
        simpa [moment, hnow, hrng] using hq
      simp only [Db.Workflow.Of.mapCmd, runProgram_watch, answer_watch]
      rw [← hq', ← hcommits]
      exact ih _ lb₁ lb₂ hnow hrng hcall houtside hmint hmemory (.inr hcommits)
        (by simpa [moment] using hk (Db.Version.ofCount lb₁.commits) [])
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hagree
    have hq' : lb₁.runQuery lb₁.moment lb₁.db q = lb₂.runQuery lb₂.moment lb₂.db q := by
      simpa [moment, hnow, hrng] using hq
    dsimp only [Db.Workflow.Of.mapCmd, runProgram_query]
    rw [← hq']
    exact ih _ lb₁ lb₂ hnow hrng hcall houtside hmint hmemory (hwatch.imp_left (· _))
      (by simpa [moment] using hk)
  | call req deadline_ms k ih =>
    dsimp only [Db.Workflow.Of.mapCmd, runProgram_call, answer]
    rw [hcall, houtside]
    let step := lb₂.outside.step (.call ⟨lb₂.nextCall, deadline_ms, req⟩)
    exact ih _ { lb₁ with nextCall := lb₂.nextCall + 1, outside := step.2 }
      { lb₂ with nextCall := lb₂.nextCall + 1, outside := step.2 }
      hnow hrng rfl rfl hmint hmemory (hwatch.imp_left (· _)) (hagree _)
  | offload op k ih =>
    dsimp only [Db.Workflow.Of.mapCmd, runProgram_offload]
    cases op with
    | liveToken route v spans =>
      dsimp only [evalOffload]
      rw [← hmint]
      exact ih _ lb₁ lb₂ hnow hrng hcall houtside hmint hmemory (hwatch.imp_left (· _)) (hagree _)
    | randomBytes n =>
      dsimp only [evalOffload]
      have hdraw : OffloadOp.seededBytes lb₁.rngCounter n = OffloadOp.seededBytes lb₂.rngCounter n := by
        rw [hrng]
      rw [← hdraw]
      exact ih _ { lb₁ with rngCounter := lb₁.rngCounter + 1 }
        { lb₂ with rngCounter := lb₂.rngCounter + 1 }
        hnow (congrArg (· + 1) hrng) hcall houtside hmint hmemory (hwatch.imp_left (· _))
        (hagree (OffloadOp.seededBytes lb₁.rngCounter n))
    | compute f =>
      dsimp only [evalOffload]
      exact ih _ lb₁ lb₂ hnow hrng hcall houtside hmint hmemory (hwatch.imp_left (· _)) hagree
    | mem op =>
      dsimp only [evalOffload]
      rw [hmemory]
      exact ih _ { lb₁ with memory := (lb₂.memory.step op).2 } { lb₂ with memory := (lb₂.memory.step op).2 }
        hnow hrng hcall houtside hmint rfl (hwatch.imp_left (· _)) (hagree _)

/-- **Per-route read confidentiality (`Loopback.runProgram_read_congr`).**
For any non-live `ReadRouteM.Of` (`NoWatch p`), if `lb₁` and `lb₂` share the same request time
(`now_ms`), random draw counter (`rngCounter`), outside call counter and fake (`nextCall`, `outside`),
token minter (`mint`), and process memory (`memory`) — even when their databases `db`, commit counts `commits`, and `nextId`
counters differ arbitrarily — and every `.query` asked by `p` agrees between `lb₁.db` and `lb₂.db`,
then `runProgram` returns the **exact same value** (e.g. full `Http.Response` equality including
status, `Location`, `Set-Cookie`, and body). -/
theorem runProgram_read_congr {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {α : Type w} (lb₁ lb₂ : Loopback S E Cmd C A L)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (houtside : lb₁.outside = lb₂.outside)
    (hmint : lb₁.mint = lb₂.mint)
    (hmemory : lb₁.memory = lb₂.memory)
    (p : ReadRouteM.Of S E C A L α)
    (hnowatch : NoWatch p)
    (hagree : ReadQueriesAgree lb₁.now_ms
      (fun m q => lb₁.runQuery m lb₁.db q)
      (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter p) :
    (lb₁.runProgram (p.mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (p.mapCmd fun c => nomatch c)).2 :=
  runProgram_read_congr_aux lb₁ lb₂ hnow hrng hcall houtside hmint hmemory p (.inl hnowatch)
    hagree

/-- **Per-route live read confidentiality (`Loopback.runProgram_liveRead_congr`).**
As `runProgram_read_congr`, for any `ReadRouteM.Of` including live `.watch` queries: when `lb₁` and
`lb₂` also share the same commit count (`lb₁.commits = lb₂.commits`, so every `.watch` sees the same
`Db.Version` and mints the same `LiveToken`) and every `.query` and `.watch` asked by `p` agrees
between `lb₁.db` and `lb₂.db`, `runProgram` returns the **exact same value**. -/
theorem runProgram_liveRead_congr {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {α : Type w} (lb₁ lb₂ : Loopback S E Cmd C A L)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (houtside : lb₁.outside = lb₂.outside)
    (hmint : lb₁.mint = lb₂.mint)
    (hcommits : lb₁.commits = lb₂.commits)
    (hmemory : lb₁.memory = lb₂.memory)
    (p : ReadRouteM.Of S E C A L α)
    (hagree : ReadQueriesAgree lb₁.now_ms
      (fun m q => lb₁.runQuery m lb₁.db q)
      (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter p) :
    (lb₁.runProgram (p.mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (p.mapCmd fun c => nomatch c)).2 :=
  runProgram_read_congr_aux lb₁ lb₂ hnow hrng hcall houtside hmint hmemory p (.inr hcommits)
    hagree

/-- **Live-query response congruence (`Loopback.live_congr`).**
When a live route's watched query `q` evaluates identically on `lb₁` and `lb₂` and `lb₁.commits =
lb₂.commits`, the program an endpoint runs for a `HandlerM.live` handler produces the exact same
answer, a store fault's included. -/
theorem live_congr {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type}
    (lb₁ lb₂ : Loopback S E Cmd C A L)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (houtside : lb₁.outside = lb₂.outside)
    (hmint : lb₁.mint = lb₂.mint)
    (hcommits : lb₁.commits = lb₂.commits)
    (hmemory : lb₁.memory = lb₂.memory)
    (page : Request) (q : Db.QueryM S E β)
    (k : Except E (β × LiveToken) → ReadHandlerM.Of S E C A L Response)
    (hq : lb₁.runQuery lb₁.moment lb₁.db q = lb₂.runQuery lb₂.moment lb₂.db q)
    (hnowatch : ∀ r, NoWatch (HandlerM.run (k r)))
    (hagree : ∀ r, ReadQueriesAgree lb₁.now_ms
      (fun m q' => lb₁.runQuery m lb₁.db q')
      (fun m q' => lb₂.runQuery m lb₂.db q') lb₁.rngCounter (HandlerM.run (k r)))
    (formatError : Request → Nat → String → Response) (request : Request) :
    (lb₁.runProgram ((HandlerM.answer (Cmd := Cmd) formatError request
      (HandlerM.live page q k)).mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram ((HandlerM.answer (Cmd := Cmd) formatError request
        (HandlerM.live page q k)).mapCmd fun c => nomatch c)).2 := by
  have hp : ∀ p : ReadHandlerM.Of S E C A L Response, NoWatch (HandlerM.run p) →
      ReadQueriesAgree lb₁.now_ms (fun m q' => lb₁.runQuery m lb₁.db q')
        (fun m q' => lb₂.runQuery m lb₂.db q') lb₁.rngCounter (HandlerM.run p) →
      (lb₁.runProgram ((HandlerM.answer (Cmd := Cmd) formatError request p).mapCmd
        fun c => nomatch c)).2 =
      (lb₂.runProgram ((HandlerM.answer (Cmd := Cmd) formatError request p).mapCmd
        fun c => nomatch c)).2 := fun p hw ha =>
    runProgram_read_congr lb₁ lb₂ hnow hrng hcall houtside hmint hmemory _
      (NoWatch.handlerAnswer _ _ hw) (ReadQueriesAgree.handlerAnswer _ _ ha)
  simp only [HandlerM.answer_eq, HandlerM.run_live, HandlerM.bindFrom]
  dsimp only [Db.Workflow.Of.mapCmd, runProgram_watch, answer]
  rw [← hq, ← hcommits]
  cases lb₁.runQuery lb₁.moment lb₁.db q with
  | ok a =>
    dsimp only [HandlerM.bindFrom, Db.Workflow.Of.mapCmd, runProgram_offload, evalOffload]
    rw [← hmint]
    let tok := lb₁.mint page.target (Db.Version.ofCount lb₁.commits) []
    exact hp (HandlerM.mk ((HandlerM.run (k (.ok (a, tok)))).map (Except.map tok.applyHeaders)))
      (NoWatch.map _ (hnowatch _)) (ReadQueriesAgree.map _ (hagree _))
  | aborted e => exact hp (k (.error e)) (hnowatch _) (hagree _)
  | failed _ => rfl
  | unknown _ => rfl

/-- The endpoint `Router.route` charges a sub-router rate limit to is one of the router's. -/
theorem _root_.Lanes.Http.Router.route_endpoint_mem {S E : Type} [Db.DbState S]
    {Cmd : Type → Type v} {C A : Type} {L : Type → Type} (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} (h : (router.route req).endpoint = some ep) :
    ep ∈ router.endpoints := by
  unfold Router.route at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hf : router.findEndpoint req with
        | none => simp [hf] at h
        | some hit =>
          obtain ⟨ep', prog⟩ := hit
          simp only [hf, Option.map_some, Option.some.injEq] at h
          exact h ▸ (Router.findEndpoint_mem router req hf).1

/-- **A send with no rate limit is the run of the router's handler.** When the router is one a
server starts on (`Router.subRoutersDistinct`) and neither it nor any mounted endpoint sets a
`RateLimitPolicy`, `send` stamps the arrival, prepares the request and
runs `Router.decide` of it: a theorem about a response starts from the handler, without unfolding
`send`. -/
theorem send_eq_execProgram {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (req : Request)
    (hdistinct : lb.router.subRoutersDistinct = true) (hrate : lb.router.rateLimit = none)
    (hsub : ∀ ep ∈ lb.router.endpoints, ep.rateLimit = none) :
    lb.send req = lb.execProgram (lb.router.decide (Router.prepareRequest
      { req with arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms })) := by
  unfold send Router.decide
  simp only [hdistinct, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrate,
    Router.prepareRequest_lowercaseHeaders]
  change (match lb.checkSubRateLimit (lb.router.route _).endpoint _ with
    | (subLim?, lb') =>
      match subLim? with
      | some resp => (lb', Cors.applyOpt lb'.router.cors _ resp)
      | none => lb'.execProgram (lb.router.route _).program) = _
  have hnone : ∀ r, lb.checkSubRateLimit (lb.router.route r).endpoint r = (none, lb) := fun r => by
    unfold checkSubRateLimit
    cases hep : (lb.router.route r).endpoint with
    | none => rfl
    | some ep => simp only [hsub ep (Router.route_endpoint_mem lb.router r hep)]
  rw [hnone]

/-- **A router a server does not start on serves nothing in `Loopback`**: every request is answered
`500`, and nothing changes. -/
theorem send_of_not_subRoutersDistinct {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (req : Request) (h : lb.router.subRoutersDistinct = false) :
    (lb.send req).1 = lb ∧ (lb.send req).2.status = 500 := by
  unfold send
  simp only [h, Bool.not_false, ↓reduceIte]
  exact ⟨trivial, rfl⟩

/-! ## Read confidentiality of a route (`Loopback.read_confidential`)

What one application's read route answers on two `Loopback` states, from the queries its handler
asks: the guard, the mounting, the sub-router's post-processing and `send` are the library's, so
a theorem about one route states only what its handler reads. -/

/-- The request a `Loopback` at `now_ms` decides when sent `req` (`send_eq_execProgram`): stamped
with the time it arrived unless it carries one, its header names lowercased, a multipart body
parsed. -/
def arriving (now_ms : Nat) (req : Request) : Request :=
  Router.prepareRequest
    { req with arrived_ms := if req.arrived_ms == 0 then now_ms else req.arrived_ms }

/-- **Two `Loopback` states serving `router` alike**: the same router, clock, random draw counter,
outside-call counter and handler, live-token minter, and process memory. Their stores, databases,
commit counts and id counters may differ, and a store may fail or not answer a query: what a
read-confidentiality theorem compares (`read_confidential`). A theorem about two states that
differ only in their databases can default it to `by constructor <;> rfl`. -/
structure Alike {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (lb₁ lb₂ : Loopback S E Cmd C A L) : Prop where
  router₁ : lb₁.router = router
  router₂ : lb₂.router = router
  now_ms : lb₁.now_ms = lb₂.now_ms
  rngCounter : lb₁.rngCounter = lb₂.rngCounter
  nextCall : lb₁.nextCall = lb₂.nextCall
  outside : lb₁.outside = lb₂.outside
  mint : lb₁.mint = lb₂.mint
  memory : lb₁.memory = lb₂.memory

/-- A fault a store may answer a read with in place of its outcome: the read did not take effect,
or it was not answered. -/
inductive ReadFault where
  | failed (why : Db.Failure)
  | unknown (why : String)

/-- What a store answers a read whose outcome by the query's semantics is `r`, faulting as `f`
says. -/
def ReadFault.answer {E β : Type} (f : Option ReadFault) (r : Except E β) : Db.Outcome E β :=
  match f with
  | some (.failed why) => .failed why
  | some (.unknown why) => .unknown why
  | none =>
    match r with
    | .ok a => .ok a
    | .error e => .aborted e

/-- **What a store faulting by a rule answers is an answer a store may give** (`RouteM.Answers`):
the read's outcome on a state, or the fault. -/
theorem ReadFault.answer_answers {S E β : Type} [Db.DbState S] (f : Option ReadFault)
    (q : Db.QueryM S E β) (m : Moment) (db : S) :
    RouteM.Answers q (ReadFault.answer f (q.runQuery m db)) := by
  rcases f with _ | (_ | _)
  · unfold ReadFault.answer
    cases h : q.runQuery m db with
    | ok a => exact ⟨m, db, h⟩
    | error e => exact ⟨m, db, h⟩
  · trivial
  · trivial

/-- **A `Loopback` built over the schema answers every read as a store may** (`RouteM.Answers`):
by the query's semantics on its database. -/
theorem ofSchema_runQuery_answers {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (runCmd : ∀ {β : Type}, Cmd β → Db.TxnM S E β) (init : S)
    (outside : Mem.Held (Rpc.Calls C A)) (memory : Mem.Kept L) (m : Moment) (db : S)
    (q : Db.QueryM S E β) :
    RouteM.Answers q ((Loopback.ofSchema router runCmd init outside memory).runQuery m db q) :=
  ReadFault.answer_answers none q m db

/-- When a store faults a read, by a rule of the moment, the query and the query's outcome by its
semantics on the store's database; `none` answers that outcome. -/
abbrev FaultRule (S E : Type) [Db.DbState S] : Type 1 :=
  ∀ {β : Type}, Moment → Db.QueryM S E β → Except E β → Option ReadFault

/-- The rule of a store that never faults, as `Loopback`'s default `runQuery`. -/
def neverFaults {S E : Type} [Db.DbState S] : FaultRule S E := fun _ _ _ => none

/-- A store that answers each read on its database by the query's semantics, faulting as `rule`
says: it may fail or not answer a read, by any rule of the moment, the query and its outcome, but
not by rows the query does not read, and it answers no read with another outcome. -/
def FaultsBy {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (rule : FaultRule S E) (lb : Loopback S E Cmd C A L) : Prop :=
  ∀ {β : Type} (m : Moment) (q : Db.QueryM S E β),
    lb.runQuery m lb.db q = ReadFault.answer (rule m q (q.runQuery m lb.db)) (q.runQuery m lb.db)

/-- Two stores that fault by one rule answer a read alike when its semantics does on their
databases. -/
theorem FaultsBy.runQuery_eq {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type}
    {rule : FaultRule S E} {lb₁ lb₂ : Loopback S E Cmd C A L} (h₁ : lb₁.FaultsBy rule)
    (h₂ : lb₂.FaultsBy rule) (m : Moment) (q : Db.QueryM S E β)
    (hq : q.runQuery m lb₁.db = q.runQuery m lb₂.db) :
    lb₁.runQuery m lb₁.db q = lb₂.runQuery m lb₂.db q := by
  rw [h₁, h₂, hq]

/-- A store that faults by a rule answers a read with a value only when the query's semantics
does. -/
theorem FaultsBy.ok {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type}
    {rule : FaultRule S E} {lb : Loopback S E Cmd C A L} (h : lb.FaultsBy rule) {m : Moment}
    {q : Db.QueryM S E β} {a : β} (hq : lb.runQuery m lb.db q = .ok a) : q.runQuery m lb.db = .ok a := by
  rw [h] at hq
  unfold ReadFault.answer at hq
  split at hq
  · cases hq
  · cases hq
  · split at hq <;> cases hq
    assumption

section ReadConfidential

variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

private theorem mapResponse_mapCmd_response {γ : Type} (g : Cache.Part → Response → Response)
    (t : γ → Response) (f : ∀ {β}, Db.NoCmd β → Cmd β) :
    ∀ p : ReadRouteM.Of S E C A L γ,
      RouteM.mapResponse g ((p.map fun x => RouteResult.response (t x)).mapCmd f) =
      (p.map fun x => RouteResult.response (g .whole (t x))).mapCmd f
  | .done _ => rfl
  | .query q k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd]
    exact congrArg (Db.Workflow.Of.query q) (funext fun o => mapResponse_mapCmd_response g t f (k o))
  | .watch q k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd]
    exact congrArg (Db.Workflow.Of.watch q) (funext fun o => mapResponse_mapCmd_response g t f (k o))
  | .txn c _ => nomatch c
  | .call req d k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd]
    exact congrArg (Db.Workflow.Of.call req d)
      (funext fun r => mapResponse_mapCmd_response g t f (k r))
  | .offload op k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd]
    exact congrArg (Db.Workflow.Of.offload op)
      (funext fun b => mapResponse_mapCmd_response g t f (k b))

private theorem mapCmd_response_bind_answer {γ : Type} (n : Nat) (t : γ → Response)
    (f : ∀ {β}, Db.NoCmd β → Cmd β) :
    ∀ p : ReadRouteM.Of S E C A L γ,
      ((p.map fun x => RouteResult.response (t x)).mapCmd f).bind (RouteResult.answer n) =
      (p.map t).mapCmd f
  | .done _ => rfl
  | .query q k => by
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.query q) (funext fun o => mapCmd_response_bind_answer n t f (k o))
  | .watch q k => by
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.watch q) (funext fun o => mapCmd_response_bind_answer n t f (k o))
  | .txn c _ => nomatch c
  | .call req d k => by
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.call req d)
      (funext fun r => mapCmd_response_bind_answer n t f (k r))
  | .offload op k => by
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.offload op)
      (funext fun b => mapCmd_response_bind_answer n t f (k b))

/-- What a read handler's program ends in, as its endpoint answers it after steps whose effects
are `e`: the handler's response, or the sub-router formatter's on a store fault. -/
private def answered (fmt : Request → Nat → String → Response) (request : Request) (e : Effects) :
    Except StoreFault Response → Response
  | .ok r => r
  | .error fault => fmt request (fault.after e).status (fault.after e).message

/-- The response program of a read handler, as its endpoint answers it. -/
private def answeredProgram (fmt : Request → Nat → String → Response) (request : Request)
    (m : ReadHandlerM.Of S E C A L Response) : ReadRouteM.Of S E C A L Response :=
  HandlerM.bindFrom .clean (HandlerM.run m) fun e r => .done (answered fmt request e r)

private theorem answer_eq_map_answered (fmt : Request → Nat → String → Response)
    (request : Request) (m : ReadHandlerM.Of S E C A L Response) :
    HandlerM.answer (Cmd := Cmd) fmt request m =
      (answeredProgram fmt request m).map fun x => RouteResult.response (id x) := by
  rw [HandlerM.answer_eq, answeredProgram, HandlerM.map_bindFrom]
  congr 1; funext e x; cases x <;> rfl

/-- On a request that changes nothing, the guard answers itself, runs the handler as whoever a
scheme that resolves without the database authenticates the request as (or as no one), or, on a
route that reads a credential, asks the scheme's query of the credential the request carries and
then answers itself or runs the handler as whoever the query's answer admits
(`guard_db_admits`). -/
private theorem guard_read_shape {U Cred Env : Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy)
    (authz : U → Bool) (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    (hget : ctx.request.method.isMutating = false) :
    (∃ resp, guard scheme authMode policy authz formatErr ctx extracted run = .done (.response resp)) ∨
    (∃ auth, (∀ u, auth = some u → scheme.resolvePure extracted = some u) ∧
      guard scheme authMode policy authz formatErr ctx extracted run =
        RouteM.mapResponse (fun _ => finalizeResponse scheme policy ctx) (run auth)) ∨
    (∃ q raw k, scheme.resolve = .db q ∧ authMode ≠ .anon ∧ extracted = some raw ∧
      guard scheme authMode policy authz formatErr ctx extracted run =
        .query (q raw.user raw.source) k ∧
      ∀ o, (∃ resp, k o = .done (.response resp)) ∨
        (∃ auth, (∀ u, auth = some u → raw.resolved o = some u) ∧
          k o = RouteM.mapResponse (fun _ => finalizeResponse scheme policy ctx) (run auth))) := by
  cases hr : scheme.resolve with
  | db q =>
    rcases guard_db_admits scheme authMode policy authz formatErr ctx extracted run hr with
      h | h | ⟨raw, k, hanon, hraw, hg, hk⟩
    · exact .inl h
    · exact .inr (.inl ⟨none, (fun _ h => nomatch h), h⟩)
    · exact .inr (.inr ⟨q, raw, k, rfl, hanon, hraw, hg, hk⟩)
  | pure toUser =>
    have hcheck : (∃ resp, guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
          .done (.response resp)) ∨
        (∃ auth, (∀ u, auth = some u → scheme.resolvePure extracted = some u) ∧
          guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
            RouteM.mapResponse (fun _ => finalizeResponse scheme policy ctx) (run auth)) := by
      unfold guard.checkAuth AuthScheme.resolvePure
      simp only [hget, Bool.and_false, hr]
      split
      · exact .inl ⟨_, rfl⟩
      · cases extracted.bind (·.narrow toUser) with
        | none => exact .inr ⟨none, fun _ h => h, rfl⟩
        | some u =>
          dsimp only
          by_cases hz : authz u.user = true
          · exact .inr ⟨some u, fun _ h => h, by rw [hz]; rfl⟩
          · exact .inl ⟨_, by rw [Bool.not_eq_true] at hz; rw [hz]; rfl⟩
    unfold guard
    split
    · split
      · exact .inl ⟨_, rfl⟩
      · exact hcheck.imp_right Or.inl
    · exact hcheck.imp_right Or.inl

private theorem RouteM.mapResponse_query {β : Type} (q : Db.QueryM S E β)
    (k : Db.Outcome E β → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) (f : Cache.Part → Response → Response) :
    RouteM.mapResponse f (Db.Workflow.Of.query q k) =
      Db.Workflow.Of.query q fun o => RouteM.mapResponse f (k o) := rfl

private theorem execProgram_query {β : Type} (lb : Loopback S E Cmd C A L) (q : Db.QueryM S E β)
    (k : Db.Outcome E β → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    lb.execProgram (Db.Workflow.Of.query q k) = lb.execProgram (k (lb.runQuery lb.moment lb.db q)) :=
  rfl

private theorem read_confidential_aux {U Env Cred α β : Type}
    {router : Router S E Cmd C A L} {lb₁ lb₂ : Loopback S E Cmd C A L} (alike : Alike router lb₁ lb₂)
    {sub : SubRouter S E Cmd U Env C A Cred L} {name : String} {route : Route α β}
    {access : Access U} {handle : In U Env α β access → ReadHandlerM.Of S E C A L Response}
    {policy : Option RoutePolicy} {hmethodOk : route.method = .get ∨ route.method = .head}
    (hmem : sub.mountEndpoint (.read name route access handle policy hmethodOk) ∈ router.endpoints)
    (a : α) (req : Request) (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hhandle : ∀ (auth : Option (AuthenticatedAs U)) (b : β) (cap : access.Cap),
      (∀ u, auth = some u → sub.auth.admittedBy (fun q => lb₁.runQuery lb₁.moment lb₁.db q)
        (arriving lb₁.now_ms req) = some u) →
      access.resolve auth = .ok cap →
      (NoWatch (HandlerM.run (handle
        { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
          captures := a, params := b, me := cap })) ∨ lb₁.commits = lb₂.commits) ∧
      ReadQueriesAgree lb₁.now_ms (fun m q => lb₁.runQuery m lb₁.db q)
        (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter
        (HandlerM.run (handle
          { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
            captures := a, params := b, me := cap })))
    (hget : route.method = .get)
    (hscheme : ∀ q raw, access.readMode ≠ .anon → sub.auth.resolve = .db q →
      sub.auth.extract (arriving lb₁.now_ms req) = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source))
    (hdisj : router.routesDisjoint = true)
    (hrate : router.rateLimit = none)
    (hsubRate : (router.endpoints.all (·.rateLimit.isNone)) = true) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hsend : ∀ lb : Loopback S E Cmd C A L, lb.router = router → lb.now_ms = lb₁.now_ms →
      (lb.send req).2 = (lb.execProgram (router.decide (arriving lb₁.now_ms req))).2 := by
    intro lb hr hn
    subst hr
    rw [send_eq_execProgram lb req (Router.subRoutersDistinct_of_routesDisjoint hdisj) hrate
      fun ep hep => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hsubRate ep hep), hn]
    rfl
  have hmoment : lb₂.moment = lb₁.moment := by
    simp only [moment, alike.now_ms, alike.rngCounter]
  rw [hsend lb₁ alike.router₁ rfl, hsend lb₂ alike.router₂ alike.now_ms.symm]
  obtain ⟨hpm, hpp, -, -⟩ := Router.prepareRequest_get
    { req with arrived_ms := if req.arrived_ms == 0 then lb₁.now_ms else req.arrived_ms }
    (hmethod.trans hget)
  change (arriving lb₁.now_ms req).method = _ at hpm
  change (arriving lb₁.now_ms req).path = _ at hpp
  generalize arriving lb₁.now_ms req = preq at hhandle hscheme hpm hpp ⊢
  rw [router.decide_read_link sub name route access handle policy hmethodOk a preq hdisj hmem
    (hpm.trans hget.symm) (hpp.trans hpath)]
  dsimp only
  have hmut : (sub.auth.context router.proxy preq sub.env).request.method.isMutating = false := by
    rw [show (sub.auth.context router.proxy preq sub.env).request.method = .get from hpm]; rfl
  have hpureAuth : ∀ u, sub.auth.resolvePure (sub.auth.extract preq) = some u →
      sub.auth.admittedBy (fun q => lb₁.runQuery lb₁.moment lb₁.db q) preq = some u := by
    intro u h
    unfold AuthScheme.resolvePure at h
    unfold AuthScheme.admittedBy AuthScheme.authenticate AuthScheme.resolvePure
    split <;> simp_all
  obtain ⟨resp, hg⟩ | ⟨auth, hauth, hg⟩ | ⟨q, raw, k, hq, hanon, hraw, hg, hk⟩ :=
    guard_read_shape sub.auth access.readMode
      ((policy.or sub.defaultPolicy).getD {}) access.authz sub.formatError
      (sub.auth.context router.proxy preq sub.env) (sub.auth.extract preq) _ hmut
  · rw [hg]
    cases router.cors <;> rfl
  · rw [hg]
    cases hres : access.resolve auth with
    | error e => cases router.cors <;> rfl
    | ok cap =>
      cases route.query.parse preq.query with
      | error msg => cases router.cors <;> rfl
      | ok b =>
        obtain ⟨hnw, hag⟩ := hhandle auth b cap (fun u h => hpureAuth u (hauth u h)) hres
        dsimp only
        rw [answer_eq_map_answered]
        cases router.cors <;>
        · dsimp only [RouteM.Of.mapResponse, execProgram]
          repeat rw [mapResponse_mapCmd_response]
          rw [mapCmd_response_bind_answer, mapCmd_response_bind_answer]
          exact runProgram_read_congr_aux lb₁ lb₂ alike.now_ms alike.rngCounter alike.nextCall
            alike.outside alike.mint alike.memory _
            (hnw.imp_left fun h => NoWatch.map _ (NoWatch.bindFrom h fun _ _ => trivial))
            (ReadQueriesAgree.map _ (ReadQueriesAgree.bindFrom hag fun _ _ _ => trivial))
  · -- The scheme's query, answered alike by both stores; then the guard as it answers.
    have hsame : lb₂.runQuery lb₂.moment lb₂.db (q raw.user raw.source) =
        lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) := by
      rw [hmoment]; exact (hscheme q raw hanon hq hraw).symm
    have hwith : ∀ u, raw.resolved (lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source)) = some u →
        sub.auth.admittedBy (fun q => lb₁.runQuery lb₁.moment lb₁.db q) preq = some u := by
      intro u h
      unfold AuthScheme.admittedBy
      rw [hq, hraw]
      exact h
    rw [hg]
    cases router.cors <;> dsimp only <;>
      simp only [RouteM.mapResponse_query, execProgram_query, hsame] <;>
      rcases hk (lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source)) with
        ⟨resp, hd⟩ | ⟨auth, hauth, hrun⟩ <;>
      first
      | (rw [hd]; rfl)
      | rw [hrun]
        cases hres : access.resolve auth with
        | error e => rfl
        | ok cap =>
          cases route.query.parse preq.query with
          | error msg => rfl
          | ok b =>
            obtain ⟨hnw, hag⟩ := hhandle auth b cap (fun u h => hwith u (hauth u h)) hres
            dsimp only
            rw [answer_eq_map_answered]
            dsimp only [RouteM.Of.mapResponse, execProgram]
            repeat rw [mapResponse_mapCmd_response]
            rw [mapCmd_response_bind_answer, mapCmd_response_bind_answer]
            exact runProgram_read_congr_aux lb₁ lb₂ alike.now_ms alike.rngCounter alike.nextCall
              alike.outside alike.mint alike.memory _
              (hnw.imp_left fun h => NoWatch.map _ (NoWatch.bindFrom h fun _ _ => trivial))
              (ReadQueriesAgree.map _ (ReadQueriesAgree.bindFrom hag fun _ _ _ => trivial))

/-- **Read confidentiality of a route (`Loopback.read_confidential`).** Two `Loopback` states
serving `router` alike (`Alike`) answer a `GET` of a non-live `Endpoint.read` route of it alike,
whatever else differs between their databases and their stores, failing or not, when the
sub-router's scheme, if it resolves the request's credential against the database, has its query
answered alike by both stores, and, for whoever the request is let in as
(`AuthScheme.admittedBy`, by the first store's answers), the route's handler asks no live
query and each query it asks has the same outcome on both stores. The router is one a server
starts on (`routesDisjoint`), with no rate limit; the defaults prove these of a router that has
them, and the scheme's hypothesis of a scheme that resolves without the database. -/
theorem read_confidential {U Env Cred α β : Type}
    {router : Router S E Cmd C A L} {lb₁ lb₂ : Loopback S E Cmd C A L} (alike : Alike router lb₁ lb₂)
    {sub : SubRouter S E Cmd U Env C A Cred L} {name : String} {route : Route α β}
    {access : Access U} {handle : In U Env α β access → ReadHandlerM.Of S E C A L Response}
    {policy : Option RoutePolicy} {hmethodOk : route.method = .get ∨ route.method = .head}
    (hmem : sub.mountEndpoint (.read name route access handle policy hmethodOk) ∈ router.endpoints)
    (a : α) (req : Request) (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hhandle : ∀ (auth : Option (AuthenticatedAs U)) (b : β) (cap : access.Cap),
      (∀ u, auth = some u → sub.auth.admittedBy (fun q => lb₁.runQuery lb₁.moment lb₁.db q)
        (arriving lb₁.now_ms req) = some u) →
      access.resolve auth = .ok cap →
      NoWatch (HandlerM.run (handle
        { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
          captures := a, params := b, me := cap })) ∧
      ReadQueriesAgree lb₁.now_ms (fun m q => lb₁.runQuery m lb₁.db q)
        (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter
        (HandlerM.run (handle
          { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
            captures := a, params := b, me := cap })))
    (hget : route.method = .get := by rfl)
    (hscheme : ∀ q raw, access.readMode ≠ .anon → sub.auth.resolve = .db q →
      sub.auth.extract (arriving lb₁.now_ms req) = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by intro _ _ _ h; cases h)
    (hdisj : router.routesDisjoint = true := by rfl)
    (hrate : router.rateLimit = none := by rfl)
    (hsubRate : (router.endpoints.all (·.rateLimit.isNone)) = true := by rfl) :
    (lb₁.send req).2 = (lb₂.send req).2 :=
  read_confidential_aux alike hmem a req hmethod hpath
    (fun auth b cap hauth hres =>
      let ⟨hnw, hag⟩ := hhandle auth b cap hauth hres
      ⟨.inl hnw, hag⟩)
    hget hscheme hdisj hrate hsubRate

/-- **Read confidentiality of a live route (`Loopback.liveRead_confidential`).** As
`read_confidential`, for an `Endpoint.read` route whose handler may ask live `.watch` queries
(`HandlerM.live`, `HandlerM.liveTotal`): when `lb₁` and `lb₂` serve `router` alike (`Alike`) and
share the same commit count (`lb₁.commits = lb₂.commits`, so their minted `LiveToken`s match),
and every query or watched query the route asks has the same outcome on both stores, `Loopback.send`
produces the exact same `Http.Response`. -/
theorem liveRead_confidential {U Env Cred α β : Type}
    {router : Router S E Cmd C A L} {lb₁ lb₂ : Loopback S E Cmd C A L} (alike : Alike router lb₁ lb₂)
    (hcommits : lb₁.commits = lb₂.commits)
    {sub : SubRouter S E Cmd U Env C A Cred L} {name : String} {route : Route α β}
    {access : Access U} {handle : In U Env α β access → ReadHandlerM.Of S E C A L Response}
    {policy : Option RoutePolicy} {hmethodOk : route.method = .get ∨ route.method = .head}
    (hmem : sub.mountEndpoint (.read name route access handle policy hmethodOk) ∈ router.endpoints)
    (a : α) (req : Request) (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hhandle : ∀ (auth : Option (AuthenticatedAs U)) (b : β) (cap : access.Cap),
      (∀ u, auth = some u → sub.auth.admittedBy (fun q => lb₁.runQuery lb₁.moment lb₁.db q)
        (arriving lb₁.now_ms req) = some u) →
      access.resolve auth = .ok cap →
      ReadQueriesAgree lb₁.now_ms (fun m q => lb₁.runQuery m lb₁.db q)
        (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter
        (HandlerM.run (handle
          { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
            captures := a, params := b, me := cap })))
    (hget : route.method = .get := by rfl)
    (hscheme : ∀ q raw, access.readMode ≠ .anon → sub.auth.resolve = .db q →
      sub.auth.extract (arriving lb₁.now_ms req) = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by intro _ _ _ h; cases h)
    (hdisj : router.routesDisjoint = true := by rfl)
    (hrate : router.rateLimit = none := by rfl)
    (hsubRate : (router.endpoints.all (·.rateLimit.isNone)) = true := by rfl) :
    (lb₁.send req).2 = (lb₂.send req).2 :=
  read_confidential_aux alike hmem a req hmethod hpath
    (fun auth b cap hauth hres => ⟨.inr hcommits, hhandle auth b cap hauth hres⟩)
    hget hscheme hdisj hrate hsubRate

end ReadConfidential

/-! ## SQL-level read confidentiality bridge (`Loopback.runProgram_read_sql_congr`, `Loopback.read_confidential_sql`)

Composes `DbM.runQueryViaSql_eq_runQuery` with `Loopback.runProgram_read_congr` and
`Loopback.read_confidential`, giving applications a single `DbState.Stores raw db` theorem:
running a read route's SQL queries on two represented SQL databases whose typed views agree on
the route's read set produces the exact same `Http.Response`. -/

section SqlBridge

/-- Execute a `QueryM` against a raw `Sql.State` via `DbM.runQueryViaSql`, translating its result
into a `Db.Outcome` (`.ok`, `.aborted`, or `.failed (.refused msg)` on SQL refusal). -/
def runQuerySql {S E : Type} [Db.DbState S] (raw : Db.Sql.State) :
    ∀ {β : Type}, Moment → S → Db.QueryM S E β → Db.Outcome E β :=
  fun m _ q =>
    match q.runQueryViaSql m raw with
    | .ok a => .ok a
    | .error (.aborted e) => .aborted e
    | .error (.sql msg) => .failed (.refused msg)

/-- A `Loopback` whose `runQuery` executes every query as SQL against `raw : Db.Sql.State` via
`DbM.runQueryViaSql`. -/
def RunsQueryViaSql {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (raw : Db.Sql.State) (lb : Loopback S E Cmd C A L) : Prop :=
  ∀ {β : Type} (m : Moment) (q : Db.QueryM S E β),
    lb.runQuery m lb.db q = runQuerySql raw m lb.db q

/-- On a raw SQL database storing `db`, any unrefused `QueryM` run via `runQuerySql` gives the
exact same `Db.Outcome` as its typed `DbM.runQuery` semantics (`DbM.runQueryViaSql_eq_runQuery`). -/
theorem runQuerySql_eq_runQuery {S E β : Type} [Db.DbState S]
    {raw : Db.Sql.State} {db : S} (hr : Db.DbState.Stores raw db)
    (m : Moment) (q : Db.QueryM S E β)
    (href : q.refused m (fun _ => 0) 0 db = false) :
    runQuerySql raw m db q = ReadFault.answer none (q.runQuery m db) := by
  have h := Db.DbM.runQueryViaSql_eq_runQuery q m db raw hr
  simp only [href, Bool.false_eq_true, ↓reduceIte] at h
  unfold runQuerySql ReadFault.answer
  rw [h]
  cases q.runQuery m db <;> rfl

/-- Every `.query` (or `.watch`) asked by `p` at `now_ms` and `rng` is unrefused by SQL execution
(`DbM.refused = false`) on `db`. -/
def ReadQueriesUnrefused {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    (now_ms : Nat) (db : S) : Nat → ReadRouteM.Of S E C A L α → Prop
  | _, .done _ => True
  | rng, .query q k =>
    let m : Moment := { now_ms, seed := UInt64.ofNat rng }
    q.refused m (fun _ => 0) 0 db = false ∧
      ReadQueriesUnrefused now_ms db rng (k (ReadFault.answer none (q.runQuery m db)))
  | rng, .watch q k =>
    let m : Moment := { now_ms, seed := UInt64.ofNat rng }
    q.refused m (fun _ => 0) 0 db = false ∧
      ∀ v spans, ReadQueriesUnrefused now_ms db rng (k (match ReadFault.answer none (q.runQuery m db) with
        | .ok a => .ok (a, v, spans)
        | .aborted e => .aborted e
        | .failed why => .failed why
        | .unknown why => .unknown why))
  | _, .txn c _ => nomatch c
  | rng, .call _ _ k => ∀ r, ReadQueriesUnrefused now_ms db rng (k r)
  | rng, .offload (.randomBytes n) k =>
    ∀ (b : { b : ByteArray // b.size = n }), ReadQueriesUnrefused now_ms db (rng + 1) (k b)
  | rng, .offload (.liveToken ..) k => ∀ tok, ReadQueriesUnrefused now_ms db rng (k tok)
  | rng, .offload (.compute f) k => ReadQueriesUnrefused now_ms db rng (k (f ()))
  | rng, .offload (.mem _) k => ∀ b, ReadQueriesUnrefused now_ms db rng (k b)

/-- Lifting typed `ReadQueriesAgree` over `DbM.runQuery` to SQL execution (`runQuerySql`) on any
two represented SQL databases (`DbState.Stores`) when every query asked by `p` is unrefused on
both typed views. -/
theorem ReadQueriesAgree.of_sql {S E C A : Type} {L : Type → Type} [Db.DbState S] {α : Type w}
    {now_ms : Nat} {raw₁ raw₂ : Db.Sql.State} {db₁ db₂ : S}
    (hr₁ : Db.DbState.Stores raw₁ db₁) (hr₂ : Db.DbState.Stores raw₂ db₂)
    {rng : Nat} {p : ReadRouteM.Of S E C A L α}
    (href₁ : ReadQueriesUnrefused now_ms db₁ rng p)
    (href₂ : ReadQueriesUnrefused now_ms db₂ rng p)
    (hagree : ReadQueriesAgree now_ms
      (fun m q => ReadFault.answer none (q.runQuery m db₁))
      (fun m q => ReadFault.answer none (q.runQuery m db₂)) rng p) :
    ReadQueriesAgree now_ms (fun m q => runQuerySql raw₁ m db₁ q)
      (fun m q => runQuerySql raw₂ m db₂ q) rng p := by
  induction p generalizing rng with
  | done _ => trivial
  | txn c _ => exact nomatch c
  | query q k ih =>
    obtain ⟨hrq₁, hk₁⟩ := href₁
    obtain ⟨hrq₂, hk₂⟩ := href₂
    obtain ⟨hag, hkg⟩ := hagree
    have h₁ := runQuerySql_eq_runQuery hr₁ { now_ms, seed := UInt64.ofNat rng } q hrq₁
    have h₂ := runQuerySql_eq_runQuery hr₂ { now_ms, seed := UInt64.ofNat rng } q hrq₂
    refine ⟨by dsimp only; rw [h₁, h₂]; exact hag, ?_⟩
    dsimp only at hag hkg ⊢
    rw [h₁]
    exact ih _ hk₁ (hag ▸ hk₂) hkg
  | watch q k ih =>
    obtain ⟨hrq₁, hk₁⟩ := href₁
    obtain ⟨hrq₂, hk₂⟩ := href₂
    obtain ⟨hag, hkg⟩ := hagree
    have h₁ := runQuerySql_eq_runQuery hr₁ { now_ms, seed := UInt64.ofNat rng } q hrq₁
    have h₂ := runQuerySql_eq_runQuery hr₂ { now_ms, seed := UInt64.ofNat rng } q hrq₂
    refine ⟨by dsimp only; rw [h₁, h₂]; exact hag, fun v spans => ?_⟩
    dsimp only at hag hkg ⊢
    rw [h₁]
    exact ih _ (hk₁ v spans) (hag ▸ hk₂ v spans) (hkg v spans)
  | call _ _ _ ih => exact fun r => ih r (href₁ r) (href₂ r) (hagree r)
  | offload op _ ih =>
    cases op with
    | randomBytes _ => exact fun b => ih b (href₁ b) (href₂ b) (hagree b)
    | liveToken _ _ _ => exact fun tok => ih tok (href₁ tok) (href₂ tok) (hagree tok)
    | compute _ => exact ih _ href₁ href₂ hagree
    | mem _ => exact fun b => ih b (href₁ b) (href₂ b) (hagree b)

/-- **SQL-level per-program read confidentiality (`Loopback.runProgram_read_sql_congr`).**
Composes `DbM.runQueryViaSql_eq_runQuery` with `Loopback.runProgram_read_congr`: when `lb₁` and
`lb₂` execute queries as SQL against `raw₁` and `raw₂` storing `lb₁.db` and `lb₂.db`
(`DbState.Stores`), and every unrefused query asked by non-live read program `p` agrees on the
typed views `lb₁.db` and `lb₂.db`, `runProgram` returns the exact same value. -/
theorem runProgram_read_sql_congr {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {α : Type w} (lb₁ lb₂ : Loopback S E Cmd C A L)
    {raw₁ raw₂ : Db.Sql.State}
    (hr₁ : Db.DbState.Stores raw₁ lb₁.db) (hr₂ : Db.DbState.Stores raw₂ lb₂.db)
    (hsql₁ : lb₁.RunsQueryViaSql raw₁) (hsql₂ : lb₂.RunsQueryViaSql raw₂)
    (hnow : lb₁.now_ms = lb₂.now_ms)
    (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall)
    (houtside : lb₁.outside = lb₂.outside)
    (hmint : lb₁.mint = lb₂.mint)
    (hmemory : lb₁.memory = lb₂.memory)
    (p : ReadRouteM.Of S E C A L α)
    (hnowatch : NoWatch p)
    (href₁ : ReadQueriesUnrefused lb₁.now_ms lb₁.db lb₁.rngCounter p)
    (href₂ : ReadQueriesUnrefused lb₁.now_ms lb₂.db lb₁.rngCounter p)
    (hagree : ReadQueriesAgree lb₁.now_ms
      (fun m q => ReadFault.answer none (q.runQuery m lb₁.db))
      (fun m q => ReadFault.answer none (q.runQuery m lb₂.db)) lb₁.rngCounter p) :
    (lb₁.runProgram (p.mapCmd fun c => nomatch c)).2 =
      (lb₂.runProgram (p.mapCmd fun c => nomatch c)).2 := by
  have hq₁ : (fun {β} m (q : Db.QueryM S E β) => lb₁.runQuery m lb₁.db q) =
      (fun {β} m (q : Db.QueryM S E β) => runQuerySql raw₁ m lb₁.db q) := by
    funext β m q; exact hsql₁ m q
  have hq₂ : (fun {β} m (q : Db.QueryM S E β) => lb₂.runQuery m lb₂.db q) =
      (fun {β} m (q : Db.QueryM S E β) => runQuerySql raw₂ m lb₂.db q) := by
    funext β m q; exact hsql₂ m q
  refine runProgram_read_congr lb₁ lb₂ hnow hrng hcall houtside hmint hmemory p hnowatch ?_
  rw [hq₁, hq₂]
  exact ReadQueriesAgree.of_sql hr₁ hr₂ href₁ href₂ hagree

/-- **SQL-level route read confidentiality (`Loopback.read_confidential_sql`).**
Composes `DbM.runQueryViaSql_eq_runQuery` with `Loopback.read_confidential`: given two `Alike`
`Loopback` states executing queries as SQL against raw SQL databases `raw₁` and `raw₂` storing
typed views `lb₁.db` and `lb₂.db` (`DbState.Stores`), if the route's scheme query (if any) and
handler queries are unrefused and agree on the typed views `lb₁.db` and `lb₂.db`, then
`Loopback.send` produces the **exact same `Http.Response`**. -/
theorem read_confidential_sql {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {U Env Cred α β : Type}
    {router : Router S E Cmd C A L} {lb₁ lb₂ : Loopback S E Cmd C A L} (alike : Alike router lb₁ lb₂)
    {raw₁ raw₂ : Db.Sql.State}
    (hr₁ : Db.DbState.Stores raw₁ lb₁.db) (hr₂ : Db.DbState.Stores raw₂ lb₂.db)
    (hsql₁ : lb₁.RunsQueryViaSql raw₁) (hsql₂ : lb₂.RunsQueryViaSql raw₂)
    {sub : SubRouter S E Cmd U Env C A Cred L} {name : String} {route : Route α β}
    {access : Access U} {handle : In U Env α β access → ReadHandlerM.Of S E C A L Response}
    {policy : Option RoutePolicy} {hmethodOk : route.method = .get ∨ route.method = .head}
    (hmem : sub.mountEndpoint (.read name route access handle policy hmethodOk) ∈ router.endpoints)
    (a : α) (req : Request) (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hhandle : ∀ (auth : Option (AuthenticatedAs U)) (b : β) (cap : access.Cap),
      (∀ u, auth = some u →
        sub.auth.admittedBy (fun q => ReadFault.answer none (q.runQuery lb₁.moment lb₁.db))
          (arriving lb₁.now_ms req) = some u) →
      access.resolve auth = .ok cap →
      NoWatch (HandlerM.run (handle
        { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
          captures := a, params := b, me := cap })) ∧
      ReadQueriesUnrefused lb₁.now_ms lb₁.db lb₁.rngCounter (HandlerM.run (handle
        { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
          captures := a, params := b, me := cap })) ∧
      ReadQueriesUnrefused lb₁.now_ms lb₂.db lb₁.rngCounter (HandlerM.run (handle
        { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
          captures := a, params := b, me := cap })) ∧
      ReadQueriesAgree lb₁.now_ms
        (fun m q => ReadFault.answer none (q.runQuery m lb₁.db))
        (fun m q => ReadFault.answer none (q.runQuery m lb₂.db)) lb₁.rngCounter
        (HandlerM.run (handle
          { sub.auth.context router.proxy (arriving lb₁.now_ms req) sub.env with
            captures := a, params := b, me := cap })))
    (hget : route.method = .get := by rfl)
    (hscheme : ∀ q raw, access.readMode ≠ .anon → sub.auth.resolve = .db q →
      sub.auth.extract (arriving lb₁.now_ms req) = some raw →
      (q raw.user raw.source).refused lb₁.moment (fun _ => 0) 0 lb₁.db = false ∧
      (q raw.user raw.source).refused lb₁.moment (fun _ => 0) 0 lb₂.db = false ∧
      (q raw.user raw.source).runQuery lb₁.moment lb₁.db =
        (q raw.user raw.source).runQuery lb₁.moment lb₂.db := by intro _ _ _ h; cases h)
    (hdisj : router.routesDisjoint = true := by rfl)
    (hrate : router.rateLimit = none := by rfl)
    (hsubRate : (router.endpoints.all (·.rateLimit.isNone)) = true := by rfl) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hq₁ : (fun {γ} m (q : Db.QueryM S E γ) => lb₁.runQuery m lb₁.db q) =
      (fun {γ} m (q : Db.QueryM S E γ) => runQuerySql raw₁ m lb₁.db q) := by
    funext γ m q; exact hsql₁ m q
  have hq₂ : (fun {γ} m (q : Db.QueryM S E γ) => lb₂.runQuery m lb₂.db q) =
      (fun {γ} m (q : Db.QueryM S E γ) => runQuerySql raw₂ m lb₂.db q) := by
    funext γ m q; exact hsql₂ m q
  have hschemeSql : ∀ q raw, access.readMode ≠ .anon → sub.auth.resolve = .db q →
      sub.auth.extract (arriving lb₁.now_ms req) = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by
    intro q raw hanon hdb hraw
    obtain ⟨href₁, href₂, hqeq⟩ := hscheme q raw hanon hdb hraw
    rw [hsql₁, hsql₂, runQuerySql_eq_runQuery hr₁ _ _ href₁,
      runQuerySql_eq_runQuery hr₂ _ _ href₂, hqeq]
  refine read_confidential alike hmem a req hmethod hpath (fun auth b cap hauth hres => ?_)
    hget hschemeSql hdisj hrate hsubRate
  by_cases hanon : access.readMode = .anon
  · have hnone : access.resolve none = .ok cap := by
      cases access with
      | anon => cases cap; rfl
      | optional | required | role _ => simp [Access.readMode, Access.authMode] at hanon
    obtain ⟨hnw, href₁, href₂, hag⟩ := hhandle none b cap (fun _ h => nomatch h) hnone
    refine ⟨hnw, ?_⟩
    rw [hq₁, hq₂]
    exact ReadQueriesAgree.of_sql hr₁ hr₂ href₁ href₂ hag
  · have hauthTyped : ∀ u, auth = some u →
        sub.auth.admittedBy (fun q => ReadFault.answer none (q.runQuery lb₁.moment lb₁.db))
          (arriving lb₁.now_ms req) = some u := by
      intro u hu
      have hadm := hauth u hu
      cases hdb : sub.auth.resolve with
      | pure toUser =>
        unfold AuthScheme.admittedBy AuthScheme.authenticate AuthScheme.resolvePure at hadm ⊢
        simpa [hdb] using hadm
      | db q =>
        rw [AuthScheme.admittedBy_db hdb] at hadm ⊢
        obtain ⟨raw, hraw, hres'⟩ := Option.bind_eq_some_iff.mp hadm
        rw [hraw, Option.bind_some]
        obtain ⟨href₁, _, _⟩ := hscheme q raw hanon hdb hraw
        rw [hsql₁, runQuerySql_eq_runQuery hr₁ _ _ href₁] at hres'
        exact hres'
    obtain ⟨hnw, href₁, href₂, hag⟩ := hhandle auth b cap hauthTyped hres
    refine ⟨hnw, ?_⟩
    rw [hq₁, hq₂]
    exact ReadQueriesAgree.of_sql hr₁ hr₂ href₁ href₂ hag

end SqlBridge

end Loopback

end Lanes.Http
