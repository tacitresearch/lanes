/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Data.Rpc
public import Lanes.Db.DbM
public import Lanes.Db.Version

/-! A program: a short sequence of queries, live queries, transactions, outside calls and offloaded operations, which a crash may stop between any two; one step (`Workflow.Of.step`) and one fold (`Workflow.Of.fold`) for every interpreter. -/

@[expose] public section

namespace Lanes.Db

universe u v v' w w' r r' r'' x

/-- Uninhabited command family for read-only route programs (`Http.Endpoint.read`) and store-less
or read-only applications (`App.Writes.unit`). -/
inductive NoCmd : Type → Type where

instance : Lanes.CmdKind NoCmd where
  cmdKind c := nomatch c

/-- A program over queries `Q`, commands `Cmd` and offloaded operations `Op`: its outside calls ask
`C` and are answered `A`, and it ends with `R`. What it holds between steps is process memory,
lost in a crash. -/
inductive Workflow.Of (Q : Type → Type u) (Cmd : Type → Type v) (Op : Type → Type w) (E C A : Type) (R : Type r) :
    Type (max 1 u v w r) where
  | done (result : R)
  | query {β : Type} (q : Q β) (k : Outcome E β → Workflow.Of Q Cmd Op E C A R)
  | txn {β : Type} (c : Cmd β) (k : Outcome E β → Workflow.Of Q Cmd Op E C A R)
  | watch {β : Type} (q : Q β) (k : Outcome E (β × Version × List Span) → Workflow.Of Q Cmd Op E C A R)
  | call (request : C) (deadline_ms : Nat) (k : Rpc.Reply A → Workflow.Of Q Cmd Op E C A R)
  | offload {β : Type} (op : Op β) (k : β → Workflow.Of Q Cmd Op E C A R)

/-- What a program asks of the world, indexed by the answer it takes. -/
inductive Workflow.Ask (Q : Type → Type u) (Cmd : Type → Type v) (Op : Type → Type w) (E C A : Type) :
    Type → Type (max 1 u v w) where
  | query {β : Type} (q : Q β) : Workflow.Ask Q Cmd Op E C A (Outcome E β)
  | txn {β : Type} (c : Cmd β) : Workflow.Ask Q Cmd Op E C A (Outcome E β)
  | watch {β : Type} (q : Q β) : Workflow.Ask Q Cmd Op E C A (Outcome E (β × Version × List Span))
  | call (request : C) (deadline_ms : Nat) : Workflow.Ask Q Cmd Op E C A (Rpc.Reply A)
  | offload {β : Type} (op : Op β) : Workflow.Ask Q Cmd Op E C A β

/-- No offloaded operation. -/
abbrev NoOp : Type → Type := fun _ => Empty

/-- The program of a task over database `S`: its outside calls ask `Q` and are answered `A`, and
it ends with `R`. -/
abbrev Workflow (S : Type) [DbState S] (E Q A R : Type) : Type 1 :=
  Workflow.Of (QueryM S E) (TxnM S E) NoOp E Q A R

/-- What a program asks, with its local operation mapped through `f`: what a program mapped by
`Workflow.Of.mapOp f` asks at the same step. -/
def Workflow.Ask.mapOp {Q : Type → Type u} {Cmd : Type → Type v} {Op : Type → Type w}
    {Op' : Type → Type w'} {E C A : Type} (f : ∀ {β : Type}, Op β → Op' β) {γ : Type} :
    Workflow.Ask Q Cmd Op E C A γ → Workflow.Ask Q Cmd Op' E C A γ
  | .query q => .query q
  | .txn c => .txn c
  | .watch q => .watch q
  | .call request deadline_ms => .call request deadline_ms
  | .offload op => .offload (f op)

namespace Workflow.Of

variable {Q : Type → Type u} {Cmd : Type → Type v} {Op : Type → Type w} {E C A : Type}

/-- The one step of every program: its result, or what it asks next and how it goes on from each
answer. -/
def step {R : Type r} :
    Of Q Cmd Op E C A R → R ⊕ ((γ : Type) × Ask Q Cmd Op E C A γ × (γ → Of Q Cmd Op E C A R))
  | .done result => .inl result
  | .query q k => .inr ⟨_, .query q, k⟩
  | .txn c k => .inr ⟨_, .txn c, k⟩
  | .watch q k => .inr ⟨_, .watch q, k⟩
  | .call request deadline_ms k => .inr ⟨_, .call request deadline_ms, k⟩
  | .offload op k => .inr ⟨_, .offload op, k⟩

/-- The fold of every interpreter: a result is finished by `finish`, and each ask `step` gives is
answered by `answer`, which goes on with the program's continuation. -/
def fold {T : Sort x} {R : Type r} (finish : R → T)
    (answer : ∀ {γ : Type}, Ask Q Cmd Op E C A γ → (γ → T) → T) : Of Q Cmd Op E C A R → T
  | .done result => finish result
  | .query q k => answer (.query q) fun o => fold finish answer (k o)
  | .txn c k => answer (.txn c) fun o => fold finish answer (k o)
  | .watch q k => answer (.watch q) fun o => fold finish answer (k o)
  | .call request deadline_ms k => answer (.call request deadline_ms) fun r => fold finish answer (k r)
  | .offload op k => answer (.offload op) fun b => fold finish answer (k b)

/-- A finished program folds to its result. -/
@[simp] theorem fold_done {T : Sort x} {R : Type r} (finish : R → T)
    (answer : ∀ {γ : Type}, Ask Q Cmd Op E C A γ → (γ → T) → T) (a : R) :
    (Of.done a : Of Q Cmd Op E C A R).fold finish answer = finish a := rfl

/-- `fold` is the fold over `step`. -/
theorem fold_step {T : Sort x} {R : Type r} (finish : R → T)
    (answer : ∀ {γ : Type}, Ask Q Cmd Op E C A γ → (γ → T) → T) (p : Of Q Cmd Op E C A R) :
    p.fold finish answer = match p.step with
      | .inl result => finish result
      | .inr ⟨_, a, k⟩ => answer a fun g => (k g).fold finish answer := by
  cases p <;> rfl

/-- Whether the program has its result without asking anything. -/
def isDone {R : Type r} : Of Q Cmd Op E C A R → Bool
  | .done _ => true
  | .query .. | .txn .. | .watch .. | .call .. | .offload .. => false

def bind {R : Type r} {R' : Type r'} : Of Q Cmd Op E C A R → (R → Of Q Cmd Op E C A R') → Of Q Cmd Op E C A R'
  | .done result, f => f result
  | .query q k, f => .query q fun o => bind (k o) f
  | .txn c k, f => .txn c fun o => bind (k o) f
  | .watch q k, f => .watch q fun o => bind (k o) f
  | .call request deadline_ms k, f => .call request deadline_ms fun r => bind (k r) f
  | .offload op k, f => .offload op fun b => bind (k b) f

def map {R : Type r} {R' : Type r'} (f : R → R') : Of Q Cmd Op E C A R → Of Q Cmd Op E C A R'
  | .done result => .done (f result)
  | .query q k => .query q fun o => (k o).map f
  | .txn c k => .txn c fun o => (k o).map f
  | .watch q k => .watch q fun o => (k o).map f
  | .call request deadline_ms k => .call request deadline_ms fun reply => (k reply).map f
  | .offload op k => .offload op fun b => (k b).map f

instance : Monad (Of Q Cmd Op E C A) where
  pure := .done
  bind := bind
  map := map

@[simp] theorem done_bind {R : Type r} {R' : Type r'} (a : R) (f : R → Of Q Cmd Op E C A R') :
    (Of.done a : Of Q Cmd Op E C A R).bind f = f a := rfl
@[simp] theorem query_bind {R : Type r} {R' : Type r'} {β : Type} (q : Q β) (k : Outcome E β → Of Q Cmd Op E C A R)
    (f : R → Of Q Cmd Op E C A R') : (Of.query q k).bind f = .query q fun o => (k o).bind f := rfl
@[simp] theorem txn_bind {R : Type r} {R' : Type r'} {β : Type} (c : Cmd β) (k : Outcome E β → Of Q Cmd Op E C A R)
    (f : R → Of Q Cmd Op E C A R') : (Of.txn c k).bind f = .txn c fun o => (k o).bind f := rfl
@[simp] theorem watch_bind {R : Type r} {R' : Type r'} {β : Type} (q : Q β)
    (k : Outcome E (β × Version × List Span) → Of Q Cmd Op E C A R) (f : R → Of Q Cmd Op E C A R') :
    (Of.watch q k).bind f = .watch q fun o => (k o).bind f := rfl
@[simp] theorem call_bind {R : Type r} {R' : Type r'} (request : C) (deadline_ms : Nat)
    (k : Rpc.Reply A → Of Q Cmd Op E C A R) (f : R → Of Q Cmd Op E C A R') :
    (Of.call request deadline_ms k).bind f = .call request deadline_ms fun r => (k r).bind f := rfl

@[simp] theorem offload_bind {R : Type r} {R' : Type r'} {β : Type} (op : Op β) (k : β → Of Q Cmd Op E C A R)
    (f : R → Of Q Cmd Op E C A R') : (Of.offload op k).bind f = .offload op fun b => (k b).bind f := rfl

theorem bind_done {R : Type r} (p : Of Q Cmd Op E C A R) : p.bind .done = p := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bind]; congr; funext a; exact ih a

theorem bind_assoc {R : Type r} {R' : Type r'} {R'' : Type r''} (p : Of Q Cmd Op E C A R) (f : R → Of Q Cmd Op E C A R')
    (g : R' → Of Q Cmd Op E C A R'') : (p.bind f).bind g = p.bind fun r => (f r).bind g := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bind]; congr; funext a; exact ih a

theorem map_eq_bind {R : Type r} {R' : Type r'} (f : R → R') (p : Of Q Cmd Op E C A R) :
    p.map f = p.bind (.done ∘ f) := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [map, bind]; congr; funext a; exact ih a

theorem map_map {R : Type r} {R' : Type r'} {R'' : Type r''} (f : R → R') (g : R' → R'')
    (p : Of Q Cmd Op E C A R) : (p.map f).map g = p.map (g ∘ f) := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [map]; congr; funext a; exact ih a

/-- Map every command in `p` through `f`. -/
def mapCmd {Cmd' : Type → Type v'} (f : ∀ {β : Type}, Cmd β → Cmd' β) {R : Type r} :
    Of Q Cmd Op E C A R → Of Q Cmd' Op E C A R
  | .done result => .done result
  | .query q k => .query q fun o => (k o).mapCmd f
  | .txn c k => .txn (f c) fun o => (k o).mapCmd f
  | .watch q k => .watch q fun o => (k o).mapCmd f
  | .call request deadline_ms k => .call request deadline_ms fun reply => (k reply).mapCmd f
  | .offload op k => .offload op fun b => (k b).mapCmd f

/-- Map every outside call and reply in `p` through `toCall` and `fromReply`. -/
def mapCall {C' A' : Type} (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) {R : Type r} :
    Of Q Cmd Op E C A R → Of Q Cmd Op E C' A' R
  | .done result => .done result
  | .query q k => .query q fun o => (k o).mapCall toCall fromReply
  | .txn c k => .txn c fun o => (k o).mapCall toCall fromReply
  | .watch q k => .watch q fun o => (k o).mapCall toCall fromReply
  | .call request deadline_ms k =>
    .call (toCall request) deadline_ms fun reply => (k (fromReply reply)).mapCall toCall fromReply
  | .offload op k => .offload op fun b => (k b).mapCall toCall fromReply

/-- Map every local operation in `p` through `f`. -/
def mapOp {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r} :
    Of Q Cmd Op E C A R → Of Q Cmd Op' E C A R
  | .done result => .done result
  | .query q k => .query q fun o => (k o).mapOp f
  | .txn c k => .txn c fun o => (k o).mapOp f
  | .watch q k => .watch q fun o => (k o).mapOp f
  | .call request deadline_ms k => .call request deadline_ms fun reply => (k reply).mapOp f
  | .offload op k => .offload (f op) fun b => (k b).mapOp f

@[simp] theorem mapOp_done {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    (a : R) : (Of.done a : Of Q Cmd Op E C A R).mapOp f = .done a := rfl
@[simp] theorem mapOp_query {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    {β : Type} (q : Q β) (k : Outcome E β → Of Q Cmd Op E C A R) :
    (Of.query q k).mapOp f = .query q fun o => (k o).mapOp f := rfl
@[simp] theorem mapOp_txn {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    {β : Type} (c : Cmd β) (k : Outcome E β → Of Q Cmd Op E C A R) :
    (Of.txn c k).mapOp f = .txn c fun o => (k o).mapOp f := rfl
@[simp] theorem mapOp_watch {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    {β : Type} (q : Q β) (k : Outcome E (β × Version × List Span) → Of Q Cmd Op E C A R) :
    (Of.watch q k).mapOp f = .watch q fun o => (k o).mapOp f := rfl
@[simp] theorem mapOp_call {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    (request : C) (deadline_ms : Nat) (k : Rpc.Reply A → Of Q Cmd Op E C A R) :
    (Of.call request deadline_ms k).mapOp f = .call request deadline_ms fun reply => (k reply).mapOp f :=
  rfl
@[simp] theorem mapOp_offload {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    {β : Type} (op : Op β) (k : β → Of Q Cmd Op E C A R) :
    (Of.offload op k).mapOp f = .offload (f op) fun b => (k b).mapOp f := rfl

@[simp] theorem mapCmd_isDone {Cmd' : Type → Type v'}
    (f : ∀ {β : Type}, Cmd β → Cmd' β) {R : Type r} (p : Of Q Cmd Op E C A R) :
    (p.mapCmd f).isDone = p.isDone := by
  cases p <;> rfl

@[simp] theorem mapCall_isDone {C' A' : Type} (toCall : C → C')
    (fromReply : Rpc.Reply A' → Rpc.Reply A) {R : Type r} (p : Of Q Cmd Op E C A R) :
    (p.mapCall toCall fromReply).isDone = p.isDone := by
  cases p <;> rfl

@[simp] theorem mapOp_isDone {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    (p : Of Q Cmd Op E C A R) : (p.mapOp f).isDone = p.isDone := by
  cases p <;> rfl

theorem mapOp_map {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r} {R' : Type r'}
    (g : R → R') (p : Of Q Cmd Op E C A R) : (p.map g).mapOp f = (p.mapOp f).map g := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [map, mapOp]; congr; funext a; exact ih a

theorem mapOp_bind {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r} {R' : Type r'}
    (p : Of Q Cmd Op E C A R) (g : R → Of Q Cmd Op E C A R') :
    (p.bind g).mapOp f = (p.mapOp f).bind fun r => (g r).mapOp f := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bind, mapOp]; congr; funext a; exact ih a

/-- **A program with its local operations mapped runs as the program does under an interpreter
that answers each of them as the mapped operation is answered**: folding `p.mapOp f` with `answer`
is folding `p` with `answer` of each ask mapped (`Workflow.Ask.mapOp`). So whatever an interpreter
proves of the mapped program's run, it proves of `p` under the interpreter seen through `f`. -/
theorem fold_mapOp {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {T : Sort x} {R : Type r}
    (finish : R → T) (answer : ∀ {γ : Type}, Ask Q Cmd Op' E C A γ → (γ → T) → T)
    (p : Of Q Cmd Op E C A R) :
    (p.mapOp f).fold finish answer = p.fold finish fun ask k => answer (ask.mapOp f) k := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [mapOp, fold, Ask.mapOp, ih]

/-- The step of a program with its local operations mapped is the program's step, its ask mapped
and its continuation mapped. -/
theorem step_mapOp {Op' : Type → Type w'} (f : ∀ {β : Type}, Op β → Op' β) {R : Type r}
    (p : Of Q Cmd Op E C A R) :
    (p.mapOp f).step = match p.step with
      | .inl result => .inl result
      | .inr ⟨γ, a, k⟩ => .inr ⟨γ, a.mapOp f, fun g => (k g).mapOp f⟩ := by
  cases p <;> rfl

/-- Folding a program bound to `f` folds the program, finishing with the fold of what `f` makes of
its result. -/
theorem fold_bind {T : Sort x} {R : Type r} {R' : Type r'} (finish : R' → T)
    (answer : ∀ {γ : Type}, Ask Q Cmd Op E C A γ → (γ → T) → T) (p : Of Q Cmd Op E C A R)
    (f : R → Of Q Cmd Op E C A R') :
    (p.bind f).fold finish answer = p.fold (fun r => (f r).fold finish answer) answer := by
  induction p with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bind, fold]; congr; funext a; exact ih a

end Workflow.Of

end Lanes.Db
