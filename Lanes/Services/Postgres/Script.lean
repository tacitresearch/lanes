/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.CoreState

/-!
A conversation on one PostgreSQL connection, as data (`Script`): a request, and what follows from
its reply. `DbMCore` checks a connection out for a script, sends each request on it, and checks
it in when the script is done. The schema's scripts (`Typed.migrateOnce`, `Typed.checkSchema`,
`Typed.reset`) are values here.
-/

@[expose] public section

namespace Lanes.Postgres

/-- A request and what follows from its reply, or the script's answer. A request whose
connection is lost before it is answered is answered `Reply.unknown`; one sent on a connection
that is closed is answered `Reply.refused .notReady`. -/
inductive Script (α : Type) where
  | done (a : α)
  | send (request : Request) (next : Reply → Script α)

namespace Script

variable {α β γ : Type}

def bind : Script α → (α → Script β) → Script β
  | .done a, f => f a
  | .send r next, f => .send r fun reply => bind (next reply) f

instance : Monad Script where
  pure := .done
  bind := bind

def exec (r : Request) : Script Reply := .send r .done

def statement (st : Statement) : Script Reply := exec (.statement st)

/-- The requests a script sends and its answer, when `answer` answers each request. -/
def run (answer : Request → Reply) : Script α → List Request × α
  | .done a => ([], a)
  | .send r next =>
    let (rs, a) := run answer (next (answer r))
    (r :: rs, a)

theorem bind_pure (x : Script α) : bind x .done = x := by
  induction x with
  | done a => rfl
  | send r next ih => simp only [bind, ih]

theorem bind_assoc (x : Script α) (f : α → Script β) (g : β → Script γ) :
    bind (bind x f) g = bind x fun a => bind (f a) g := by
  induction x with
  | done a => rfl
  | send r next ih => simp only [bind, ih]

instance : LawfulMonad Script := LawfulMonad.mk'
  (id_map := fun x => bind_pure x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

theorem run_bind (answer : Request → Reply) (x : Script α) (f : α → Script β) :
    run answer (x >>= f) =
      ((run answer x).1 ++ (run answer (f (run answer x).2)).1, (run answer (f (run answer x).2)).2) := by
  show run answer (bind x f) = _
  induction x with
  | done a => rfl
  | send r next ih => simp only [bind, run, ih, List.cons_append]

theorem run_exec (answer : Request → Reply) (r : Request) :
    run answer (exec r) = ([r], answer r) := rfl

end Script

namespace Typed

open Lanes.Db

/-- One statement whose reply must hold rows: the problem, if it does not. -/
def problem (what : String) (st : Statement) : Script (Option String) := do
  let reply ← Script.statement st
  return if (Sql.rowsOf reply).isSome then none else some s!"{what}: {repr reply}"

def create (schema : Schema) (sequences : List Sql.Sequence := []) : Script (List String) :=
  (createStatements schema sequences).foldlM (init := []) fun errors stmt => do
    return errors ++ (← problem stmt.sql stmt).toList

/-- Each file's statements, in order, up to the first that fails. -/
def migrate (files : List String) : Script (List String) := do
  for file in files do
    for sql in MigrationText.statements file do
      if let some e ← problem sql { sql } then return [e]
  return []

/-- The units of a migration plan run in order: the first problem, if one fails. -/
def runUnits (units : List Sql.Plan.Unit) : Script (List String) := do
  for unit in units do
    match unit with
    | .transactional steps =>
      let begun ← Script.exec (.begin .readCommitted)
      if (Sql.rowsOf begun).isNone then return [s!"BEGIN: {repr begun}"]
      for (what, sql, params) in steps do
        if let some e ← problem what { sql, params } then
          discard <| Script.exec .rollback
          return [e]
      let ended ← Script.exec .commit
      if ended != .committed then return [s!"COMMIT: {repr ended}"]
    | .nonTransactional _ stmts (recWhat, recSql, recParams) =>
      for (what, sql) in stmts do
        if let some e ← problem what { sql } then return [e]
      if let some e ← problem recWhat { sql := recSql, params := recParams } then return [e]
  return []

/-- The files not yet recorded in `Sql.migrationsTable` run once each, in order, under the
session's advisory lock `migrationsLock`, which is given back whatever happens. -/
def migrateOnce (files : List (String × String)) : Script (List String) := do
  let lock := s!"SELECT pg_advisory_lock({migrationsLock})"
  if let some e ← problem lock { sql := lock } then return [e]
  let errors ← do
    if let some e ← problem Sql.migrationsCreate { sql := Sql.migrationsCreate } then
      pure [e]
    else
      let recorded ← Script.statement { sql := Sql.migrationsRecorded }
      match Sql.rowsOf recorded with
      | none => pure [s!"the migrations run: {repr recorded}"]
      | some r =>
        match Sql.plan r.columns r.rows files with
        | .refused why => pure why
        | .run hashColumn fill pending => runUnits (Sql.Plan.units hashColumn fill pending)
  discard <| Script.statement { sql := s!"SELECT pg_advisory_unlock({migrationsLock})" }
  return errors

def checkCatalog
    (diff : List (List (Option String)) → List (List (Option String)) →
      Option (List (List (Option String))) → Option (List (List (Option String))) → List String) :
    Script (List String) := do
  let a ← Script.statement Sql.columnsQuery
  let b ← Script.statement Sql.keysQuery
  let c ← Script.statement Sql.indexesQuery
  let d ← Script.statement Sql.persistenceQuery
  let some columns := Sql.rowsOf a | return [s!"the catalog columns: {repr a}"]
  let some keys := Sql.rowsOf b | return [s!"the catalog keys: {repr b}"]
  let some indexes := Sql.rowsOf c | return [s!"the catalog indexes: {repr c}"]
  let some persistence := Sql.rowsOf d | return [s!"the catalog persistence: {repr d}"]
  return diff columns.rows keys.rows (some indexes.rows) (some persistence.rows)

def checkSchema (schema : Schema) (allowExtraColumns : Bool := false) : Script (List String) :=
  checkCatalog fun cols keys idxs pers =>
    Sql.catalogDiff schema cols keys idxs allowExtraColumns pers

def checkTables (schema : Schema) (allowExtraColumns : Bool := false) : Script (List String) :=
  checkCatalog fun cols keys idxs pers =>
    Sql.tablesDiff schema cols keys idxs allowExtraColumns pers

def checkSequences (sequences : List Sql.Sequence) : Script (List String) := do
  if sequences.isEmpty then return []
  let reply ← Script.statement Sql.sequencesQuery
  match Sql.rowsOf reply with
  | some r => return Sql.sequencesDiff sequences r.rows
  | none => return [s!"the catalog: {repr reply}"]

/-- The migrations run once each, then the tables and sequences compared with those declared. -/
def prepare (schema : Schema) (files : List (String × String)) (sequences : List Sql.Sequence := [])
    (allowExtraColumns : Bool := false) : Script (List String) := do
  let errors ← migrateOnce files
  unless errors.isEmpty do return errors
  return (← checkTables schema allowExtraColumns) ++ (← checkSequences sequences)

/-- The tables and sequences dropped, and the migrations `names` forgotten. -/
def reset (schema : Schema) (names : List String) (sequences : List Sql.Sequence := []) :
    Script (List String) :=
  (resetStatements schema names sequences).foldlM (init := []) fun errors (sql, params) => do
    return errors ++ (← problem sql { sql, params }).toList

/-- `Live.table` made under the transaction's advisory lock `migrationsLock`: whether it is there. -/
def ensureLiveTable : Script Bool := do
  let began ← Script.exec (.begin .readCommitted)
  unless (Sql.rowsOf began).isSome do return false
  let locked ← Script.statement { sql := s!"SELECT pg_advisory_xact_lock({migrationsLock})" }
  unless (Sql.rowsOf locked).isSome do
    discard <| Script.exec .rollback
    return false
  let made ← Script.statement Live.create
  let ended ← Script.exec .commit
  return (Sql.rowsOf made).isSome && ended == .committed

end Typed

namespace Typed.DbMCore

open Lanes.Db

/-- A script as the type-erased steps of one attempt: its answer is delivered once `CallFlow`
says the call is done. -/
def Step.ofScript {E α : Type} (deliver : Outcome E α → BaseIO Unit) :
    Script (Attempt E α) → Step
  | .done (.committed a) => .done (.committed ()) (deliver (.ok a))
  | .done (.aborted e) => .done (.aborted ()) (deliver (.aborted e))
  | .done (.refused why) => .done (.refused why) (pure ())
  | .done .conflict => .done .conflict (pure ())
  | .done .dropped => .done .dropped (pure ())
  | .done (.error code) => .done (.error code) (pure ())
  | .done .unknown => .done .unknown (pure ())
  | .send req next => .send req (fun reply => Step.ofScript deliver (next reply)) (req == .commit)

end Typed.DbMCore

end Lanes.Postgres
