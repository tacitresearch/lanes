import Lanes.Proofs
import Counter.Web

/-!
Theorems for `Counter`. Nothing executable imports this file: `lake test` builds `Proofs.Axioms`
with warnings as errors so any `sorry` or non-standard axiom fails the run.

- `preserves`: every `Op` (`read` and `increment`) keeps every count within `[0, config.limit]`.
- `increment_aborts_at_limit`: incrementing at or above `config.limit` aborts cleanly with
  `CounterError.outOfBounds`, while strictly below `config.limit` it commits.
- `op_runViaSql_preserves`: whole-program SQL simulation (`DbM.runViaSql_eq_run`) tying the typed
  `TableMap` proof to raw `SqlOp` execution.
- `first_keeps`: the empty `CounterDb` satisfies `Within` and represents `Db.empty CounterDb.schema`.
- `within_always`: all-runs store-level preservation across any sequence of committed, aborted,
  failed, or unknown `DbM` store steps.
- `Web.router_enforces_csrf` & `Web.router_method_not_allowed`: `EffectRouterSound` security proofs.
-/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM

variable {config : Config}

theorem ofNat_within (name : String) {n : Nat} (h : n ≤ config.limit) :
    Count.Within config { name, value := Int64.ofNat n } := by
  have := config.limit_lt
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

/-- Every `Op` (`read` or `increment`) preserves `Within config`. -/
theorem preserves (op : Op) : DbM.Preserves (op.txn config) (Within config) := by
  cases op with
  | read =>
    intro m db hinv
    unfold Op.txn
    db_wp
    exact QueryM.preserves_all readCount (Within config) m db hinv
  | increment =>
    intro m db hinv
    unfold Op.txn incrementTxn readCount
    db_wp
    intro hlt k c hget
    simp only [CounterDb.countsRef_setMap, CounterDb.countsRef_getMap] at hlt hget
    by_cases hkeq : k = counterName
    · subst hkeq
      rw [TableMap.get_upsert] at hget
      simp only [CounterDb.countsRef, CounterDb_codec_0, counts.codec, counts.key.keyOf_eq,
        beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      exact ofNat_within counterName (by omega)
    · rw [TableMap.get_upsert] at hget
      simp only [CounterDb.countsRef, CounterDb_codec_0, counts.codec, counts.key.keyOf_eq,
        beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget
      exact hinv k c hget

/-- Incrementing below the limit commits; at or above the limit it aborts cleanly with
`CounterError.outOfBounds`. -/
theorem increment_commits_below {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt.toNat
      < config.limit) :
    (incrementTxn config).commits m db := by
  unfold incrementTxn readCount
  db_wp
  simpa [CounterDb.countsRef_getMap] using hlt

theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt.toNat
      < config.limit) :
    (incrementTxn config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get counterName).getD { name := counterName, value := 0 }).value
        config.limit) := by
  unfold incrementTxn readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, DbM.liftQuery, TableRef.get,
    TableRef.getOp, DbM.run, CounterDb.countsRef_getMap]
  have hge' :
      ¬ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toNatClampNeg
        < config.limit := hge
  simp [hge', DbM.run]

private theorem upsertOp_valid (val : Int64) :
    (CounterDb.countsRef.upsertOp { name := counterName, value := val }).sql.valid = true := by
  have htab : CounterDb.countsRef.table.valid = true := by decide
  have hcols : CounterDb.countsRef.table.columns =
      [{ name := "name", ty := .text }, { name := "value", ty := .int }] := by decide
  have hkey : CounterDb.countsRef.table.key = 1 := rfl
  have hidx : CounterDb.countsRef.table.indexes = [] := rfl
  have hrow : CounterDb.countsRef.codec.of.toRow { name := counterName, value := val } =
      [.text counterName, .int val] := rfl
  have hadm : CounterDb.countsRef.table.admits [.text counterName, .int val] = true := by
    simp [Table.admits, Table.fitsBounds, Table.rowBytes, Table.keyOf, hcols, hkey, hidx,
      Column.admits, Value.hasTy, Value.wireBytes, Value.indexBytes, Table.indexBytes,
      counterName, Table.rowBytes_max, Table.indexBytes_max]
    decide
  simp [TableRef.upsertOp, SqlOp.valid, htab, hrow, hadm]

/-- Both `read` and `increment` are SQL-sound under `CounterDb.countsRef.Represents`. -/
theorem op_sql_sound (op : Op) :
    (op.txn config).AllSqlSound CounterDb.countsRef.Represents := by
  have hread : readCount.AllSqlSound CounterDb.countsRef.Represents := by
    unfold readCount
    refine DbM.allSqlSound_bind
      ⟨CounterDb.countsRef.get_sql_sound counterName (by decide), fun _ => trivial⟩ ?_
    intro _
    exact DbM.allSqlSound_pure _
  cases op with
  | read => exact DbM.allSqlSound_liftQuery hread
  | increment =>
    unfold Op.txn incrementTxn
    refine DbM.allSqlSound_bind (DbM.allSqlSound_liftQuery hread) fun c => ?_
    split
    · refine DbM.allSqlSound_bind
        ⟨(CounterDb.countsRef.upsert_sql_sound _ (upsertOp_valid _)).toSqlSound, fun _ => trivial⟩ ?_
      intro _
      exact DbM.allSqlSound_pure _
    · exact DbM.allSqlSound_abort _

/-- **Whole-program SQL simulation**: running any `Op` via `DbM.runViaSql` on any raw database
representing a valid `CounterDb` either aborts with the exact same `CounterError` or commits a
post-state satisfying `Within config` and represented by the resulting raw database. -/
theorem op_runViaSql_preserves (op : Op) (m : Moment) (ids : Nat → Int64) (i : Nat)
    (db : CounterDb) (raw : Db.Db)
    (hinv : Within config db) (hrep : CounterDb.countsRef.Represents db raw) :
    match (op.txn config).run m ids i db with
    | .error e => (op.txn config).runViaSql m ids i raw = .error (.aborted e)
    | .ok (a, db', i') =>
        Within config db' ∧
        ∃ raw', (op.txn config).runViaSql m ids i raw = .ok (a, raw', i') ∧
          CounterDb.countsRef.Represents db' raw' := by
  have hsim := DbM.runViaSql_eq_run (op.txn config) (op_sql_sound op) m ids i db raw hrep
  cases hrun : (op.txn config).run m ids i db with
  | error e =>
    simpa [hrun] using hsim
  | ok res =>
    rcases res with ⟨a, db', i'⟩
    rw [hrun] at hsim
    exact ⟨(preserves op).run_ok hinv hrun, hsim⟩

/-- **Initial schema satisfies the invariant**: the empty `CounterDb` created by `CounterDb`'s
schema DDL satisfies `Within config` and represents `Db.empty CounterDb.schema`. -/
theorem first_keeps :
    Within config CounterDb.empty ∧
    CounterDb.countsRef.Represents CounterDb.empty (Db.Db.empty CounterDb.schema) := by
  refine ⟨fun k c h => by
    simp [CounterDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h, ?_⟩
  exact {
    holds := by decide
    keysMatch := fun kv h => by
      simp [CounterDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h
    rowsPerm := by
      simp [CounterDb.empty, EmptyCollection.emptyCollection, TableMap.empty,
        CounterDb.schema, Db.Db.empty, Db.Db.rows, CounterDb.countsRef]
  }

/-- One step of a `SERIALIZABLE` store executing `Op` calls under all four `Db.Outcome` outcomes
(committed, aborted, failed, or unknown — where unknown may leave the state unchanged or commit). -/
inductive StoreStep (config : Config) : CounterDb → CounterDb → Prop where
  | committed {db db' : CounterDb} {op : Op} {m : Moment} {ids : Nat → Int64} {i i' : Nat} {a : Count} :
      (op.txn config).run m ids i db = .ok (a, db', i') → StoreStep config db db'
  | aborted {db : CounterDb} {op : Op} {m : Moment} {ids : Nat → Int64} {i : Nat} {e : CounterError} :
      (op.txn config).run m ids i db = .error e → StoreStep config db db
  | failed (db : CounterDb) : StoreStep config db db
  | unknownUnchanged (db : CounterDb) : StoreStep config db db
  | unknownCommitted {db db' : CounterDb} {op : Op} {m : Moment} {ids : Nat → Int64} {i i' : Nat} {a : Count} :
      (op.txn config).run m ids i db = .ok (a, db', i') → StoreStep config db db'

/-- Multi-step reachability of `CounterDb` from `CounterDb.empty`. -/
inductive Reachable (config : Config) : CounterDb → Prop where
  | init : Reachable config CounterDb.empty
  | step {db db' : CounterDb} : Reachable config db → StoreStep config db db' → Reachable config db'

/-- **The count never passes the limit** in any `CounterDb` reachable across any sequence of
committed, aborted, failed, or unknown `DbM` store steps starting from the empty schema. -/
theorem within_always {db : CounterDb} (hr : Reachable config db) : Within config db := by
  induction hr with
  | init => exact (first_keeps (config := config)).1
  | step _ hstep ih =>
    cases hstep with
    | committed hrun | unknownCommitted hrun => exact (preserves _).run_ok ih hrun
    | aborted _ | failed | unknownUnchanged => exact ih

namespace Web

open Lanes.Http Lanes.Http.Effect

private theorem parseExact_home_inc : Routes.home.path.parseExact ["increment"] = none := by decide
private theorem parseExact_count_inc : Routes.count.path.parseExact ["increment"] = none := by decide
private theorem parseExact_inc_inc : Routes.increment.path.parseExact ["increment"] = some () := by decide

/-- **Same-origin CSRF enforcement**: any `POST /increment` failing `sameOrigin origin` is rejected
immediately with `.pure` `403` without executing any database transaction. -/
theorem router_enforces_csrf (config : Config) (origin : String) (req : Request)
    (hmethod : req.method = .post) (hpath : req.path = ["increment"])
    (hbad : req.sameOrigin origin = false) :
    (router config origin).decide req = .pure (Http.formatError req 403 "forbidden") := by
  have hnorm : (router config origin).normalizeReq req = req := by
    simp [router, EffectRouter.normalizeReq, EffectRouter.mount, EffectRouter.empty,
      TrailingSlashPolicy.normalize]
  have hlen : ((subRouter config origin).mount).length = 3 := by
    simp [subRouter, SubRouter.mount]
  let ep0 := ((subRouter config origin).mount)[0]'(by omega)
  let ep1 := ((subRouter config origin).mount)[1]'(by omega)
  let ep2 := ((subRouter config origin).mount)[2]'(by omega)
  have h0 : ep0.run (router config origin).proxy req = none := by
    simp [ep0, router, EffectRouter.mount, EffectRouter.empty, subRouter, SubRouter.mount,
      Endpoint.eff, Endpoint.stripPrefix, Routes.home, TypedRoute.match?, TypedRoute.get, hmethod]
  have h1 : ep1.run (router config origin).proxy req = none := by
    simp [ep1, router, EffectRouter.mount, EffectRouter.empty, subRouter, SubRouter.mount,
      Endpoint.eff, Endpoint.stripPrefix, Routes.count, TypedRoute.match?, TypedRoute.get, hmethod]
  have hm : ep2.matchesReq req = true := by
    simp [ep2, subRouter, SubRouter.mount, Endpoint.eff, Endpoint.stripPrefix,
      TypedRoute.match?, hmethod, hpath, show Routes.increment.method = .post from rfl,
      parseExact_inc_inc]
  have hsome : (ep2.run (router config origin).proxy req).isSome = true := by
    rw [ep2.run_some_iff]; exact hm
  obtain ⟨eff, hrun⟩ := Option.isSome_iff_exists.mp hsome
  have hfind : (router config origin).findEndpoint req = some (ep2, eff) := by
    unfold EffectRouter.findEndpoint
    rw [hnorm]
    have hends : (router config origin).endpoints = [ep0, ep1, ep2] := by
      simp [ep0, ep1, ep2, router, EffectRouter.mount, EffectRouter.empty, subRouter, SubRouter.mount]
    rw [hends]
    simp [List.findSome?, h0, h1, hrun]
  have hfail : ep2.csrfOk req = false := by
    simp [ep2, subRouter, SubRouter.mount, Effect.AuthScheme.authenticate, defaultCheckCsrf, hbad]
  have hcsrf : ep2.policy.csrf = true := by simp [ep2, subRouter, SubRouter.mount, Endpoint.eff]
  have hmut : req.method.isMutating = true := by simp [hmethod, Http.Method.isMutating]
  have hdec := EffectRouter.decide_enforces_csrf (router config origin) req hfind
    (by rw [hnorm]; exact hrun) hcsrf hmut (by rw [hnorm]; exact hfail)
    (fun limit hlim => by simp [ep2, subRouter, SubRouter.mount, Endpoint.eff] at hlim)
    (fun hreq => by simp [ep2, subRouter, SubRouter.mount, Endpoint.eff] at hreq)
    (by rfl) (by rfl)
    (by simp [router, EffectRouter.subPreflight?, EffectRouter.mount, EffectRouter.empty,
          subRouter, SubRouter.mount])
  have hcors : (router config origin).cors = none := rfl
  have hpost : ep2.postProcess req (ep2.onForbidden req) = Http.formatError req 403 "forbidden" := by
    simp [ep2, subRouter, SubRouter.mount, Cors.applyOpt]
  rw [hnorm, hcors, hpost] at hdec
  exact hdec

/-- **`405 Method Not Allowed`**: `DELETE /increment` returns `.pure` `405` with an `Allow` header
without touching the database. -/
theorem router_method_not_allowed (config : Config) (origin : String) (req : Request)
    (hmethod : req.method = .delete) (hpath : req.path = ["increment"]) :
    (router config origin).decide req =
      .pure ((router config origin).onMethodNotAllowed [.post] req) := by
  have hnone : (router config origin).findEndpoint req = none := by
    simp [router, EffectRouter.findEndpoint, EffectRouter.mount, EffectRouter.empty,
      EffectRouter.normalizeReq, TrailingSlashPolicy.normalize, subRouter, SubRouter.mount,
      Endpoint.eff, Endpoint.stripPrefix, Routes.home, Routes.count, Routes.increment,
      TypedRoute.match?, TypedRoute.get, TypedRoute.post, hmethod]
  have hallow : (router config origin).allowedMethods req.path = [.post] := by
    simp [router, EffectRouter.allowedMethods, EffectRouter.mount, EffectRouter.empty,
      TrailingSlashPolicy.normalize, subRouter, SubRouter.mount, Endpoint.eff,
      Endpoint.stripPrefix, TypedRoute.matchPath?, hpath,
      parseExact_home_inc, parseExact_count_inc, parseExact_inc_inc,
      show Routes.increment.method = .post from rfl, dedupMethods]
  have hdec := EffectRouter.methodNotAllowed_405 (router config origin) req hnone
    (by simp [hallow]) (by rfl) (by rfl)
    (by simp [router, EffectRouter.subPreflight?, EffectRouter.mount, EffectRouter.empty,
          subRouter, SubRouter.mount])
  have hcors : (router config origin).cors = none := rfl
  rw [hcors, hallow] at hdec
  exact hdec

end Web

end Counter
