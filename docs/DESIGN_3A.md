# Track 3A Design Spec (`P2-0` Locked API Decisions)

This document locks the v0.1 API and proof architecture for Track 3A (`P2-A`..`P2-D`), promoted from the initial Track 3A prototype into production `Lanes/Db/TableMap.lean`, `Lanes/Db/DbM.lean`, and `Lanes/Web/Http/EffectRouter.lean`.

## 1. Typed Database Model (`P2-A`)

- **`TableMap K V`:** Canonical finite map (`entries : List (K × V)`, `nodup : (entries.map Prod.fst).Nodup`) enforcing primary-key uniqueness by construction. Used as the semantic and proof model (`DbM.run`, `DbM.wp`, `FindDb`, `Loopback`); SQL drivers compile `DbM` directly to SQL and never materialize `TableMap` in production.
- **Concrete `AppDb` & `TableRef Db K V`:** `lanes_data schema` generates one concrete `structure AppDb` (one `TableMap K V` field per table) plus one `TableRef Db K V` lens (`getMap`, `setMap`, `get_set`, `set_get`, `set_set`) per table. Both the lens laws and cross-table disjointness (`TableRef.Disjoint`) hold by `rfl`, eliminating string table-name disjointness proofs and `Value`/`Row` encoding leaks from application proofs.
- **Single effect-indexed monad `DbM (eff : Effect) (Db : Type) : Type → Type 1`:**
  - `Effect := .read | .write`, `Query Db α := DbM .read Db α`, `Txn Db α := DbM .write Db α`.
  - Keep `eff` and `Db` as inductive **parameters** (write constructors carry `hw : eff = .write`), enabling frictionless structural induction on `Query` with zero inductive-family index friction.
  - `liftQuery : Query Db α → Txn Db α` embeds reads directly without duplicating `Query` vs `Txn` lemmas.
  - `Moment` (`Lanes/Data/Moment.lean`), `DbM.now : DbM eff Db Int64`, and `DbM.nowMs : DbM eff Db Nat` are available in **both** `.read` and `.write` (eliminating `Ask` timestamp wrappers).
  - `DbM.freshId' : Txn Db Int64` is universally quantified in `DbM.wp` (`∀ id : Int64, ...`), lazy and retry-memoized at runtime, eliminating `Handler.ids`, `Ctx.block`, and `tooManyIds`.
  - `DbM.both' : DbM eff Db α → DbM eff Db β → DbM eff Db (α × β)` has sequential Lean semantics and compiles to 1-RTT extended-query pipelining on PostgreSQL (`P3-A`).
- **Free-standing `Query` + indexed write GADT `Cmd : Type → Type`:** Reads are plain `Query AppDb α` values (preserving every invariant automatically via `DbM.Query.preserves_all`). Writes are an indexed `Cmd : Type → Type` interpreted by `run : ∀ {R}, Cmd R → Txn AppDb R`, giving each endpoint its exact return type and eliminating monolithic `Program Q A`, `⊕` towers, and `_ => 500` catch-alls.
- **Total DML & `DbM.wp` / `db_wp`:** Typed table mutations (`insert` returning `Bool`, `upsert`, `update`, `updateReturning`, `updateWhere`, `delete`, `deleteReturning`, `deleteWhere`) are total on `Db`, while explicit rollbacks use `DbM.abort`. `DbM.wp` reduces `do`-blocks directly to `TableMap` expressions via `db_wp`, paired with `@[simp]` lemmas (`get_*`, `contains_*`), membership lemmas (`get_insert_mem`, `get_deleteReturning_mem`, `get_deleteWhere_mem`), and `countWhere` monotonicity lemmas (`countWhere_insert_le`, `countWhere_deleteReturning_le`, `countWhere_deleteWhere_le`).

## 2. v0.1 SQL & Schema Expressiveness (`P2-A`, `P2-B`, `P2-D`)

| Feature | Lean `TableMap` / `DbM` surface | PostgreSQL / SQLite lowering |
| :--- | :--- | :--- |
| Nullability & nullable indexes | `Pred.isNull`, `Pred.isNotNull` on `Option A` columns | `IS NULL` / `IS NOT NULL`; nullable columns allowed in secondary & partial indexes (`WHERE deleted_at IS NULL`) |
| Predicates | `Pred.eq`, `Pred.ne`, `Pred.like`, `Pred.ilike`, `Pred.anyOf`, `existsWhere` | `=`, `<>`, `LIKE`, `ILIKE` (PG) / `LOWER(..) LIKE LOWER(..)` (SQLite), `= ANY($1::type[])`, `EXISTS (...)` |
| Aggregates | `countWhere`, `sumWhere`, `minWhere`, `maxWhere`, `avgWhere : Option (Int64 × Nat)` | `COUNT`, `SUM`, `MIN`, `MAX`, exact `(SUM, COUNT)` (no floating-point nondeterminism) |
| Ordering & keyset | `scanInOrder`, `scanKeyset` (decoupled from `IN` / `= ANY`) | `ORDER BY (c1, c2) DESC` + tuple comparison `(c1, c2) < ($1, $2) LIMIT $k` |
| Queue claiming | `forUpdateSkipLocked` (`.write` only) | `SELECT ... FOR UPDATE SKIP LOCKED` (PG); `SERIALIZABLE` / write-lock sequential semantics (SQLite) |
| Partial/bulk DML & `RETURNING` | `updateReturning`, `deleteReturning`, `updateWhere`, `deleteWhere` | `UPDATE`/`DELETE ... WHERE ... RETURNING *` (also feeds exact secondary-index footprints in `P2-D`) |
| Foreign keys (`P2-B`) | Schema-declared `FOREIGN KEY` edges (`ON DELETE RESTRICT` / `CASCADE`) | Generated in PG & SQLite DDL; SQLite connections run `PRAGMA foreign_keys = ON` on open |
| Pipelining (`P3-A`) | `DbM.both'` | Extended-query pipeline flush in 1 RTT on PG; sequential on SQLite |

## 3. Request Proxy Model, Routes & Unified Router (`P2-C`, `P2-D`)

- **`Request.peerAddr` & trusted proxies:** `Request` carries `peerAddr : IpAddr`. `Request.resolveClient (cfg : ProxyConfig)` ignores `X-Forwarded-For`/`Proto`/`Host` whenever `peerAddr` is outside `cfg.trustedProxies` CIDRs (`resolveClient_untrusted_ignores_xff`), and walks `X-Forwarded-For` right-to-left skipping trusted hops when `peerAddr` is trusted.
- **Routes (`Path`, `RoutePath`, `QuerySpec`, trailing slash):**
  - `Path` adds canonical `Path.int64` (`0`, `42`, `-7`) alongside `seg`, `slug`, `nat`, `/>`, `</`.
  - Terminal catch-all paths (`/files/*path`) live in `RoutePath.catchAll : Path α → RoutePath (α × List Slug)` (a `Type`-0 structure separate from composable `Path`), preserving both `Path.sound`'s append law and universal `Route.match?_link` across exact, catch-all, and mounted routes.
  - Typed `QuerySpec β` (`unit`, `optString`, `reqString`, `optNat`, `optInt64`, `both`) parses query parameters into typed values with automatic `400` on malformed input.
  - `TrailingSlashPolicy := .strict | .strip` is configured once on `Router`.
- **Unified `RouteEff Db Cmd α` effect algebra:** Replaces `Action Q A`, `EdgeRoute`, and `App.routerWebsocket` with one monadic effect type (`pure`, `query`, `liveQuery`, `txn`, `hashPassword`, `verifyPassword`, `randomBytes`, `httpCall`, `stream`, `ws`). Argon2id signup/login, OAuth outbound HTTP, streaming, and first-class WebSockets all live inside `Router` and execute deterministically in pure `Loopback` with zero sockets.
- **Mounted sub-routers, DB revocation & `405`:** Each `SubRouter Db Cmd U` owns its `prefixSegs`, its own `AuthScheme Db U` (including optional `checkDb : Option (U → String → Query Db (Option U))` for immediate DB-backed session revocation), and its own `onUnauthenticated`/`onForbidden` formatters (HTML on `/app`, JSON on `/api`). `SubRouter.mount` erases `U` while carrying proved auth/CSRF theorems (`run_requires_auth`, `run_enforces_csrf`), and `Route.under` preserves typed `Route.link` prefixes. Unmatched methods on a matched path return `405 Method Not Allowed` with an `Allow` header.
- **Proof combinator `Router.forall_routes`:** Lifts per-endpoint properties (and `forall_routes_auth_pure`) across all mounted sub-routers without positional `rcases` chains.

## 4. Proof Ergonomics Gate Results (`P2-0`)

Measured on the initial `P2-0` Rookery slice prototype prior to promoting the API into production `Lanes/Db/` and `Lanes/Web/Http/` (compiled with `lake build --wfail`, zero `sorry`, all gated to `[propext, Classical.choice, Quot.sound]`):

| Theorem | Proof Size | Baseline Comparison |
| :--- | :--- | :--- |
| `rookery_preserves_postsForeignKey` (`posts.author ∈ members`, 7 cmds incl. cascade delete) | **29 LOC** (27 body) | Unproved in `examples/rookery/Proofs/Domain.lean` (490 LOC) |
| `rookery_preserves_postsBounded` (`countWhere ≤ maxPosts`, 7 cmds) | **30 LOC** (28 body) | Unproved in `examples/rookery/Proofs/Domain.lean` (490 LOC) |
| `timeline_preserves_invariants` (keyset + `= ANY` + `IS NULL`) | **1 LOC** | Automatic via `DbM.Query.preserves_all` |
| `counter_preserves_within` (`[0, cfg.limit]`) | **22 LOC** (20 body) | Clean `db_wp` + `omega` |
| `rookeryRouter_requires_auth` / `rookeryRouter_mounted_anon_pure` | **10 LOC / 29 LOC** | Eliminates 565 LOC positional `rcases` in `examples/rookery/Proofs/Web.lean` |
