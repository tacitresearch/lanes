# Flight Sprint Report (`sprint/flight-2026-12`)

Autonomous engineering sprint branched off `main`. **Nothing has been pushed or merged to `main`.** Every change was opened as a PR targeting `sprint/flight-2026-12`, run through GitHub CI and Codex cross-model review, audited, and merged here only after green CI.

---

## Merged PRs

- **PR #1250 (`#1182`)** — *test: fix macOS live CI flakes in TLS 600-request loop and DNS deadline bounds.* Fixed two concrete test bugs: `Peer.until` looping `[0:256]` for 600 pipelined TLS responses (raised to `4096`), and `deadlineTest` asserting `90 ≤ lookup_ms < 2000` on a 100 ms libuv timer (now tracks `slowDone` directly with 200 ms deadline and `[100, 4000)` bounds). CI green + Codex LGTM.
- **PR #1249 (`#1237`)** — *ci: run examples PostgreSQL tests in PR CI and include shelf in nightly services.* Enabled `scripts/with-postgres` + `LANES_REQUIRE=postgres` for `services` (`payments`, `shelf`) and `web` (`chat`, `site`) in PR CI, and added `examples/shelf` to nightly `services.yml`. CI green (including `macos-test`, `windows`, `examples (services/web)`) + Codex LGTM.
- **PR #1251 (`#1239` Part 2a)** — *feat(static): add `Asset.fingerprinted` with content-hashed URLs and serving proofs.* Added 16-hex-char (64-bit) SHA-256 content-hashed URLs (`fingerprintOf`, `fingerprintSegment`, `fingerprintPath`, `Asset.fingerprinted` via retained `Asset.immutable`), 4 axiom-gated theorems, unit tests, and docs. Addressed both Codex P1 review findings (retained `Asset.immutable` for externally fingerprinted assets; qualified 64-bit SHA-256 truncation in docstring). CI green + Codex LGTM.
- **PR #1252 (`#1241` Item C)** — *feat(route): accept optional `query` on `Route.get`/etc. and remove separate params combinator.* Added optional `(query : Query β := by exact .unit)` to `Route.get`/`head`/`post`/`put`/`patch`/`delete`/`options`/`catchAllGet`, deleted the parallel params combinator, updated `examples/rookery`, tests, and docs. CI green + Codex LGTM.
- **PR #1253 (`#975`)** — *feat(http): extract pure HTTP client pool state machine (`Origins` + `Attempt`).* Replaced the racy 3-ref IO pool state in `Lanes/Web/IO/Client.lean` with a single atomic `IO.Ref` driving pure `ClientPool.Origins` (bounded true-LRU eviction) and `ClientPool.Attempt` (monotonic total deadline, bounded idle skips, safe-only single stale retry), with 20 proved & axiom-gated theorems in `ClientPoolSound.lean` and exhaustive `Check.search` model checks. Addressed Codex P0/P1 findings (fresh remaining deadline before every checkout; rejecting expired completions at/past deadline; tightened model-check witnesses). All 23 CI jobs green.
- **PR #1257 (`#1138`)** — *feat(jobs): discharge `fitsHeadroom` for concrete jobs and remove hypothesis from `Shop.placeOrder_places`.* Added exact `JobRow.rowBytes_eq` wire-byte formula, `Queue.fitsHeadroom_of_bounds`, and `Json.PrinterSound` UTF-8 byte-size upper bounds (4 new axiom-gated theorems), unconditionally proved `Shop.placedCharge_fitsHeadroom`, removed the `fitsHeadroom` hypothesis from `examples/payments`'s `Shop.placeOrder_places`, updated `examples/payments/SPEC.md`, and verified `app_mutants.py payments`. All 23 CI jobs green + Codex LGTM on first pass.
- **PR #1256 (`#1241` Item D)** — *feat(db): typed `KeysetOrder` and `KeysetPage` tying keyset cursors to `OrderBy`.* Added `KeysetOrder t C` (with named cursor projections, e.g., `KeysetOrder posts TimelineCursor`) and flag-free `KeysetPage C` (`.first | .after c | .atOrAfter c`), deleted `KeysetCursor.of1/of2/of3`, added 6 axiom-gated alignment/strict-ordering theorems, and migrated `examples/rookery`, tests, and `docs/COOKBOOK.md`. Addressed Codex P1 Tiger-Style findings (eliminated positional tuples and boolean `inclusive` flags; note callers wanting tie-free pagination include the primary key as final cursor column, as Rookery does). All 22 CI jobs green.

---

## Skeptical Triage Decisions (Skipped / Deferred / Redesigned)

### Human-Decision Issues (Deferred by Plan)
- **#96** (*Owner: tag v0.1.0 and confirm the compatibility promise*) — owner decision.
- **#97** (*Owner: license details and contribution policy*) — owner/legal decision.
- **#361** (*Launch: deploy a public demo and write it up*) — launch/public-facing decision.

### Wave 1 (`v0.1.x`) Triage
- **#1236** (*Router: a route mounted under a sub-router prefix can be linked without its prefix*) — **Skipped (proposed design non-viable; clean alternative noted).**
  - *Why:* `Endpoint S E Cmd U Env C A` erases `(α, β)` so `sub.route ep` cannot recover a typed `Route α β`; `SubRouter` depends on runtime `Settings` while `Views.lean` imports `Routes.lean` before `Router.lean`; and 5 of `rookery`'s 6 API routes are intentionally mounted in both `browserSubRouter` (`[]`) and `apiSubRouter` (`["api"]`), so unprefixed `Route` values must remain linkable. Furthermore, `Route.match?_link`, `Route.under_link`, and `Router.decide_link` already prove the round-trip for `sub.under route`.
  - *Recommended clean fix if ever pursued:* Delete `SubRouter.prefixSegs` altogether (only 2 call sites in the repo: `rookery` and `Auth/Callback.lean`, which already builds `beginRoute prefixSegs`) and pass prefixed routes directly — negative LOC, makes the bug structurally impossible.
- **#1157** (*`.env` does not reach libpq-style, AWS and proxy variables*) — **Deferred (low ROI vs. plumbing/warning cost).**
  - *Why:* Claim holds (and is documented in `TRUST.md` and `docs/DEPLOY.md`). However, `Environment.load` runs at the top of `main` and immediately warns on unread `.env` keys before `App.run`/Postgres/Proxy/S3 execute; `Proxy.fromEnv`, `SigV4.credentialsFromEnv`, and `S3.Credentials.find` have zero callers in `examples/` (`shelf` already reads AWS vars via `Environment.Reader`); and `DATABASE_URL` in `.env` already covers local dev. Threading `dotenv` through `Environment.load` → `App.EnvConfig` → `LinkedStore` → `Postgres.App.store` + suppressing false unread warnings touches ~12 files for a dev-only convenience.
- **#1238** (*Examples: a `--dev` mode that runs `shelf` and `payments` on the test fakes*) — **Skipped (violates `lanes lint` boundary & fakes aren't browser-ready).**
  - *Why:* `lanes lint` (`importsTestModule`) explicitly forbids production app modules (`Main.lean`, `Serve.lean`) from importing `Lanes.Testing.*` or `Tests.*`. Shipping fake OAuth/S3/Stripe servers inside production `Main.lean` violates clean prod/test separation, and the existing fakes are not drop-in browser dev servers (S3 fake lacks CORS headers for `upload.js`, Stripe fake doesn't auto-dispatch webhooks, OAuth fake is designed for automated test clients). If desired later, it should be a separate `Tests/` demo executable rather than a `--dev` flag in production `Main.lean`.
- **#1241** (*DX polish: six small library gaps found by the #1088 audit*) — **Split by item:**
  - **C (`Route.get` optional `query` + remove separate params combinator)**: **Implementing** (clean S win).
  - **D (Keyset cursor decoupled from `OrderBy`)**: **Implementing with redesigned API** (`KeysetOrder t C` owning both `toOrderBy` and `after : C → KeysetCursor t`, rather than `order.after row`, because HTTP query-string handlers don't hold a full row `V` and `Sql.KeysetBound` requires a uniform `Order`).
  - **G (`lanes_data schema` support for `Queue` / `IdempotencyKeys`)**: **Implementing** (clean M win).
  - **E (Timed vendor idempotency key expiry)**: **Queued** (clean M win if kept off `Rpc.Server`).
  - **H (Unified `Instant`/`Duration` time types)**: **Deferred** — XL blast radius across 245+ lines of `DbMSound.lean`, `JobsSound`, `Auth/RowsSound`, and all 6 examples (and several cited conversions in `rookery`/`payments` are counts/amounts, not times). Deserves its own dedicated milestone PR.
  - **J (Invariant macro / elaborator)**: **Skipped** — reading `docStringExt` in an elaborator is fragile (multi-line docstrings, markdown, partial applications) and adds metaprogramming surface to save ~9 short strings.
- **#1239** (*`lanes dev`: browser refresh, assets from disk, and fingerprinted asset URLs*) — **Split by item:**
  - **Fingerprinted asset URLs**: **Implementing** (clean S win; replaces unhashed immutable assets with content-hashed URLs).
  - **`include_dir` elaborator**: **Skipped** — examples have 1–2 assets each and embedding a directory as `List Asset` loses compile-time typed `Asset` bindings for `.url` in HTML views.
  - **Serving `assets/` from disk under a dev flag**: **Skipped** — `Asset` and `Endpoint.static` are pure data with `EndpointSound` proofs; adding a dev-only disk IO bypass introduces dev/prod divergence for negligible gain over Lake incremental rebuilds.
- **#1086** (*Setup: `lanes new` needs a host project and has no options*) — **Narrowed:**
  - `lanes dev` and `lanes routes` are already implemented.
  - **Implementing:** standalone `lanes` install/bootstrap (install script + compiled-in release version fallback) and a first-app tutorial walkthrough.
  - **Skipped:** combinatorial template flag matrix (`--db`/`--api`/`--fewer-tests`) which multiplies template/SPEC.md maintenance cost.
- **#1237** (*Examples' PostgreSQL tests skip in PR CI, and `shelf`'s run nowhere*) — **Implementing** (real CI gap; note `counter` has no PG test, only `payments`, `shelf`, `chat`, and `rookery` do).
- **#1182** (*macOS live CI flakes on core timing tests*) — **Implementing** (found two concrete bugs: `Peer.until` loops `[0:256]` for 600 responses, and `HttpClient.deadlineTest` uses a tight `90 ≤ lookup_ms < 2000` margin on a 100 ms libuv timer).
- **#1248** (*Nightly workflow failure: Services*) — **Investigating/fixing** (`examples/payments`'s `lake exe check --large` hit the 8M-state bound and returned `BOUNDED`, exit code 2).
