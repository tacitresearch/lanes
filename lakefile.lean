import Lake
open Lake DSL System

/-! A Lake file in Lean rather than TOML because TOML cannot build C. -/

package lanes where
  version := v!"0.1.0"
  description := "Full-stack, formally verified web applications in Lean 4: pure SERIALIZABLE transactions, typed HTML, a model checker, proofs, and a per-core runtime"
  keywords := #["software-verification", "web", "database", "model-checking", "distributed-systems"]
  license := "Apache-2.0"
  testDriver := "lanesTest"
  -- Lake's local artifact cache: each output is stored once per toolchain, by
  -- its content, and shared by every checkout and application on the machine (AGENTS.md, "Build
  -- and checks"). A dependency that sets neither option takes the workspace root's.
  enableArtifactCache := true
  -- The outputs are also hard-linked into `.lake/build`, where `lake exe`, `lanes lint`,
  -- `docs/api`, CI's caches and the scripts read them.
  restoreAllArtifacts := true
  preferReleaseBuild := true
  releaseRepo := "https://github.com/tacitresearch/lanes"
  -- No remote cache yet (#98). It goes here: `downloadCacheService := "<name>"`, with a
  -- `cache_service <name> := …` declared below the package.

private def cFlags : Array String :=
  let warn := #["-Wall", "-Wextra", "-Werror", "-Wstrict-prototypes", "-Wshadow"]
  if System.Platform.isWindows then #["-O2", "-DNDEBUG"] ++ warn
  else #["-O2", "-fPIC", "-DNDEBUG"] ++ warn

/-- `native/lanes.c`: SHA-256, HMAC, PBKDF2, constant-time comparison and Argon2id from the
OpenSSL that `native/ossl_abi.h` declares. -/
target native pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "lanes.c")
  let abi ← inputTextFile (pkg.dir / "native" / "ossl_abi.h")
  buildO (pkg.buildDir / "native" / "lanes.o") (src.zipWith (fun c _ => c) abi)
    #["-isystem", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native").toString] cFlags

/-- `native/tls.c`: TLS sessions and `stat(2)` helpers over the OpenSSL `native/ossl_abi.h`
declares. -/
target tls pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "tls.c")
  let abi ← inputTextFile (pkg.dir / "native" / "ossl_abi.h")
  buildO (pkg.buildDir / "native" / "tls.o") (src.zipWith (fun c _ => c) abi)
    #["-isystem", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native").toString] cFlags

/-- `native/verify.c`: signature verification over the OpenSSL `native/ossl_abi.h` declares. -/
target verify pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "verify.c")
  let abi ← inputTextFile (pkg.dir / "native" / "ossl_abi.h")
  buildO (pkg.buildDir / "native" / "verify.o") (src.zipWith (fun c _ => c) abi)
    #["-isystem", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native").toString] cFlags

/-- `native/wepoll/wepoll.c`: IOCP-backed epoll drop-in for Windows, vendored as released
(`TRUST.md`), compiled and linked only on Windows. -/
target wepoll pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "wepoll" / "wepoll.c")
  buildO (pkg.buildDir / "native" / "wepoll.o") src #[] #["-O2", "-DNDEBUG"]

/-- `native/loop.c`: non-blocking sockets and their readiness, for the loop a core runs. -/
target loop pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "loop.c")
  if System.Platform.isWindows then
    let header ← inputTextFile (pkg.dir / "native" / "wepoll" / "wepoll.h")
    buildO (pkg.buildDir / "native" / "loop.o") (src.zipWith (fun c _ => c) header)
      #["-isystem", (← getLeanIncludeDir).toString, "-isystem", (pkg.dir / "native" / "wepoll").toString]
      cFlags
  else
    buildO (pkg.buildDir / "native" / "loop.o") src
      #["-isystem", (← getLeanIncludeDir).toString] cFlags

/-- `native/aead.c`: AES-256-GCM and ChaCha20-Poly1305 over the OpenSSL `native/ossl_abi.h`
declares. -/
target aead pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "aead.c")
  let abi ← inputTextFile (pkg.dir / "native" / "ossl_abi.h")
  buildO (pkg.buildDir / "native" / "aead.o") (src.zipWith (fun c _ => c) abi)
    #["-isystem", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native").toString] cFlags

/-- Lean production umbrella (`LanesLib` + `LanesDb` + `LanesWeb`): zero checker, verification
model, or proof code. Declared before the `Lanes.*` sub-libraries because Lake's `Package.findModule?`
searches `leanLibs` in reverse (`findSomeRev?`), so each sub-library below claims its own subtree. -/
@[default_target]
lean_lib Lanes where
  roots := #[`Lanes]
  globs := #[.one `Lanes]

/-- Pure stdlib, data declarations, encodings, crypto, networking, time, and environment (`Lanes/Data/`, `Lanes/Lib/`). -/
@[default_target]
lean_lib LanesLib where
  roots := #[`Lanes.Data, `Lanes.Lib]
  globs := #[.submodules `Lanes.Data, .submodules `Lanes.Lib]
  moreLinkObjs :=
    if System.Platform.isWindows then #[native, tls, verify, aead, loop, wepoll]
    else #[native, tls, verify, aead, loop]
  moreLinkArgs := if System.Platform.isWindows then #["-lws2_32", "-lcrypt32"] else #[]

/-- Low-level runtime primitives: clock, environment, logging, signals, offload, socket I/O, and loop hooks (`Lanes/Runtime/`). -/
@[default_target]
lean_lib LanesRuntime where
  roots := #[`Lanes.Runtime]
  globs := #[.submodules `Lanes.Runtime]

/-- Typed database layer: transactions, queries, migrations, jobs, live watches, and store interface (`Lanes/Db/`). -/
@[default_target]
lean_lib LanesDb where
  roots := #[`Lanes.Db]
  globs := #[.submodules `Lanes.Db]

/-- HTTP, HTML, auth, live routes, and web IO (`Lanes/Web/`), the sole owner of `@/liveScript`, `@/htmxScript` and `@/htmxLanesScript`. -/
@[default_target]
lean_lib LanesWeb where
  roots := #[`Lanes.Web]
  globs := #[.submodules `Lanes.Web]
  needs := #[`@/liveScript, `@/htmxScript, `@/htmxLanesScript]

/-- Transition specs, the remote-service model, models of outside services, and co-located `*Model` modules
(`Lanes/Model/`, `Lanes/Outside/`, plus `*Model.lean`). -/
@[default_target]
lean_lib LanesModel where
  roots := #[`Lanes.Model, `Lanes.Outside]
  globs := #[
    .andSubmodules `Lanes.Model,
    .submodules `Lanes.Outside,
    .one `Lanes.Db.DbMModel
  ]

/-- Model checker, lasso liveness, DST, and co-located `*Check` modules. -/
@[default_target]
lean_lib LanesCheck where
  roots := #[`Lanes.Check]
  globs := #[
    .andSubmodules `Lanes.Check,
    .one `Lanes.Db.LeaseCheck
  ]

/-- Shared proof helpers, framework proof/semantics umbrellas, and all co-located `*Sound`
modules (matching `LanesCli/Layers.lean`). Declared after `LanesLib`/`LanesDb`/`LanesWeb`/
`LanesModel`/`LanesCheck` so `Package.findModule?` assigns every `*Sound` module to `LanesProofs`. -/
@[default_target]
lean_lib LanesProofs where
  roots := #[`Lanes.Proofs, `Lanes.Proof]
  globs := #[
    .one `Lanes.Proofs,
    .submodules `Lanes.Proof,
    .one `Lanes.Check.DstSound,
    .one `Lanes.Check.LassoSound,
    .one `Lanes.Check.SearchSound,
    .one `Lanes.Check.ServiceSound,
    .one `Lanes.Check.ServiceStoreSound,
    .one `Lanes.Check.ServiceTasksSound,
    .one `Lanes.Data.TimeSound,
    .one `Lanes.Db.AppWritesSound,
    .one `Lanes.Db.DbMSound,
    .one `Lanes.Db.DbMStoreSound,
    .one `Lanes.Db.FootprintSound,
    .one `Lanes.Db.JobsSound,
    .one `Lanes.Db.LeaseRecordsSound,
    .one `Lanes.Db.LeaseSound,
    .one `Lanes.Db.LeaseTasksSound,
    .one `Lanes.Db.LeaseTxnSound,
    .one `Lanes.Db.LiveSound,
    .one `Lanes.Db.MigrationSound,
    .one `Lanes.Db.IdempotencySound,
    .one `Lanes.Db.VersionSound,
    .one `Lanes.Lib.Encoding.CsvSound,
    .one `Lanes.Lib.Encoding.DerSound,
    .one `Lanes.Lib.Encoding.Json.BasicSound,
    .one `Lanes.Lib.Encoding.Json.ParserSound,
    .one `Lanes.Lib.Encoding.Json.PlainSound,
    .one `Lanes.Lib.Encoding.Json.PrinterSound,
    .one `Lanes.Lib.LogSound,
    .one `Lanes.Lib.Net.ChannelSound,
    .one `Lanes.Lib.Net.DialSound,
    .one `Lanes.Lib.Net.UrlSound,
    .one `Lanes.Web.Auth.RowsSound,
    .one `Lanes.Web.Auth.TokenSound,
    .one `Lanes.Web.Html.BasicSound,
    .one `Lanes.Web.Html.HtmxSound,
    .one `Lanes.Web.Html.SanitizeSound,
    .one `Lanes.Web.Http.AcceptSound,
    .one `Lanes.Web.Http.ConnSound,
    .one `Lanes.Web.Http.CookieSound,
    .one `Lanes.Web.Http.CorsSound,
    .one `Lanes.Web.Http.RouterSound,
    .one `Lanes.Web.Http.Router.LoopbackSound,
    .one `Lanes.Web.Http.GateSound,
    .one `Lanes.Web.Http.LiveWireSound,
    .one `Lanes.Web.LiveStateSound,
    .one `Lanes.Web.MailSound,
    .one `Lanes.Web.ServerConfigSound,
    .one `Lanes.Web.Http.ClientSound,
    .one `Lanes.Web.Http.MediaTypeSound,
    .one `Lanes.Web.Http.MultipartSound,
    .one `Lanes.Runtime.OffloadSound,
    .one `Lanes.Web.Http.OpsSound,
    .one `Lanes.Web.Http.ReadRequestSound,
    .one `Lanes.Web.Http.RouteSound,
    .one `Lanes.Web.Http.SigV4Sound,
    .one `Lanes.Web.Http.SseSound,
    .one `Lanes.Web.Http.StreamingSound,
    .one `Lanes.Web.Http.WebSocketSessionSound,
    .one `Lanes.Web.Http.WebSocketSound,
    .one `Lanes.Web.Http.WireSound
  ]

/-- Testing kit and counterexample search (`Lanes/Testing/`), never linked in serving binaries. -/
@[default_target]
lean_lib LanesTesting where
  roots := #[`Lanes.Testing]
  globs := #[.andSubmodules `Lanes.Testing]

/-- Opt-in external service clients and models (`Postgres`, `Redis`, `S3`, `Oidc`). -/
@[default_target]
lean_lib LanesServices where
  roots := #[`Lanes.Services]
  globs := #[.one `Lanes.Services, .andSubmodules `Lanes.Services.Postgres,
    .andSubmodules `Lanes.Services.Redis, .andSubmodules `Lanes.Services.S3,
    .andSubmodules `Lanes.Services.Oidc]

/-- SQLite's amalgamation as released, vendored in `native/sqlite/` (`TRUST.md`), with no
extension loading and no float in what Lanes declares. `SQLITE_DISABLE_LFS` keeps it to the
symbols of the glibc Lean links against; `off_t` is 64 bits on every 64-bit system. -/
target sqliteAmalgamation pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "sqlite" / "sqlite3.c")
  let base := #["-O2", "-DNDEBUG", "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION",
    "-DSQLITE_DQS=0", "-DSQLITE_DEFAULT_MEMSTATUS=0", "-DSQLITE_OMIT_DEPRECATED",
    "-DSQLITE_OMIT_SHARED_CACHE", "-DSQLITE_LIKE_DOESNT_MATCH_BLOBS"]
  let flags := if System.Platform.isWindows then base else base ++ #["-fPIC", "-DSQLITE_DISABLE_LFS"]
  buildO (pkg.buildDir / "native" / "sqlite3.o") src #[] flags

/-- `native/sqlite.c`, the binding of `Lanes/Services/Sqlite/IO/Binding.lean`. -/
target sqliteBinding pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "sqlite.c")
  let header ← inputTextFile (pkg.dir / "native" / "sqlite" / "sqlite3.h")
  buildO (pkg.buildDir / "native" / "sqlite.o") (src.zipWith (fun c _ => c) header)
    #["-isystem", (← getLeanIncludeDir).toString, "-isystem", (pkg.dir / "native" / "sqlite").toString]
    cFlags

/-- The SQLite service, a library of its own so that only a program that imports a module of
`Lanes.Services.Sqlite` builds and links SQLite. Declared after `LanesServices` because Lake's
`Package.findModule?` searches `leanLibs` in reverse (`findSomeRev?`). -/
lean_lib LanesSqlite where
  roots := #[`Lanes.Services.Sqlite]
  globs := #[.andSubmodules `Lanes.Services.Sqlite]
  moreLinkObjs := #[sqliteBinding, sqliteAmalgamation]

/-! Files that modules embed with `include_str`, which Lake does not track. A library that `needs`
them mixes their hashes into each of its modules' traces, so that neither `.lake/build` nor the
artifact cache serves a module built from older copies. A new `include_str` adds its file here. -/

/-- The client of live routes, which `Lanes.Web.IO.Live` embeds. -/
input_file liveScript where
  path := "Lanes/Web/IO/live.js"
  text := true

/-- htmx, vendored, which `Lanes.Web.Html.Form` embeds in `Hx.script`. -/
input_file htmxScript where
  path := "Lanes/Web/Html/htmx.min.js"
  text := true

/-- The lines after htmx in `Hx.script`: its settings, and the page's CSRF token sent. -/
input_file htmxLanesScript where
  path := "Lanes/Web/Html/htmx-lanes.js"
  text := true

/-- The template of `lanes new`, embedded by `LanesCli.New` and `LanesTests.New`. -/
input_dir templates where
  path := "LanesCli/templates"
  text := true

/-- The `lean-toolchain` that `LanesCli.New` copies into a new app. -/
input_file leanToolchain where
  path := "lean-toolchain"
  text := true

/-- Google's discovery document and keys as recorded, which `LanesTests.Oidc.Google` embeds. -/
input_dir googleRecorded where
  path := "oracles/google"
  text := true

/-- Project Wycheproof's vectors, which `LanesTests.Wycheproof` embeds. -/
input_dir wycheproof where
  path := "oracles/wycheproof"
  text := true

@[default_target]
lean_lib LanesTests where
  globs := #[.submodules `LanesTests]
  needs := #[`@/templates, `@/googleRecorded, `@/wycheproof]

@[default_target]
lean_exe lanesTest where
  root := `LanesTests.Main
  needs := #[`@/lanesStopChild, `@/lanesSqliteChild]

/-- The process the stop test of `lanesTest` stops: a binary of its own, which imports `Lanes`
alone, so that each start is not the initialisation of every test module. -/
lean_exe lanesStopChild where
  root := `LanesTests.StopChildMain

/-- The page `scripts/live_browser_test.py` checks `live.js`'s fragments on in a real browser. -/
lean_exe lanesLiveFixture where
  root := `LanesTests.LiveFixtureMain

/-- WebSocket echo server for the Autobahn conformance suite (`scripts/autobahn.py`). -/
lean_exe lanesAutobahnEcho where
  root := `LanesTests.AutobahnEchoMain

/-- A program served on SQLite as an application serves it, which `LanesTests/Sqlite/Store.lean` runs. -/
lean_exe lanesSqliteChild where
  root := `LanesTests.SqliteChildMain

@[default_target]
lean_exe lanesCheck where
  root := `LanesTests.CheckMain

/-- The pure oracles (`oracles/README.md`): ours against reference implementations; needs `go` and `python3`. -/
@[default_target]
lean_exe lanesOracle where
  root := `LanesTests.OracleMain

/-- The service oracles (`oracles/README.md`): our clients against real or reference services,
checked against our models of them; each fails unless its service is named. -/
@[default_target]
lean_exe lanesServiceOracle where
  root := `LanesTests.ServiceMain

lean_lib LanesCli where
  globs := #[.submodules `LanesCli]
  needs := #[`@/templates, `@/leanToolchain]

/-- The `lanes` command. -/
@[default_target]
lean_exe lanes where
  root := `LanesCli.Main

/-- `lanesReach` (`LanesReach/Main.lean`): the checks that read the built modules, and so link
`Lean`. Nothing imports it. -/
@[default_target]
lean_lib LanesReach where
  globs := #[.submodules `LanesReach]

@[default_target]
lean_exe lanesReach where
  root := `LanesReach.Main
  -- The receipt loads the modules' extensions, running their initializers in the interpreter,
  -- which reaches the `Init` functions they call (`IO.getRandomBytes`) by this binary's symbols.
  supportInterpreter := true
