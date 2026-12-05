import Lake
open Lake DSL System

/-! A Lake file in Lean rather than TOML because TOML cannot build C. -/

package lanes where
  version := v!"0.0.4"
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
  if System.Platform.isWindows then #["-O2", "-DNDEBUG", "-Wall"]
  else #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/lanes.c`: SHA-256, HMAC, a comparison and Argon2id from the OpenSSL that `native/tls.c`
uses, declared in the same way, and a timed wait. -/
target native pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "lanes.c")
  buildO (pkg.buildDir / "native" / "lanes.o") src
    #["-I", (← getLeanIncludeDir).toString] cFlags

/-- `native/tls.c`, which declares the OpenSSL functions it calls itself: they come from the
OpenSSL that Lean's toolchain ships and links into every executable, which has no headers. -/
target tls pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "tls.c")
  buildO (pkg.buildDir / "native" / "tls.o") src
    #["-I", (← getLeanIncludeDir).toString] cFlags

/-- `native/verify.c`, a signature checked by the same OpenSSL, declared in the same way. -/
target verify pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "verify.c")
  buildO (pkg.buildDir / "native" / "verify.o") src
    #["-I", (← getLeanIncludeDir).toString] cFlags

/-- `native/loop.c`: non-blocking sockets and their readiness, for the loop a core runs. -/
target loop pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "loop.c")
  buildO (pkg.buildDir / "native" / "loop.o") src
    #["-I", (← getLeanIncludeDir).toString] cFlags

/-- `native/aead.c`, AES-256-GCM and ChaCha20-Poly1305 from the same OpenSSL, declared in the same way. -/
target aead pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "aead.c")
  buildO (pkg.buildDir / "native" / "aead.o") src
    #["-I", (← getLeanIncludeDir).toString] cFlags

@[default_target]
lean_lib Lanes where
  -- Core, umbrella, proofs, and optional stdlib modules; `LanesAead`, `LanesDb`, `LanesWeb`,
  -- `LanesCheck`, `LanesTesting`, `LanesServices`, and `LanesSqlite` below claim their own
  -- subtrees so `live.js` only invalidates `LanesWeb` and optional C (`aead`, `sqlite`) is only
  -- linked when imported.
  roots := #[`Lanes, `Lanes.Proofs, `Lanes.Semantics,
    `Lanes.Lib.Encoding.Csv, `Lanes.Lib.Encoding.CsvSound,
    `Lanes.Lib.Encoding.Base32,
    `Lanes.Lib.Crypto.Hkdf]
  moreLinkObjs := #[native, tls, verify, loop]
  moreLinkArgs := if System.Platform.isWindows then #["-lws2_32", "-lcrypt32"] else #[]

/-- Authenticated encryption (`native/aead.c`), linked only when `Lanes.Lib.Crypto.Aead` is imported. -/
@[default_target]
lean_lib LanesAead where
  roots := #[`Lanes.Lib.Crypto.Aead]
  moreLinkObjs := #[aead]

/-- Typed database semantics, transactions, queries, and proofs (`Lanes/Db/`). -/
@[default_target]
lean_lib LanesDb where
  globs := #[.submodules `Lanes.Db]

/-- HTTP, HTML, live routes, and web IO (`Lanes/Web/`), the sole owner of `@/liveScript`. -/
@[default_target]
lean_lib LanesWeb where
  globs := #[.submodules `Lanes.Web]
  needs := #[`@/liveScript]

/-- Model checker and seeded random explorer (`Lanes/Check/`). -/
@[default_target]
lean_lib LanesCheck where
  globs := #[.submodules `Lanes.Check]

/-- Unified verification kernel: `Spec`, `Process`, `Outside`, `Rpc`, and `Check.Model` bridge (`Lanes/Model/`). -/
@[default_target]
lean_lib LanesModel where
  globs := #[.andSubmodules `Lanes.Model]

/-- Testing kit and counterexample search (`Lanes/Testing/`), never linked in serving binaries. -/
@[default_target]
lean_lib LanesTesting where
  globs := #[.andSubmodules `Lanes.Testing]

/-- Opt-in external service clients and models (`Postgres`, `Redis`, `S3`, `Oidc`). -/
@[default_target]
lean_lib LanesServices where
  globs := #[.one `Lanes.Services, .andSubmodules `Lanes.Services.Postgres,
    .andSubmodules `Lanes.Services.Redis, .andSubmodules `Lanes.Services.S3,
    .andSubmodules `Lanes.Services.Oidc]

/-- SQLite's amalgamation as released, vendored in `native/sqlite/` (`TRUSTED.md`), with no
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
    #["-I", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native" / "sqlite").toString]
    cFlags

/-- The SQLite service, a library of its own so that only a program that imports a module of
`Lanes.Services.Sqlite` builds and links SQLite. -/
lean_lib LanesSqlite where
  globs := #[.submodules `Lanes.Services.Sqlite]
  moreLinkObjs := #[sqliteBinding, sqliteAmalgamation]

/-! Files that modules embed with `include_str`, which Lake does not track. A library that `needs`
them mixes their hashes into each of its modules' traces, so that neither `.lake/build` nor the
artifact cache serves a module built from older copies. A new `include_str` adds its file here. -/

/-- The client of live routes, which `Lanes.Web.IO.Live` embeds. -/
input_file liveScript where
  path := "Lanes/Web/IO/live.js"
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
