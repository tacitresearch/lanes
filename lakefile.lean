import Lake
open Lake DSL System

/-! A Lake file in Lean rather than TOML because TOML cannot build C. -/

package lanes where
  version := v!"0.0.2"
  description := "Verified software in Lean 4: actors with pure step functions, a model checker, proofs and a runtime"
  keywords := #["software-verification", "actors", "model-checking", "distributed-systems", "web"]
  license := "Apache-2.0"
  testDriver := "lanesTest"
  -- Lake's local artifact cache: each output is stored once per toolchain, by
  -- its content, and shared by every checkout and application on the machine (AGENTS.md, "Build
  -- and checks"). A dependency that sets neither option takes the workspace root's.
  enableArtifactCache := true
  -- The outputs are also hard-linked into `.lake/build`, where `lake exe`, `lanes lint`,
  -- `docs/api`, CI's caches and the scripts read them.
  restoreAllArtifacts := true
  -- No remote cache yet (#98). It goes here: `downloadCacheService := "<name>"`, with a
  -- `cache_service <name> := …` declared below the package.

/-- `native/lanes.c`: SHA-256, HMAC, a comparison and Argon2id from the OpenSSL that `native/tls.c`
uses, declared in the same way, and `fsync` and a timed wait. -/
target native pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "lanes.c")
  buildO (pkg.buildDir / "native" / "lanes.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/tls.c`, which declares the OpenSSL functions it calls itself: they come from the
OpenSSL that Lean's toolchain ships and links into every executable, which has no headers. -/
target tls pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "tls.c")
  buildO (pkg.buildDir / "native" / "tls.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/verify.c`, a signature checked by the same OpenSSL, declared in the same way. -/
target verify pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "verify.c")
  buildO (pkg.buildDir / "native" / "verify.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/sign.c`, signatures made by the same OpenSSL with a private key, declared in the same way. -/
target sign pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "sign.c")
  buildO (pkg.buildDir / "native" / "sign.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/loop.c`: non-blocking sockets and their readiness, for the loop a core runs. -/
target loop pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "loop.c")
  buildO (pkg.buildDir / "native" / "loop.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/aead.c`, AES-256-GCM and ChaCha20-Poly1305 from the same OpenSSL, declared in the same way. -/
target aead pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "aead.c")
  buildO (pkg.buildDir / "native" / "aead.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- `native/curve.c`, Ed25519, X25519 and P-256 from the same OpenSSL, declared in the same way. -/
target curve pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "curve.c")
  buildO (pkg.buildDir / "native" / "curve.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

@[default_target]
lean_lib Lanes where
  -- The services and the optional parts of the standard library (CBOR, CSV, Base32, UTF-16,
  -- varints, quoted-printable, floats as decimals, paths and globs, the HTML sanitizer,
  -- WebSockets, mail, authenticated encryption, Ed25519, X25519, P-256 and HKDF) are roots
  -- of their own, not imported by `Lanes`: a program that does not import one does not build it
  -- or link it.
  roots := #[`Lanes, `Lanes.Proofs, `Lanes.Semantics, `Lanes.Testing, `Lanes.Testing.FindSound,
    `Lanes.Testing.FindActorSound, `Lanes.Services,
    `Lanes.Services.S3.Testing, `Lanes.Lib.Encoding.Cbor, `Lanes.Lib.Encoding.Cbor.Sound,
    `Lanes.Lib.Encoding.Csv, `Lanes.Lib.Encoding.CsvSound, `Lanes.Lib.Path, `Lanes.Lib.PathSound,
    `Lanes.Lib.Glob, `Lanes.Web.Html.Sanitize, `Lanes.Web.Html.SanitizeSound,
    `Lanes.Web.Http.WebSocket, `Lanes.Web.Http.WebSocketSound,
    `Lanes.Web.Http.WebSocketSession, `Lanes.Web.Http.WebSocketSessionSound,
    `Lanes.Lib.Mail, `Lanes.Lib.Mail.Sound, `Lanes.Lib.Encoding.Base32, `Lanes.Lib.Encoding.Utf16,
    `Lanes.Lib.Encoding.Varint, `Lanes.Lib.Encoding.QuotedPrintable,
    `Lanes.Lib.Encoding.QuotedPrintableSound, `Lanes.Lib.Crypto.Aead, `Lanes.Lib.Crypto.Ed25519,
    `Lanes.Lib.Crypto.X25519, `Lanes.Lib.Crypto.P256, `Lanes.Lib.Crypto.Hkdf,
    `Lanes.Lib.Encoding.Float,
    `Lanes.Lib.Encoding.FloatSound]
  moreLinkObjs := #[native, tls, verify, sign, aead, curve, loop]
  needs := #[`@/liveScript]

/-- SQLite's amalgamation as released, vendored in `native/sqlite/` (`TRUSTED.md`), with no
extension loading and no float in what Lanes declares. `SQLITE_DISABLE_LFS` keeps it to the
symbols of the glibc Lean links against; `off_t` is 64 bits on every 64-bit system. -/
target sqliteAmalgamation pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "sqlite" / "sqlite3.c")
  buildO (pkg.buildDir / "native" / "sqlite3.o") src #[]
    #["-O2", "-fPIC", "-DNDEBUG", "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION",
      "-DSQLITE_DQS=0", "-DSQLITE_DEFAULT_MEMSTATUS=0", "-DSQLITE_OMIT_DEPRECATED",
      "-DSQLITE_OMIT_SHARED_CACHE", "-DSQLITE_LIKE_DOESNT_MATCH_BLOBS", "-DSQLITE_DISABLE_LFS"]

/-- `native/sqlite.c`, the binding of `Lanes/Services/Sqlite/IO/Binding.lean`. -/
target sqliteBinding pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "native" / "sqlite.c")
  let header ← inputTextFile (pkg.dir / "native" / "sqlite" / "sqlite3.h")
  buildO (pkg.buildDir / "native" / "sqlite.o") (src.zipWith (fun c _ => c) header)
    #["-I", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "native" / "sqlite").toString]
    #["-O2", "-fPIC", "-DNDEBUG", "-Wall"]

/-- The SQLite service, a library of its own so that only a program that imports a module of
`Lanes.Services.Sqlite` builds and links SQLite. Declared after `Lanes`, whose root `Lanes` would
also take these modules: Lake gives a module to the last library that takes it. -/
lean_lib LanesSqlite where
  globs := #[.andSubmodules `Lanes.Services.Sqlite]
  moreLinkObjs := #[sqliteBinding, sqliteAmalgamation]

/-! Files that modules embed with `include_str`, which Lake does not track. A library that `needs`
them mixes their hashes into each of its modules' traces, so that neither `.lake/build` nor the
artifact cache serves a module built from older copies. A new `include_str` adds its file here. -/

/-- The client of live routes, which `Lanes.Web.IO.Live` embeds. -/
input_file liveScript where
  path := "Lanes/Web/IO/live.js"
  text := true

/-- The template of `lanes new`, embedded by `LanesCli.New` and `Tests.New`. -/
input_dir templates where
  path := "LanesCli/templates"
  text := true

/-- The `lean-toolchain` that `LanesCli.New` copies into a new app. -/
input_file leanToolchain where
  path := "lean-toolchain"
  text := true

/-- The test keys `Tests.Sign` and `Tests.Aws.CloudFront` embed. -/
input_dir botocoreKeys where
  path := "oracles/botocore/keys"
  text := true

/-- Google's discovery document and keys as recorded, which `Tests.Oidc.Google` embeds. -/
input_dir googleRecorded where
  path := "oracles/google"
  text := true

/-- Project Wycheproof's vectors, which `Tests.Wycheproof` embeds. -/
input_dir wycheproof where
  path := "oracles/wycheproof"
  text := true

@[default_target]
lean_lib Tests where
  globs := #[.submodules `Tests]
  needs := #[`@/templates, `@/botocoreKeys, `@/googleRecorded, `@/wycheproof]

@[default_target]
lean_exe lanesTest where
  root := `Tests.Main
  needs := #[`@/lanesStopChild, `@/lanesSqliteChild]

/-- The process the stop test of `lanesTest` stops: a binary of its own, which imports `Lanes`
alone, so that each start is not the initialisation of every test module. -/
lean_exe lanesStopChild where
  root := `Tests.StopChildMain

/-- A program served on SQLite as an application serves it, which `Tests/Sqlite/Store.lean` runs. -/
lean_exe lanesSqliteChild where
  root := `Tests.SqliteChildMain

@[default_target]
lean_exe lanesCheck where
  root := `Tests.CheckMain

/-- The pure oracles (`oracles/README.md`): ours against reference implementations; needs `go` and `python3`. -/
@[default_target]
lean_exe lanesOracle where
  root := `Tests.OracleMain

/-- The service oracles (`oracles/README.md`): our clients against real or reference services,
checked against our models of them; each fails unless its service is named. -/
@[default_target]
lean_exe lanesServiceOracle where
  root := `Tests.ServiceMain

lean_lib LanesCli where
  globs := #[.submodules `LanesCli]
  needs := #[`@/templates, `@/leanToolchain]

/-- The `lanes` command. -/
@[default_target]
lean_exe lanes where
  root := `LanesCli.Main

