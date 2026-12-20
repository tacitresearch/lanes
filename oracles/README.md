# Oracles

What Lanes is compared with, and what it is not compared with and why.
There are two kinds, kept apart:

- **Pure oracles** give one input to ours and to a reference implementation and compare the
  outputs, on generated inputs: `lake exe lanesOracle [--cases N] [--seed S] [--shard I/N] [package…]`. Each
  package is `LanesTests/Oracle/<Package>.lean`, the
  reference's program is in its folder here, and its answers to the first cases are kept in the
  folder's `answers.jsonl` (or another file, when two packages share a reference), which `lake test` replays
  and `--record` rewrites. Every difference is a `known` predicate with its reason, or a failure.
  A package is listed in one of the shards of `LanesTests/Oracle/All.lean`, which CI runs as jobs of
  their own (`--shard I/N`). The shards take about equal time in CI; put a new package in the
  shard whose CI job is shortest.
- **Service oracles** run our client against a real or reference implementation of a service and
  check the run against our model of it with `Rpc.Server.allows`: `oracles/moto/run.sh`,
  `oracles/postgres/run.sh` and `oracles/redis/run.sh` start the service, run `lake exe
  lanesServiceOracle` and stop it;
  `--record` rewrites the record in
  the folder, which `lake test` checks against the model again. An
  oracle whose service is not named fails.

Programs are built, and Python environments made, in `LANES_ORACLE_CACHE`, or `.lake/oracles`. A
Python environment is made with `LANES_PYTHON`, or `python3`, and made again when that Python
or the `requirements.txt` changes.
CI runs the pure oracles on every pull request (`.github/workflows/ci.yml`, job `oracle`) and the
service oracles nightly and by hand (`.github/workflows/services.yml`).
The data a script writes from a pinned source is written again and compared nightly
(`.github/workflows/data.yml`).

`lanes lint` checks this file (rule `oracles`): every folder here has a row in the first table;
every module of `Lanes/Lib/` and `Lanes/Web/`, but proofs and IO, has a row in the second,
every model of `Lanes/Outside/` one in the third, and every module of `Lanes/Services/` one in
the fourth, naming an oracle or saying why there is none;
every module a row names exists, and so does every path it cites.

## References

| Folder | Reference | Version | Pinned in | The reference for |
| --- | --- | --- | --- | --- |
| `oracles/go` | Go's standard library, `golang.org/x/time` and Prometheus's `expfmt` | Go 1.24.7, x/time 0.11.0, prometheus/common 0.67.5 | `oracles/go/go.mod`, `oracles/go/go.sum` | Base32, Base64, DER, CSV, HTML's character references, IP addresses, times, JSON, media types, rate limits, URLs, XML, the metrics page, multipart bodies, cookies; the HTTPS client's refusals of certificates (`oracles/go/tls`, live in `lake test`, `LanesTests/Tls.lean`); and, with Node and h11 (`oracles/go/requests/requests.py`, by hand), the request reader |
| `oracles/botocore` | botocore | 1.44.12 | `oracles/botocore/requirements.txt` | Signature Version 4 |
| `oracles/jwcrypto` | jwcrypto | 1.6.2 | `oracles/jwcrypto/requirements.txt` | JWS in compact form and JWK Sets |
| `oracles/websockets` | websockets, its Sans-I/O protocol | 15.0.1 | `oracles/websockets/requirements.txt` | A WebSocket server's side of a connection: frames, fragments, control frames and close codes |
| `oracles/moto` | moto's server, S3 | 5.2.6 | `oracles/moto/requirements.txt` | the recorded runs of the object store and multipart models, and of `POST` forms |
| `oracles/google` | Google's OpenID Connect provider: its discovery document and JWK Set | Fetched on 2026-11-27 | the files themselves | Google's sign-in preset (`LanesTests/Oidc/Google.lean`) |
| `oracles/wycheproof` | Project Wycheproof's test vectors (C2SP/wycheproof, Apache 2.0, `oracles/wycheproof/NOTICE`) | the commit `65ca494727a5` | `scripts/wycheproof.py`, which writes them | AES-256-GCM, ChaCha20-Poly1305 and HKDF-SHA-256 (`LanesTests/Wycheproof.lean`, in `lake test`) |
| `oracles/libpq` | libpq, the copy psycopg-binary's wheel ships, loaded with ctypes; the program refuses another major | 18, in psycopg-binary 3.3.9 | `oracles/libpq/requirements.txt` | PostgreSQL's connection strings, URIs and service file |
| `oracles/postgres` | PostgreSQL | 16.16, 17.12 and 18.7, and the distribution's 16, in CI; recorded on 18.7 | `oracles/postgres/build.sh` | the typed store's answers ("The typed store against PostgreSQL") |
| `oracles/hiredis` | hiredis's C library, the copy the hiredis wheel ships, loaded with ctypes; the program refuses another wheel | hiredis 1.3.0, in the wheel 3.3.0 | `oracles/hiredis/requirements.txt` | RESP: what Redis's reader reads, and a command's bytes |
| `oracles/redis` | Redis, and Valkey | the distribution's: recorded on Redis 7.0.15, also run on Valkey 7.2.14 | `oracles/redis/run.sh` (`LANES_REDIS_SERVER`) | the Redis and pub/sub models (`LanesTests/Redis/Oracle.lean`) |
| `oracles/sqlite` | SQLite, the one Lanes links | 3.52.0 | `TRUST.md`, "SQLite" | the typed store on SQLite (`LanesTests/Oracle/Service/Sqlite.lean`), its runs checked against the store model |

## Protocol modules

| Module | Oracle | Or why not |
| --- | --- | --- |
| `Lanes/Lib/Crypto/Aead.lean` | `oracles/wycheproof` | A binding. ChaCha20-Poly1305: RFC 8439's vectors, and OpenSSL against the Lean reference on 801 generated inputs (`LanesTests/Aead.lean`). AES-256-GCM has no Lean reference, which would be AES's tables and a multiplication in GF(2^128): the GCM specification's test cases 13, 14 and 16 and its properties on 801 generated inputs stand in. Wycheproof: every vector with a 256-bit key and a 96-bit nonce, 66 of AES-GCM's 316 and 316 of ChaCha20-Poly1305's 325, of the classes Ktv, Pseudorandom, SpecialCase, ModifiedTag, EdgeCaseCiphertext, EdgeCasePolyKey, EdgeCaseTag and EdgeCasePoly1305; the types refuse the other sizes |
| `Lanes/Lib/Crypto/Certificate.lean` | `LanesTests/PostgresTls.lean` | The hash for channel binding of certificates `openssl` made, against `openssl dgst`, and accepted by PostgreSQL 16; the certificate is read by `Lanes/Lib/Encoding/Der.lean` |
| `Lanes/Lib/Crypto/ChaCha20Poly1305.lean` | `oracles/wycheproof` | Not a format: RFC 8439's vectors for the block, Poly1305 and the whole, Wycheproof's 316 vectors with a 96-bit nonce, and OpenSSL on 801 generated inputs (`LanesTests/Aead.lean`) |
| `Lanes/Lib/Crypto/Hkdf.lean` | `oracles/wycheproof` | Not a format: RFC 5869's test cases 1 to 3, every length to 100 and at the limit against the limit's first bytes, and 8159 and 8160 bytes against the digest of what Python's `hmac` gives (`LanesTests/Hkdf.lean`). Wycheproof: 83 of 86 vectors, 3 of them of class MaximalOutputSize, 8160 bytes; the type refuses the 3 of class SizeTooLarge, 8161 |
| `Lanes/Lib/Crypto/Hmac.lean` | | Not a format: RFC 4231's vectors, and OpenSSL on thousands of inputs (`LanesTests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Md5.lean` | | Not a format: RFC 1321's examples, and the digests psql sent in the recorded sessions (`LanesTests/Postgres.lean`) |
| `Lanes/Lib/Crypto/Native.lean` | | A binding: OpenSSL against the Lean references, `Sha256.hexOf` pinned on the empty text (`LanesTests/PostgresMigrations.lean`), and Argon2id against RFC 9106 and the hashes and strings libsodium made (`LanesTests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Pbkdf2.lean` | | Not a format: through SCRAM, against RFC 7677 and libpq's recorded session (`LanesTests/Postgres.lean`) |
| `Lanes/Lib/Crypto/PublicKey.lean` | `LanesTests/Signature.lean` | The DER of keys and signatures, written by `Lanes/Lib/Encoding/Der.lean`, against what the `openssl` command writes |
| `Lanes/Lib/Crypto/Random.lean` | | Not a format: thin wrapper over `IO.getRandomBytes` into `ByteArray`, `Nat`, and `UInt64`, tested in `LanesTests/Clock.lean` |
| `Lanes/Lib/Crypto/Sha1.lean` | | Not a format: FIPS 180-4's examples, and through RFC 6455's handshake example (`LanesTests/Oracle/WebSocket.lean`) |
| `Lanes/Lib/Crypto/Sha256.lean` | | Not a format: FIPS 180-4's examples, and OpenSSL on thousands of inputs (`LanesTests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Sha512.lean` | | Not a format: FIPS 180-4's examples, as `openssl dgst` computes them (`LanesTests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Verify.lean` | `LanesTests/Signature.lean` | A binding: OpenSSL's check against `Rsa.verifyReference` and keys `openssl` made |
| `Lanes/Lib/Dotenv.lean` | | No standard: the common subset of dotenv files, its grammar stated in the module. Compared by hand with python-dotenv 1.0.1 (`interpolate=False`) on the grammar case of `LanesTests/Environment.lean`: it reads each line alike but `H= #only a comment`, as `#only a comment`, where a `#` after a space begins a comment here. Known also: it reads `\t` in double quotes as a tab, which is refused here, and skips a line it cannot read, where the file is refused here |
| `Lanes/Lib/Encoding/Base32.lean` | `oracles/go/base32` | Known: Go skips `\r` and `\n`, does not check the unused bits of the last character, reads nothing after a last group's padding, and reads a last group of one, three or six characters without padding as no bytes; proved to read back as written (`Base32.decode_eq_some_iff`) |
| `Lanes/Lib/Encoding/Base64.lean` | `oracles/go/base64` | |
| `Lanes/Lib/Encoding/Csv.lean` | `oracles/go/csv` | Known: Go reads CRLF inside a quoted field as LF, where we keep the field as written |
| `Lanes/Lib/Encoding/Der.lean` | `oracles/go/der` | Also X.690's examples (`LanesTests/Oracle/Der.lean`); proved to read exactly what it writes (`Der.read?_eq_some_iff`). Known: Go reads a tag number past 30, any depth where ours stops at `Der.Limits.maxDepth`, a UTCTime without seconds, a time with an offset from UTC and a GeneralizedTime with a fraction of a second, an INTEGER past `Der.maxIntegerBytes` and an OBJECT IDENTIFIER past `Der.maxOidBytes`, and refuses a subidentifier of 2^31 or more |
| `Lanes/Lib/Encoding/Digits.lean` | | Numbers in a base, read back as written (`Lanes/Lib/Encoding/Digits.lean`'s theorems); compared through every format that uses them |
| `Lanes/Lib/Encoding/Utf8.lean` | | A bound on Lean's own `String.utf8ByteSize`, proved (`Lanes.utf8ByteSize_ofList_le`); it encodes nothing, so there is nothing to compare |
| `Lanes/Lib/Encoding/Fields.lean` | | Fields and constructors for any format of values, not a format; their laws are proved (`Lanes.Fields.pair`, `Lanes.Alts.sum`) |
| `Lanes/Lib/Encoding/Json.lean` | | Imports the modules below |
| `Lanes/Lib/Encoding/Json/Basic.lean` | | Values, not a format |
| `Lanes/Lib/Encoding/Json/Classes.lean` | | Typed values to and from `Json`, not text |
| `Lanes/Lib/Encoding/Json/Derive.lean` | | Typed values to and from `Json`, not text; each reads back (`Json.Fields.readObject_object`, `Json.Codec.ofAlts`) and is plain when its fields are (`Json.plain_mkObj`), and `LanesTests/Derive.lean` pins the shapes |
| `Lanes/Lib/Encoding/Json/Grammar.lean` | | RFC 8259's grammar, the spec the parser and printers are proved against; JSONTestSuite (`LanesTests/Json.lean`) |
| `Lanes/Lib/Encoding/Json/Parser.lean` | `oracles/go/json` | |
| `Lanes/Lib/Encoding/Json/Printer.lean` | `oracles/go/json` | Go parses what the printer writes in the parser's cases; proved to read back (`Json.parse_compress`) |
| `Lanes/Lib/Encoding/Json/Text.lean` | | `Json.compress` and `Json.parse` composed, not a format of its own; proved to read back (`Json.ofText?_text`) |
| `Lanes/Lib/Environment.lean` | `LanesTests/Environment.lean` | Not a service: the model is any list of variables, so there is nothing a real environment could do that it does not allow. Run live: a reader on the process's environment reads what `IO.getEnv` reads. Its parsers of values are Lean's `String.toNat?` and `String.toInt?` and a fixed list of words, with no standard to read differently |
| `Lanes/Lib/Log.lean` | | Proved one line of JSON text that the parser reads back as the record (`Log.render_oneLine`, `Log.parse_render`); its fields in `slog`'s order checked by hand (`LanesTests/Log.lean`) |
| `Lanes/Lib/Metrics.lean` | `oracles/go/expfmt` | |
| `Lanes/Lib/Net/Dial.lean` | | Decisions, not a format: proved (`Dial.Lookups.latest_run`, `Dial.Dialing.sound_run`), model-checked (`LanesTests/Dial.lean`) and tested against PostgreSQL over TLS (`LanesTests/PostgresCores.lean`) |
| `Lanes/Lib/Net/Channel.lean` | | Decisions, not a format: proved (`Channel.Reading.sound_run`, `Channel.Ending.sound_run`), model-checked (`LanesTests/Channel.lean`) and tested over TLS against OpenSSL's client and `openssl s_client` (`LanesTests/CoresTls.lean`) |
| `Lanes/Lib/Net/Deadline.lean` | | Decisions, not a format: proved (`Deadline.Watch.wake_close`, `Deadline.Watch.wake_sleep`), model-checked (`LanesTests/Deadline.lean`) and tested on PostgreSQL (`LanesTests/PostgresLive.lean`) |
| `Lanes/Lib/Net/Ip.lean` | `oracles/go/netip` | |
| `Lanes/Lib/Net/Percent.lean` | `oracles/go/url` | Through the URL's cases, which decode and encode with it (`LanesTests/Oracle/Url.lean`) |
| `Lanes/Lib/Net/Tls.lean` | `oracles/go/tls` | Pure TLS trust config, ALPN wire list (`alpnWire`), and address classification shared by clients without IO; tested live against `openssl` and Go's `crypto/tls` (`LanesTests/Tls.lean`) |
| `Lanes/Lib/Net/Url.lean` | `oracles/go/url` | |
| `Lanes/Lib/Pool.lean` | | Decisions, not a format: proved (`Pool.run_size`, `Pool.never_again`) and model-checked (`LanesTests/PostgresPool.lean`) |
| `Lanes/Lib/RateLimit.lean` | `oracles/go/rate` | Known: Go's `x/time/rate` sets `lim.last = t` when `t` moves backward, letting a clock step-back mint tokens on later calls; ours keeps `max b.last_ms t_ms` |
| `Lanes/Lib/RateLimit/Table.lean` | | Not a format: a bucket per key, each `RateLimit.allow`, whose answers are Go's; the bounds are proved (`RateLimit.Table.size_allow_le`, `RateLimit.Table.allowed_le`) and its dropping and refusing tested (`LanesTests/Oracle/RateLimit.lean`) |
| `Lanes/Lib/Time/Civil.lean` | `oracles/go/time` | Through the formats, whose dates it computes |
| `Lanes/Lib/Time/Format.lean` | `oracles/go/time` | |
| `Lanes/Lib/TimerQueue.lean` | | Data structure, not a format: binary min-heap proved to preserve heap order, multiset of entries, and sorted due draining (`TimerQueue.WellFormed.push`, `TimerQueue.WellFormed.pop?`, `TimerQueue.popDue_spec`) |
| `Lanes/Web/Application.lean` | | Pure application configuration shared with the service model. Counter, Chat and Mirror check the same definitions at runtime and in search. |
| `Lanes/Web/Auth/Callback.lean` | | Not a format: the order of a callback's decisions, proved (`OAuth.Callback.accepted_of_validate`) and model-checked (`LanesTests/OAuth.lean`) |
| `Lanes/Web/Auth/IdToken.lean` | | The claims of an ID token, decided and proved (`OAuth.IdToken.verify_accepted`); its JWS is `Jose`'s |
| `Lanes/Web/Auth/Jose.lean` | `oracles/jwcrypto` | |
| `Lanes/Web/Auth/Login.lean` | | Not a format: failed attempts and sessions, and their bounds |
| `Lanes/Web/Auth/OAuth.lean` | | A flow, model-checked against an attacker's browser (`LanesTests/OAuth.lean`); the providers' documents are recorded (`oracles/google`) |
| `Lanes/Web/Auth/Password.lean` | | PHC strings of Argon2id: read and written back as libsodium's `crypto_pwhash_str` wrote four (`LanesTests/Crypto.lean`), and proved to read back as written (`Auth.Phc.parse?_encode`); no reference is run on generated strings, since none is linked in CI's toolchain |
| `Lanes/Web/Auth/Refresh.lean` | | OAuth 2.0 refresh-token protocol (RFC 6749 §6) and AEAD token cipher (`TokenCipher`, built on `Lanes/Lib/Crypto/Aead.lean`); round-trip, rotation, AAD injectivity, and classification proved (`Lanes/Web/Auth/RefreshSound.lean`) and tested end-to-end against `Lanes.Testing.OAuth.Fake` (`LanesTests/OAuth.lean`) |
| `Lanes/Web/Auth/Rows.lean` | | Not a format: rows of the typed store, whose SQL is the driver's (`LanesTests/Oracle/Service/Db.lean`) |
| `Lanes/Web/Auth/Scheme.lean` | | Not a format: `Http.AuthScheme` builders over `Http.SealedCookie` and `Auth.Box` |
| `Lanes/Web/Auth/Token.lean` | | Tokens only Lanes writes and reads; proved to accept exactly what it signs, before it expires (`Auth.verify_eq_some`) |
| `Lanes/Web/Auth/Totp.lean` | | TOTP (RFC 6238): tested against all 18 RFC 6238 Appendix B vectors (SHA-1, SHA-256, SHA-512) in `LanesTests/Auth.lean`; window and replay bounds proved (`Auth.Totp.verify_in_window`, `Auth.Totp.verify_step_strictly_advances`) |
| `Lanes/Web/Html/Basic.lean` | | Proved against a model of the HTML tokenizer (`Html.lex_render`); not yet compared with html5lib or a browser |
| `Lanes/Web/Html/Entities.lean` | `oracles/go/html` | The table: every name is asked of Go's `html.UnescapeString` (`LanesTests/Oracle/Html.lean`, replayed in `lake test`). Known: Go leaves out `&nLt;` and `&nGt;` |
| `Lanes/Web/Html/Form.lean` | | Pure form validation and the `Form` component over `Http.Basic`'s parsed fields, not a format of its own; proved (`Form.runData_ok_valid`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Html/Htmx.lean` | | Attributes from routes, not a format of its own |
| `Lanes/Web/Html/Sanitize.lean` | | Its output is proved to hold only what the policy allows (`Html.sanitize_safe`), whatever its reader makes of the input; the reader is tested on attacks written by hand and on generated inputs, whose output it must read back as written (`LanesTests/Oracle/Html.lean`). A comparison with html5lib's tokenizer is owed |
| `Lanes/Web/Html/Syntax.lean` | | The template syntax, elaborated to `Html.Basic`'s values |
| `Lanes/Web/Html/Unescape.lean` | `oracles/go/html` | Known: Go reads `&#x;` as U+FFFD and keeps a decimal reference of one digit without `;`, where the WHATWG standard keeps the first as written and reads the second |
| `Lanes/Web/Http/Basic.lean` | | HTTP as data, not text |
| `Lanes/Web/Http/Client.lean` | | Pure HTTP client request/config/pool-key types (`Call`, `Config`, `EndpointKey`, `PoolConfig`), not a wire format; its bytes are `Wire`'s and `Proxy`'s |
| `Lanes/Web/Http/ClientPool.lean` | | Pure HTTP client pool policy (`Origins` LRU directory and `Attempt` retry/idle-skip/deadline machine), not a wire format: proved (`Lanes/Web/Http/ClientPoolSound.lean`), model-checked, and tested live (`LanesTests/HttpClient.lean`) |
| `Lanes/Web/Http/Conn.lean` | | A connection's decisions, proved (`Lanes/Web/Http/ConnSound.lean`); its bytes are `Wire`'s and `ReadRequest`'s |
| `Lanes/Web/Http/Cookie.lean` | `oracles/go/cookie` | A `Cookie` header against `http.ParseCookie`, and the `Set-Cookie` header it writes as `http.ParseSetCookie` reads it (`LanesTests/Oracle/Cookie.lean`); also proved to read back what it writes (`Lanes/Web/Http/CookieSound.lean`). Known: Go refuses a whole `Cookie` header for one piece RFC 6265 4.2.1 does not allow (no `=`, an empty piece, a name that is not a token, a value outside cookie-octet), where ours drops a piece with no `=` or no name and keeps the others as written; Go leaves a `Max-Age` past 2^63 - 1 unparsed |
| `Lanes/Web/Http/Cors.lean` | | Pure CORS policy and preflight decisions over `Http.Basic`, not a format of its own; proved (`Lanes/Web/Http/CorsSound.lean`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Router.lean` | | Umbrella of the four `Lanes/Web/Http/Router/` modules below but `Serving`, not a format |
| `Lanes/Web/Http/Router/Cache.lean` | | What a route declaring a `Freshness` tells caches (`Cache.answer`), not a format: the `Cache-Control` it writes is `Freshness.render`'s, proved safe (`Cache.mapResponse_safe`, `SubRouter.mountEndpoint_cacheSafe`) and its `304` proved (`Cache.answer_notModified`, `Cache.answer_full`), tested (`LanesTests/Caching.lean`) |
| `Lanes/Web/Http/Router/RouteM.lean` | | Route programs (`RouteProgram`) and their terminal results, not a format: proved (`Lanes/Web/Http/RouterSound.lean`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Router/Policy.lean` | | Per-route auth, CSRF, AuthZ, body-limit, and rate-limit policy (`guard`), not a format: proved (`Lanes/Web/Http/RouterSound.lean`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Router/Endpoint.lean` | | Mounted sub-routers with per-mount auth/DB revocation/AuthZ/CORS/rate-limiting and the unified `Router`, not a format: proved (`Lanes/Web/Http/RouterSound.lean`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Router/WebSocket.lean` | | Stateless actor-free `Endpoint.ws` types and upgrade guard (`guardWs`), not a wire format (wire codec is oracle-tested via `WebSocket.lean`): proved (`Lanes/Web/Http/Router/WebSocketSound.lean`) and tested (`LanesTests/WebSocket.lean`) |
| `Lanes/Web/Http/Router/Loopback.lean` | | Deterministic loopback interpreter of routes, not a format: tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Router/Snapshot.lean` | | Process-local coordination of readers. Generation, expiry and failure schedules run in `LanesTests/Caching.lean` and on a live server in `LanesTests/CoresLive.lean`. |
| `Lanes/Web/Http/Router/Serving.lean` | | What one core decides for its requests, programs and streams (`Serving.step`), not a format: proved (`Lanes/Web/Http/Router/ServingSound.lean`) and tested (`LanesTests/CoresStream.lean`, `LanesTests/CoresOffload.lean`, `LanesTests/CoresLive.lean`) |
| `Lanes/Web/Http/Flash.lean` | | Encrypted-cookie flash messages, a `SealedCookie`, not a wire protocol of its own; tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/SealedCookie.lean` | | A cookie carrying a value sealed with `Auth.Box`, built on `Http.Cookie`'s RFC 6265 header, not a wire protocol of its own; proved (`SealedCookie.read_make`, `SealedCookie.read_make_expired`, `SealedCookie.make_attributes`) and tested (`LanesTests/Auth.lean`) |
| `Lanes/Web/Http/Gate.lean` | | Decisions, not a format |
| `Lanes/Web/Http/Grammar.lean` | | RFC 9110's tokens and field values, used by the reader and the writer |
| `Lanes/Web/Http/Accept.lean` | | Decisions, not a format |
| `Lanes/Web/Http/LiveWire.lean` | `LanesTests/LiveServe.lean` | A format of our own between an instance and its clients: values, spans, versions and tokens read back what was written (`LanesTests/LiveServe.lean`); a version is PostgreSQL's snapshot text, whose oracle is the server (`Lanes/Services/Postgres/Live.lean`'s row) |
| `Lanes/Web/Http/MediaType.lean` | `oracles/go/mime` | |
| `Lanes/Web/Http/Multipart.lean` | `oracles/go/multipart` | Go's `Reader` is laxer, each a `known` difference in `LanesTests/Oracle/Multipart.lean`: it reads a body with no delimiter as no parts, takes a bare line feed for CR LF, a delimiter not on a line of its own as text, header names that are no tokens, folded header lines, headers that are not UTF-8, and a body that ends after a delimiter with no last delimiter; ours refuses them. Proved to read back what it writes (`Multipart.parse_write`) |
| `Lanes/Web/Http/Negotiate.lean` | | Pure RFC 9110 `Accept` and `Accept-Encoding` quality-value negotiation and JSON/text error formatting over `Http.Basic` and `Json`, proved (`prefersJson_no_accept`, `formatError_json_accept`, `formatError_text_default`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Streaming.lean` | | Decisions, not a format: proved (`Streaming.sentDue_taken`, `Streaming.Heads.lookup_enter`), model-checked with `Conn.step` (`LanesTests/Streaming.lean`) and tested on loops (`LanesTests/CoresStream.lean`) |
| `Lanes/Runtime/Offload.lean` | | Decisions, not a format: proved (`Offload.World.sound_run`, `Offload.World.begin_waits`), model-checked (`LanesTests/Offload.lean`) and tested on loops (`LanesTests/CoresOffload.lean`), with one thread |
| `Lanes/Web/Http/Ops.lean` | | Routes and access for the operators' endpoints; their page is `Metrics`' |
| `Lanes/Web/Http/Proxy.lean` | | Pure HTTP `CONNECT` proxy config, `NO_PROXY` matching, request formatting, and bounded response reading over `Url`, `Ip`, `Base64`, and `Wire`: proved (`Proxy.connectAuthority_visible`, `Proxy.connectLines_plain`, `Proxy.readConnectResponse_ended`, `Proxy.readConnectResponse_established_2xx`, `Proxy.readConnectResponse_limit`) and tested end to end against a live `CONNECT` tunnel and TLS server (`LanesTests/HttpClient.lean`) |
| `Lanes/Web/Http/ReadRequest.lean` | `oracles/go/requests` | Go's, Node's and h11's servers on `LanesTests/ReadRequest.corpus`, by hand and not in CI; `lake test` replays the corpus against the reader's own verdicts |
| `Lanes/Web/Http/Route.lean` | | Routes as values, proved (`Lanes/Web/Http/RouteSound.lean`) |
| `Lanes/Web/Http/Shutdown.lean` | | When a draining server stops, not a format or a service: proved (`Shutdown.step_stop`), and run with a real SIGTERM in `LanesTests/Ops.lean` |
| `Lanes/Web/Http/SigV4.lean` | `oracles/botocore` | |
| `Lanes/Web/Http/Sse.lean` | | Proved to read what it writes against a model of the WHATWG reader (`Lanes/Web/Http/SseSound.lean`); a comparison with another reader, a browser's, is owed |
| `Lanes/Web/Http/Cache.lean` | | RFC 9111 `Cache-Control` directives a `Freshness` renders (`no-store`, `private`/`public`, `max-age`, `s-maxage`) and the strong ETag and `304` of `Static.etagOf`/`Static.matchesEtag`, over `Http.Basic`, proved (`Cache.stamp_cacheControl`, `Cache.revalidate_match`, `Cache.revalidate_full`) and tested (`LanesTests/Caching.lean`); read by browsers and CDNs, whose parsing no oracle here checks |
| `Lanes/Web/Http/Static.lean` | | Static asset ETag (`304`), `Last-Modified`/`If-Modified-Since`, byte `Range` (`206`/`416`), `Accept-Encoding`, and MIME-type responses over `Http.Basic`, `TimeFormat`, and `Sha256`, proved (`Static.serve_non_get`, `Static.respond_not_modified`, `Static.respond_ok`, `Static.respond_partial_content`, `Static.respond_range_not_satisfiable`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Stream.lean` | | Parts of a streamed response through the gate, not a format: the bytes are `Conn`'s and `Wire`'s |
| `Lanes/Web/Http/TrustedProxy.lean` | | Pure trusted-proxy CIDR resolution for `X-Forwarded-For`/`Proto`/`Host` over `Ip.Cidr` and `Http.Basic`, proved (`TrustedProxyConfig.resolveClient_untrusted_ignores_xff`, `resolveClient_none_peer_ignores_xff`, `resolveClient_empty_trusted_ignores_xff`) and tested (`LanesTests/Router.lean`) |
| `Lanes/Web/Http/Waiting.lean` | | Request ids, not a format |
| `Lanes/Web/CoresTypes.lean` | | Pure server/core interface records (`Running`, `ConnHandle`, `Place`, `Dispatch`, `Behind`, `Driver`, `Backend`) and request-id core partitioning, not a wire format |
| `Lanes/Web/LiveState.lean` | `LanesTests/LiveServe.lean` | Pure live-route subscription table state machine, lease heap, revocation/expiry, and pull/disconnect transitions (`Lanes/Web/IO/Live.lean`), not a wire format of its own |
| `Lanes/Web/Mail.lean` | `LanesTests/Mail.lean` | Typed header-injection-proof email messages (`Address`, `Subject`, `Body`, `Message`) and pure HTTP JSON `Transport` interface; proved (`Lanes/Web/MailSound.lean`) and tested (`LanesTests/Mail.lean`), vendor adapters live in userland (`Lanes/Services/README.md`) |
| `Lanes/Web/ServerConfig.lean` | | Pure HTTP server configuration (`TlsConfig`, `ServerConfig`) and per-core gate budgeting, not a wire format |
| `Lanes/Db/CountsMetrics.lean` | | An interface, not a format |
| `Lanes/Web/Http/WebSocket.lean` | `oracles/websockets` | Its frames proved to read back (`WebSocket.decode_encode`); RFC 6455's examples (`LanesTests/Oracle/WebSocket.lean`). Known: websockets' Sans-I/O layer leaves a text's UTF-8 to the layer above, fails a close inside a fragmented message, and counts a control frame against a fragmented message's limit |
| `Lanes/Web/Http/WebSocketSession.lean` | `oracles/websockets`, `scripts/autobahn.py` | A socket's decisions; its frames are `WebSocket`'s, proved to be ones a client reads back (`WebSocket.Session.step_writes`). The live server (`lanesAutobahnEcho` serving `Http.Endpoint.ws` over `Cores/Loop`) is tested against the official Autobahn WebSocket conformance suite (`crossbario/autobahn-testsuite`, excluding `permessage-deflate` `12.*`/`13.*`, run nightly in `.github/workflows/services.yml`) |
| `Lanes/Web/Http/WsTopic.lean` | | Internal bounded topic fan-out machine (`WsTopic.Topic`, `WsTopic.Hub`), not a wire format: proved (`Lanes/Web/Http/WsTopicSound.lean`) and tested (`LanesTests/WebSocket.lean`) |
| `Lanes/Web/Http/Wire.lean` | | Owed for `Response.read`: no reference reads generated responses beside it, and `oracles/go/requests` runs the request reader only. The writer is proved against the reader (`Lanes/Web/Http/WireSound.lean`); the responses it reads are those of `openssl s_server` (`LanesTests/Tls.lean`) and moto (`oracles/moto`) |
| `Lanes/Web/Http/WireSpec.lean` | | The spec the wire format is proved against |

## Outside models

| Model | Recorded run | Or why not |
| --- | --- | --- |
| `Lanes/Outside/Effects/Basic.lean` | `LanesTests/Outside.lean` | The class of services with a lifecycle; verified against simulated HTTP/Stripe trace-replay runs (409 contention refusal + replay, 400 parameter mismatch refusal, unknown timeout + canceled webhook, and invalid transition rejection) in `LanesTests/Outside.lean` and `examples/payments/` |
| `Lanes/Outside/Events.lean` | `LanesTests/Outside.lean` | Simulated Stripe webhook delivery, reordering, duplicate, and unknown-timeout trace-replay checks in `LanesTests/Outside.lean` and `examples/payments/` |
| `Lanes/Outside/Idempotent.lean` | `LanesTests/Outside.lean` | S3 takes no idempotency key; verified against simulated HTTP/Stripe idempotency-key trace-replay runs (409 contention refusal + replay, 400 parameter mismatch refusal, unknown timeout) in `LanesTests/Outside.lean` and `examples/payments/` |
| `Lanes/Outside/Mail.lean` | `LanesTests/Mail.lean` | Vendor-neutral idempotent mail delivery model (delayed, repeated, and lost deliveries); proved (`Lanes.Outside.Mail.sound_run`, `Lanes.Outside.Mail.at_most_once_queued`) and tested (`LanesTests/Mail.lean`) |
| `Lanes/Outside/ObjectStore.lean` | `oracles/moto/s3.jsonl`, `oracles/moto/s3-post.jsonl` | `POST` uploads as writes granted to a browser |
| `Lanes/Outside/PubSub.lean` | `oracles/redis/redis-pubsub.jsonl` | Through Redis's pub/sub, with the subscriber's connection killed between publishes; runs written by hand (`LanesTests/Redis/Model.lean`). PostgreSQL's `NOTIFY` is not checked against it |
| `Lanes/Db/DbMModel.lean` | `oracles/postgres/db.jsonl`, `oracles/postgres/histories.jsonl`, `oracles/postgres/faults.jsonl` | "The typed store against PostgreSQL" |
| `Lanes/Db/Migration.lean` | `oracles/postgres/migrations.jsonl` | It has no SQL: the oracle compares five migrations' SQL, written in the test, with their functions; "The typed store against PostgreSQL" |

## The typed store against PostgreSQL

Every proof about an application's data is a proof against the model of the store
(`Lanes/Db/Query.lean`, `Lanes/Db/DbMModel.lean`). These oracles compare the model with PostgreSQL.

- Nightly CI runs them on the distribution's PostgreSQL 16 and on 16.16, 17.12 and 18.7
  (`.github/workflows/services.yml`).
- `oracles/postgres/run.sh --version V` runs them on the version `V` that
  `oracles/postgres/build.sh` builds from pinned source: 16.15, 16.16, 17.11, 17.12 or 18.7.
- `LANES_ORACLE_CASES` is the number of generated cases of each, 2,000 in `run.sh`.

What they run on:

- `db` (`LanesTests/Oracle/Service/Db.lean`) runs through the driver
  (`Lanes/Services/Postgres/IO/Core.lean`): 500 calls one at a time, 240 three at once, migrations
  and ids.
- `edges`, `histories` and `faults` run on a connection of their own
  (`LanesTests/Oracle/Service/Wire.lean`): a socket and the pure connection, `Postgres.Conn.step`.
  They follow the same pure functions as the driver (`Postgres.LiveStage.begin`,
  `Postgres.LiveStage.next`, `Postgres.LiveStage.advance`, `Retry.next`) and use nothing of `Lanes/Services/Postgres/IO/`.
- Their schema (`LanesTests/Oracle/Service/Pg.lean`) has each column type as a key, as an index
  column and as a nullable column, a key of four columns, a table of key columns only, two
  unique indexes on one table, and a jobs table.
- Their values are the edges of each type: 19 integers with both extremes, 33 texts (empty,
  control characters, U+0080, U+FFFF, U+10000, U+10FFFF, quotes, a backslash) and 15 byte
  strings (empty, zero bytes, bytes that are not UTF-8, all 256 values). `lake test` checks the
  pools hold them (`Edges.poolsWitnessed`).

`edges` (`LanesTests/Oracle/Service/Edges.lean`), one call at a time:

- 80,000 calls. Every answer is compared with the Lean meaning of its steps (`Pg.runSteps`). After each 40 calls the rows are read
  by SQL the store does not write, text and bytes as hex, and compared with the model's.
- Every value of the pools is written as a key and as an index value, and each table is scanned
  by its key and by each index, both ways.
- A step in 40 is one the schema does not admit: a NUL in a text of a row, of a key, of a
  scan's equality and of a bound; a `NULL` key; a short row; a long key; a limit over
  `Scan.limit_max`; an index that is not the table's. Its call aborts and writes nothing.
- The longest text and bytes whose insert fits one message, 1,048,479 and 524,238 bytes, are
  written and read back.
- Scans with the limit 10,000 over 10,050 rows.
- Known: the model admits a value of any size. One byte past a message fails and writes
  nothing. A key or index value of more than about 2,692 bytes that do not compress fails with
  `54000` and writes nothing.
- A database encoded in EUC_JP orders text by that encoding's bytes. The catalog's comparison
  with the schema (`Sql.tablesDiff`) refuses it.
- With `bytea_output` set to `escape` a read of bytes fails.

`histories` (`LanesTests/Oracle/Service/Histories.lean`), transactions open at once:

- Two or three connections, advanced a round trip at a time in a chosen order. A connection is
  passed over when PostgreSQL says its request waits for a lock (`pg_blocking_pids`, asked on a
  connection of its own); a reply that is only slow is waited for, so the order is the chosen one
  on a loaded machine too.
- Each call is recorded when it begins and when its result is known. `Pg.allows` then checks
  that some order of the calls, each inside its own span, gives every answer and the rows read
  at the end.
- A run also fails when a call fails for anything but a conflict or an abort its steps allow,
  and when no call commits.
- 20 shapes carry the check (`shapes`), 20 runs each: two inserts of one key, write skew, two
  increments, phantoms on the key and on an index of integers, of text, and of a boolean and
  bytes, a key of four columns, a read-only query between two writers, each write that answers
  `false` beside the write that would make it answer `true`, two claims of one job, and three
  transactions whose only order breaks real time. 19 must meet a conflict, and each run is
  checked to have met one.
- Histories at random are the wider and weaker net: 2,000, three calls in four a read of one
  of two shared rows followed by a write of the other.
- The test of the test: the same shapes and 300 of the histories run at `REPEATABLE READ`, and
  the check passes only if the model refuses at least half the shapes and one history. On
  17.11 it refuses 12 of the 20 shapes and 21 of the 300 histories.
- Each shape also runs on tables of 2,000 rows, and a quarter of the histories do, where
  PostgreSQL's predicate locks are on rows and on different pages. `ints` and `uniques` alone
  are filled.
- Sequences: 2,000 blocks drawn on 8 connections at once are disjoint; a sequence that cycles,
  counts down, or has another increment is found; an id a row already holds is given all the
  same, and the insert under it answers `false`.

`faults` (`LanesTests/Oracle/Service/Faults.lean`), connections lost:

- 2,000 calls of one attempt. At a request chosen at random, `COMMIT` included, the client
  closes its socket once the request is sent, or the backend is ended (`pg_terminate_backend`)
  before or after the request is sent.
- Once the backend is gone every row is read, and `Pg.allows` checks the run: committed took
  effect, failed did not, unknown did either.
- A call is answered unknown only when the last request it sent was its `COMMIT`. A call
  whose backend was ended before `COMMIT` was sent never took effect.
- Not established: where inside `COMMIT` a fault landed. In the runs, of 2,000 calls a
  version, a socket closed once `COMMIT` was sent left 137 calls that changed rows, and each
  took effect. A backend ended once `COMMIT` was sent had answered, or left a call that did
  not take effect (2 to 7 a version).
- The driver's new attempt after a lost connection is not run: the oracle's connection is its
  own.

`migrations` (`LanesTests/Oracle/Service/Migrations.lean`), a migration's SQL against its function
(`Db.Migration`):

- Five migrations: a column added with a default, a nullable column added, `runs` added to a
  jobs table, a table made and filled from another, and rows rewritten
  where a condition holds.
- From every database of at most three candidate rows of the tables before it (two for two of
  them), keyed, with integers -1, 0, 1 and 2^63 − 1 and texts empty, `a` and `é`, the SQL runs in
  a schema of its own inside a transaction that is rolled back (`Postgres.runMigration`,
  which refuses a statement that ends or opens one). The catalog is compared with the tables
  after it, and every table's rows with what the function gives (`Postgres.Migration.differs`):
  761 runs.
- Each record holds the SQL it ran. `lake test` requires it to be the test's, a run from every
  database, and each run what the function gives; and that the rewrite without its condition is
  refuted by a run.
- An application compares its own migrations the same way, from its checks
  (`Lanes.Services.Postgres.Testing`).

What is still assumed of PostgreSQL is listed in `Lanes/Services/Postgres/README.md`.

## Services

Each service's protocol modules and models (`Lanes/Services/README.md`).

| Module | Oracle or recorded run | Or why not |
| --- | --- | --- |
| `Lanes/Services/Oidc.lean` | | Imports the modules below |
| `Lanes/Services/Oidc/GitHub.lean` | | Client only: GitHub's answers in the shapes its REST documentation gives, written by hand (`LanesTests/Oidc/GitHub.lean`); none is recorded from GitHub |
| `Lanes/Services/Oidc/Google.lean` | `oracles/google` | The preset's endpoints, issuers and algorithms against Google's discovery document and JWK Set as recorded (`LanesTests/Oidc/Google.lean`) |
| `Lanes/Services/Postgres.lean` | | Imports the modules below |
| `Lanes/Services/Postgres/Attempt.lean` | `oracles/postgres/db.jsonl` | An attempt's requests, not a format: the oracle's transactions run through `Postgres.LiveStage.next`, which the drivers run, against PostgreSQL itself (`LanesTests/Oracle/Service/Db.lean`); proved (`Postgres.LiveStage.next_committed`) and checked under every reply (`LanesTests/PostgresAttempt.lean`) |
| `Lanes/Services/Postgres/Bytes.lean` | `LanesTests/Postgres.lean`, `oracles/postgres` | The fields of the messages, in the sessions recorded from PostgreSQL 16 and psql 16 (`LanesTests/Postgres/`) |
| `Lanes/Services/Postgres/ConnInfo.lean` | `oracles/libpq` | Connection strings and URIs against `PQconninfoParse`, and service files against what `PQconnectStartParams` takes from them (`LanesTests/Oracle/Libpq.lean`). Known: libpq keeps percent-decoded bytes that are not UTF-8, which a Lean string cannot hold |
| `Lanes/Services/Postgres/Conn.lean` | `LanesTests/Postgres.lean`, `oracles/postgres` | A state machine, not a format: the recorded sessions, and the live runs |
| `Lanes/Services/Postgres/CoreState.lean` | `LanesTests/PostgresStore.lean`, `LanesTests/PostgresCores.lean` | Pure pool-slice arithmetic (proved) and schema DDL builders for `Postgres.Core`, not a wire format |
| `Lanes/Services/Postgres/CoreMachine.lean` | `LanesTests/Sim/Postgres.lean`, `LanesTests/PostgresStore.lean`, `LanesTests/PostgresCores.lean` | Pure total `Core.turn` state machine (pool, lazy `freshId`, `CallFlow`, cancel/deadline/stop) for `Lanes/Services/Postgres/IO/Core.lean`, not a wire format |
| `Lanes/Services/Postgres/EngineState.lean` | `LanesTests/PostgresLive.lean`, `LanesTests/PostgresCores.lean` | Pure connection budget accounting, resolver refcount table, and HA wire failover/handshake decisions (`Lanes/Services/Postgres/IO/Engine.lean`), not a wire format |
| `Lanes/Services/Postgres/Live.lean` | `LanesTests/PostgresLiveStore.lean` | A snapshot as PostgreSQL 16 writes it, read with `Lanes/Web/Http/LiveWire.lean`, and whether it sees a transaction PostgreSQL notified, against the server; the payload is a format of our own between instances, which reads back what it wrote (`LanesTests/PostgresLiveStore.lean`); `Live.pruneExcessModel`, the model of the statement `Live.pruneExcess`, against what the server leaves of tables of rows below and above its snapshot's `xmin`, and of a table one of whose rows another transaction holds |
| `Lanes/Services/Postgres/Message.lean` | `LanesTests/Postgres.lean`, `oracles/postgres` | The messages, in the recorded sessions; written and read again against a live server |
| `Lanes/Services/Postgres/Script.lean` | `oracles/postgres/db.jsonl`, `oracles/postgres/migrations.jsonl` | Requests in order, not a format: migrations and the schema check run as scripts against PostgreSQL itself (`LanesTests/PostgresMigrations.lean`, `LanesTests/Oracle/Service/Migrations.lean`); `Script.run` and the monad laws are proved |
| `Lanes/Services/Postgres/Scram.lean` | `LanesTests/Postgres.lean`, `LanesTests/PostgresTls.lean` | RFC 7677's example and libpq's recorded session; with channel binding, Python's `hashlib` and PostgreSQL 16 with TLS |
| `Lanes/Services/Postgres/Settings.lean` | `LanesTests/PostgresLive.lean`, `oracles/libpq` | libpq's variables and password file: `psql` connects with the same, against PostgreSQL 16; its strings and service files through `ConnInfo.lean`'s oracle; which source wins, by hand from libpq's documentation (`LanesTests/PostgresSettings.lean`) |
| `Lanes/Services/Postgres/Sql.lean` | `oracles/postgres/edges.jsonl`, `oracles/postgres/db.jsonl` | "The typed store against PostgreSQL"; a value reads back from its parameter (`Postgres.Sql.decode_param`) |
| `Lanes/Services/Postgres/Migration.lean` | `oracles/postgres/migrations.jsonl` | It is the oracle's comparison: the SQL it builds is the store's own (`Postgres.Sql`), compared under `Lanes/Services/Postgres/Sql.lean` |
| `Lanes/Services/Postgres/Testing.lean` | `oracles/postgres/migrations.jsonl` | The test kit that runs a migration's SQL for the oracle and an application's checks, not a client |
| `Lanes/Services/Redis.lean` | | Imports the modules below |
| `Lanes/Services/Redis/Conn.lean` | | A state machine, not a format: its bytes are `Resp.lean`'s; tested pure, on generated runs and live against `redis-server` (`LanesTests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Model.lean` | `oracles/redis/redis.jsonl` | With eviction, a time to live passing, a command held past its deadline by `DEBUG SLEEP`, `CLIENT KILL` and `DEBUG RELOAD NOSAVE`; each fault the run shows is refused with it turned off (`LanesTests/Redis/Oracle.lean`). Not run against a failover between replicas, which the reload stands in for |
| `Lanes/Services/Redis/Request.lean` | | Commands and the meaning of their replies, not a format: every command live against `redis-server` (`LanesTests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Subscriber.lean` | | Decisions, not a format: tested pure and live across a killed connection (`LanesTests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Tls.lean` | | Policy, not a format: proved (`Redis.TlsMode.trustFor_default_loopback`, `Redis.TlsMode.trustFor_default_remote`, `Redis.TlsMode.trustFor_default_none`) and tested (`LanesTests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Resp.lean` | `oracles/hiredis` | Every whole value read from the front of generated inputs and how the reader stops, and a command's bytes (`LanesTests/Redis/Resp.lean`); proved to read back what it writes (`Redis.Value.read_encode`). Known: hiredis reads a double as C's `strtod` does and refuses one `strtod` reads as infinite; takes a simple string, an error or a verbatim string's format that is not UTF-8, a big number with zeros in front, `-0` or no digits, and an attribute; waits for a bulk string or an aggregate past `Limits` |
| `Lanes/Services/S3.lean` | | Imports the modules below |
| `Lanes/Services/S3/Basic.lean` | `oracles/moto`, `oracles/botocore` | Its calls signed as botocore signs, and run against moto |
| `Lanes/Services/S3/Imds.lean` | | Client only: tested against fakes of the metadata service (IMDSv2) and of a container's endpoint, written from AWS's documentation, run in `LanesTests/S3Imds.lean`; no emulator of either runs in CI |
| `Lanes/Services/S3/Model.lean` | `oracles/moto/s3.jsonl`, `oracles/moto/s3-post.jsonl` | Projection of `S3.Op` and `S3.Answer` into `Lanes.Outside.ObjectStore`, exercised by `LanesTests/Oracle/Service/S3.lean` and `S3Post.lean` |
| `Lanes/Services/S3/Multipart.lean` | `oracles/moto/s3-multipart.jsonl`, `LanesTests/S3Upload.lean` | The flow and the calls by hand against moto (`LanesTests/Oracle/Service/S3Multipart.lean`), where a completed object's ETag is the one `etagOf` gives its parts, as on the fake (`LanesTests/S3Upload.lean`), and its SHA-256 the composite of its parts', live only (moto gives no `-N`); botocore 1.44's presigned `UploadPart` recorded as a vector; the flow model-checked against `Lanes/Services/S3/MultipartModel.lean` (`LanesTests/Multipart.lean`). Known: moto 5.2.6 answers `500`, not `404 NoSuchUpload`, to a part or a Complete sent after an abort; an abort of an upload aborted or completed it answers `404 NoSuchUpload`, which the model takes as `gone` |
| `Lanes/Services/S3/MultipartModel.lean` | `oracles/moto/s3-multipart.jsonl` | Parts by their size and digests, not their bytes; a part or a Complete refused for its checksum (`BadDigest`) is a `refused` like any other |
| `Lanes/Services/S3/Post.lean` | `oracles/moto/s3-post.jsonl`, `LanesTests/S3Upload.lean` | Forms posted to moto (`LanesTests/Oracle/Service/S3Post.lean`): moto reads the form and stores the file at its key, with its type. Known: moto 5.2.6 reads no policy, so it admits a file over the range, another key and an expired policy, which `Post.check` refuses as S3 documents; that check is AWS's documented example and botocore 1.44's `generate_presigned_post`, recorded as vectors, and the policy is proved to read back (`S3.Post.form_policy`) |
| `Lanes/Services/S3/Refresh.lean` | | A policy, not a format: proved (`Lanes.S3.Refresh.current_fresh`, `Lanes.S3.Refresh.refresh_in_time`) and model-checked against a model of the metadata service (`LanesTests/S3Refresh.lean`) |
| `Lanes/Services/S3/Testing.lean` | | A fake for tests, not a client: it checks signatures with the client's own `SigV4`, so the client is compared with moto and botocore, not with it |
| `Lanes/Services/S3/Xml.lean` | `oracles/go/xml` | |
| `Lanes/Services/Sqlite.lean` | | Imports the modules below |
| `Lanes/Services/Sqlite/Attempt.lean` | `LanesTests/Sqlite/Sql.lean` | An attempt's requests, not a format: generated transactions run through `Sqlite.Stage.next` against SQLite itself; proved (`Sqlite.Stage.next_committed`) |
| `Lanes/Services/Sqlite/Basic.lean` | `LanesTests/Sqlite/Binding.lean` | SQLite's values and result codes, as the SQLite linked gives them; where a reply stops against its Lean reference (`Answer.bounded`) |
| `Lanes/Services/Sqlite/Store.lean` | `oracles/sqlite/sqlite.jsonl` | The store's own tables and the catalog's columns, not a format: against SQLite itself (`LanesTests/Sqlite/Store.lean`) |
| `Lanes/Services/Sqlite/Sql.lean` | `LanesTests/Sqlite/Sql.lean` | Every answer of 520 generated calls, and the tables after them, against `Sql.Op.apply`, on the SQLite linked; a value reads back from its parameter (`Sqlite.Sql.decode_param`) |
