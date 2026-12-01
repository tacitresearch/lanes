# Oracles

What Lanes is compared with, and what it is not compared with and why.
There are two kinds, kept apart:

- **Pure oracles** give one input to ours and to a reference implementation and compare the
  outputs, on generated inputs: `lake exe lanesOracle [--cases N] [--seed S] [--shard I/N] [package…]`. Each
  package is `Tests/Oracle/<Package>.lean` (or, for a service, beside its tests, as
  `Tests/Aws/Mail.lean` and `Tests/Aws/CloudFront.lean` are), the
  reference's program is in its folder here, and its answers to the first cases are kept in the
  folder's `answers.jsonl` (or another file, when two packages share a reference), which `lake test` replays
  and `--record` rewrites. Every difference is a `known` predicate with its reason, or a failure.
  A package is listed in one of the shards of `Tests/Oracle/All.lean`, which CI runs as jobs of
  their own (`--shard I/N`). The shards take about equal time in CI; put a new package in the
  shard whose CI job is shortest.
- **Service oracles** run our client against a real or reference implementation of a service and
  check the run against our model of it with `Outside.allows`: `oracles/moto/run.sh`,
  `oracles/postgres/run.sh`, `oracles/stripe/run.sh` and `oracles/redis/run.sh` start the service, run `lake exe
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
(`.github/workflows/data.yml`); `lake test` checks the Unicode files against
`oracles/unicode/SHA256SUMS`, which `scripts/unicode-tables.py` writes with them.

`lanes lint` checks this file (rule `oracles`): every folder here has a row in the first table;
every module of `Lanes/Lib/` and `Lanes/Web/`, but proofs and IO, has a row in the second,
every model of `Lanes/Outside/` one in the third, and every module of `Lanes/Services/` one in
the fourth, naming an oracle or saying why there is none;
every module a row names exists, and so does every path it cites.

## References

| Folder | Reference | Version | Pinned in | The reference for |
| --- | --- | --- | --- | --- |
| `oracles/go` | Go's standard library, `golang.org/x/time` and Prometheus's `expfmt` | Go 1.24.7, x/time 0.11.0, prometheus/common 0.67.5; for extensions, FreeDesktop's database of shared-mime-info 2.4 | `oracles/go/go.mod`, `oracles/go/go.sum`, `oracles/go/mime/globs2` | Base32, Base64, PEM, DER, UTF-16, varints, quoted-printable, CSV, paths and globs, HTML's character references, IP addresses, times, floats as decimals, JSON, media types, the types of extensions and of bodies, rate limits, URLs, XML, mail addresses, the metrics page, multipart bodies, DEFLATE, gzip and zlib, cookies; the HTTPS client's refusals of certificates (`oracles/go/tls`, live in `lake test`, `Tests/Tls.lean`); and, with Node and h11 (`oracles/go/requests/requests.py`, by hand), the request reader |
| `oracles/cbor2` | cbor2 | 6.3.0 | `oracles/cbor2/requirements.txt` | CBOR: what the decoder reads, and the deterministic encoding against cbor2's canonical one |
| `oracles/botocore` | botocore, and `cryptography` for the signatures it is given | 1.44.12, cryptography 50.0.2 | `oracles/botocore/requirements.txt` | Signature Version 4; CloudFront's signed URLs (`oracles/botocore/cloudfront.jsonl`), signed with the published test keys of `oracles/botocore/keys/` |
| `oracles/jwcrypto` | jwcrypto | 1.6.2 | `oracles/jwcrypto/requirements.txt` | JWS in compact form and JWK Sets |
| `oracles/aiosmtpd` | Python's `email` package, and aiosmtpd | Python 3.13's standard library (`main.py` refuses another; CI sets it up), aiosmtpd 1.4.6 | `oracles/aiosmtpd/requirements.txt` | Messages as a mail reader reads them (`oracles/aiosmtpd/main.py`); the SMTP client's sessions with a server (`oracles/aiosmtpd/live.py`, recorded in `oracles/aiosmtpd/*.txt`) |
| `oracles/opentelemetry` | OpenTelemetry's Python API, its W3C Trace Context propagator; `opentelemetry-proto`'s classes on Google's `protobuf` | opentelemetry-api 1.45.2, opentelemetry-proto 1.45.2, protobuf 7.36.2 | `oracles/opentelemetry/requirements.txt` | `traceparent` and `tracestate` as the propagator reads them (`oracles/opentelemetry/tracecontext.jsonl`); OTLP exports as the reference serializer writes them (`oracles/opentelemetry/otlp.jsonl`) |
| `oracles/websockets` | websockets, its Sans-I/O protocol | 15.0.1 | `oracles/websockets/requirements.txt` | A WebSocket server's side of a connection: frames, fragments, control frames and close codes |
| `oracles/moto` | moto's server, S3, SES API v2 and SQS | 5.2.6 | `oracles/moto/requirements.txt` | the recorded runs of the object store, multipart, email and queue models, and of `POST` forms |
| `oracles/stripe` | Stripe's Python library, and stripe-mock | stripe 17.1.0; stripe-mock 0.206.0 | `oracles/stripe/requirements.txt`, `oracles/stripe/run.sh` | the Stripe client's request and its check of a webhook's signature (`oracles/stripe/main.py`); the requests stripe-mock took and refused |
| `oracles/anthropic` | Anthropic's Python SDK, its types read with pydantic in strict mode | anthropic 2.15.0, pydantic 2.14.4 | `oracles/anthropic/requirements.txt` | the Messages API's reply, the request against the SDK's type, and a streamed reply as the SDK's `messages.stream` accumulates it (`oracles/anthropic/main.py`) |
| `oracles/google` | Google's OpenID Connect provider: its discovery document and JWK Set | Fetched on 2026-11-27 | the files themselves | Google's sign-in preset (`Tests/Oidc/Google.lean`) |
| `oracles/unicode` | Python's `str.casefold` and `unicodedata`; Unicode's `NormalizationTest.txt` | Unicode 15.1.0, Python 3.13's standard library (`main.py` refuses another Unicode; CI sets up 3.13) | `oracles/unicode/main.py`, `scripts/unicode-case-folding.py`, `scripts/unicode-tables.py`, which writes the test file with the tables | Unicode's full case folding; the general category of every code point (`oracles/unicode/category.jsonl`); NFC and NFD (`oracles/unicode/normalize.jsonl`, `oracles/unicode/NormalizationTest.txt`); the forms of a mail address's separators under NFKD (`oracles/unicode/separators.jsonl`) |
| `oracles/precis` | precis_i18n, and Python's `unicodedata` and `str.lower` | precis_i18n 1.1.0, the release whose tables are of Unicode 15.1.0; Python 3.13's standard library (`main.py` refuses another Unicode) | `oracles/precis/requirements.txt`, `oracles/precis/main.py` | PRECIS (RFC 8264, RFC 8265): the derived property, Bidi_Class, the properties the rules read and the mappings, of every code point (`oracles/precis/points.jsonl`); the contextual rules and the Bidi Rule (`oracles/precis/rules.jsonl`); the three profiles |
| `oracles/publicsuffix` | The Public Suffix List's own tests, `tests/test_psl.txt` | the list's commit `5138c39538e3` | `scripts/public-suffix-list.py`, which writes it with the rules | the public suffixes and registrable domains of `Lanes/Lib/Net/PublicSuffix.lean` |
| `oracles/wycheproof` | Project Wycheproof's test vectors (C2SP/wycheproof, Apache 2.0) | the commit `65ca494727a5` | `scripts/wycheproof.py`, which writes them | AES-256-GCM, ChaCha20-Poly1305, Ed25519, X25519, ECDH on P-256 and HKDF-SHA-256 (`Tests/Wycheproof.lean`, in `lake test`) |
| `oracles/libpq` | libpq, the copy psycopg-binary's wheel ships, loaded with ctypes; the program refuses another major | 18, in psycopg-binary 3.3.9 | `oracles/libpq/requirements.txt` | PostgreSQL's connection strings, URIs and service file |
| `oracles/postgres` | PostgreSQL | 16.16, 17.12 and 18.7, and the distribution's 16, in CI; recorded on 18.7 | `oracles/postgres/build.sh` | the store models, and the typed store's answers ("The typed store against PostgreSQL") |
| `oracles/hiredis` | hiredis's C library, the copy the hiredis wheel ships, loaded with ctypes; the program refuses another wheel | hiredis 1.3.0, in the wheel 3.3.0 | `oracles/hiredis/requirements.txt` | RESP: what Redis's reader reads, and a command's bytes |
| `oracles/redis` | Redis, and Valkey | the distribution's: recorded on Redis 7.0.15, also run on Valkey 7.2.14 | `oracles/redis/run.sh` (`LANES_REDIS_SERVER`) | the Redis model, the cache model's gets, sets and deletes, and the pub/sub model (`Tests/Redis/Oracle.lean`) |
| `oracles/sqlite` | SQLite, the one Lanes links | 3.52.0 | `TRUSTED.md`, "SQLite" | the typed store on SQLite (`Tests/Oracle/Service/Sqlite.lean`), its runs checked against the store model |

## Protocol modules

| Module | Oracle | Or why not |
| --- | --- | --- |
| `Lanes/Lib/Compress/Checksum.lean` | `oracles/go/flate` | Through gzip's and zlib's checks; CRC-32 also against its bitwise definition and the published check values (`Tests/Compress.lean`) |
| `Lanes/Lib/Compress/Deflate.lean` | `oracles/go/flate` | What it writes, read by Go in the oracle's cases |
| `Lanes/Lib/Compress/Gzip.lean` | `oracles/go/flate` | Known: a header with a reserved flag, which RFC 1952 has a decoder refuse and Go reads |
| `Lanes/Lib/Compress/Inflate.lean` | `oracles/go/flate` | |
| `Lanes/Lib/Crypto/Aead.lean` | `oracles/wycheproof` | A binding. ChaCha20-Poly1305: RFC 8439's vectors, and OpenSSL against the Lean reference on 801 generated inputs (`Tests/Aead.lean`). AES-256-GCM has no Lean reference, which would be AES's tables and a multiplication in GF(2^128): the GCM specification's test cases 13, 14 and 16 and its properties on 801 generated inputs stand in. Wycheproof: every vector with a 256-bit key and a 96-bit nonce, 66 of AES-GCM's 316 and 316 of ChaCha20-Poly1305's 325, of the classes Ktv, Pseudorandom, SpecialCase, ModifiedTag, EdgeCaseCiphertext, EdgeCasePolyKey, EdgeCaseTag and EdgeCasePoly1305; the types refuse the other sizes |
| `Lanes/Lib/Crypto/Certificate.lean` | `Tests/PostgresTls.lean` | The hash for channel binding of certificates `openssl` made, against `openssl dgst`, and accepted by PostgreSQL 16; the certificate is read by `Lanes/Lib/Encoding/Der.lean` |
| `Lanes/Lib/Crypto/ChaCha20Poly1305.lean` | `oracles/wycheproof` | Not a format: RFC 8439's vectors for the block, Poly1305 and the whole, Wycheproof's 316 vectors with a 96-bit nonce, and OpenSSL on 801 generated inputs (`Tests/Aead.lean`) |
| `Lanes/Lib/Crypto/Digest.lean` | | Not a format: SHA-256 (`Lanes/Lib/Crypto/Native.lean`) in hex (`Bytes.hex`), pinned on the empty text (`Tests/PostgresMigrations.lean`) |
| `Lanes/Lib/Crypto/Ed25519.lean` | `oracles/wycheproof` | A binding with no Lean reference, which would be the curve's arithmetic: RFC 8032's test vectors 1, 2, 3 and SHA(abc), and its properties on 301 generated keys (`Tests/Curve.lean`), stand in. Wycheproof: all 210 vectors. The 29 acceptable ones, of the classes SmallOrderPublicKey and MixedOrderPublicKey, check, as OpenSSL takes such keys; the invalid classes InvalidSignature, TruncatedSignature, SignatureWithGarbage, CompressedSignature, InvalidEncoding, SignatureMalleability and InvalidKtv are refused |
| `Lanes/Lib/Crypto/Hkdf.lean` | `oracles/wycheproof` | Not a format: RFC 5869's test cases 1 to 3, every length to 100 and at the limit against the limit's first bytes, and 8159 and 8160 bytes against the digest of what Python's `hmac` gives (`Tests/Hkdf.lean`). Wycheproof: 83 of 86 vectors, 3 of them of class MaximalOutputSize, 8160 bytes; the type refuses the 3 of class SizeTooLarge, 8161 |
| `Lanes/Lib/Crypto/Hmac.lean` | | Not a format: RFC 4231's vectors, and OpenSSL on thousands of inputs (`Tests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Md5.lean` | | Not a format: RFC 1321's examples, and the digests psql sent in the recorded sessions (`Tests/Postgres.lean`) |
| `Lanes/Lib/Crypto/Native.lean` | | A binding: OpenSSL against the Lean references, and Argon2id against RFC 9106 and the hashes and strings libsodium made (`Tests/Crypto.lean`) |
| `Lanes/Lib/Crypto/P256.lean` | `oracles/wycheproof` | A binding with no Lean reference, which would be the curve's arithmetic: RFC 5903's vector, agreement from both sides on 200 generated pairs, and keys at their bounds (`Tests/Curve.lean`), stand in. Wycheproof: `ecdh_secp256r1_ecpoint_test.json`, the 330 valid vectors, of the classes Normal, AdditionChain, CVE-2017-8932, EdgeCaseDoubling, EdgeCaseEphemeralKey and EdgeCaseSharedSecret; the type refuses the 16 of class InvalidCurveAttack, the 8 of CompressedPoint and the empty one of InvalidEncoding. `ecdh_secp256r1_test.json` is not embedded: its vectors with a key as OpenSSL writes it are these 346, and the others are DER this takes none of |
| `Lanes/Lib/Crypto/Pbkdf2.lean` | | Not a format: through SCRAM, against RFC 7677 and libpq's recorded session (`Tests/Postgres.lean`) |
| `Lanes/Lib/Crypto/PublicKey.lean` | `Tests/Signature.lean`, `Tests/Sign.lean` | The DER of keys and signatures, written and read by `Lanes/Lib/Encoding/Der.lean`, against what the `openssl` command writes, and read back from OpenSSL's; a public key's PEM against `openssl pkey -pubout` |
| `Lanes/Lib/Crypto/Sign.lean` | `Tests/Sign.lean`, `oracles/botocore` | A binding: RFC 6979's signatures, `openssl dgst -sign`, and `cryptography`'s signatures in the CloudFront oracle |
| `Lanes/Lib/Crypto/Sha1.lean` | | Not a format: FIPS 180-4's examples, and through RFC 6455's handshake example (`Tests/Oracle/WebSocket.lean`) |
| `Lanes/Lib/Crypto/Sha256.lean` | | Not a format: FIPS 180-4's examples, and OpenSSL on thousands of inputs (`Tests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Sha512.lean` | | Not a format: FIPS 180-4's examples, as `openssl dgst` computes them (`Tests/Crypto.lean`) |
| `Lanes/Lib/Crypto/Verify.lean` | `Tests/Signature.lean` | A binding: OpenSSL's check against `Rsa.verifyReference` and keys `openssl` made |
| `Lanes/Lib/Crypto/X25519.lean` | `oracles/wycheproof` | A binding with no Lean reference, which would be the curve's arithmetic: RFC 7748's vectors, its thousand chained multiplications and its key agreement, and agreement from both sides on 200 generated pairs (`Tests/Curve.lean`), stand in. Wycheproof: all 518 vectors, of the classes Normal, Ktv, Twist, SpecialPublicKey, SmallPublicKey, LowOrderPublic, NonCanonicalPublic, EdgeCaseShared, EdgeCaseMultiplication and EdgeCasePrivateKey; the 31 of class ZeroSharedSecret give no secret |
| `Lanes/Lib/Encoding/Base32.lean` | `oracles/go/base32` | Known: Go skips `\r` and `\n`, does not check the unused bits of the last character, reads nothing after a last group's padding, and reads a last group of one, three or six characters without padding as no bytes; proved to read back as written (`Base32.decode_eq_some_iff`) |
| `Lanes/Lib/Encoding/Base64.lean` | `oracles/go/base64` | |
| `Lanes/Lib/Encoding/Cbor.lean` | | Imports the modules below |
| `Lanes/Lib/Encoding/Cbor/Basic.lean` | | Values, not a format; a float's widths, checked against the machine's own conversion (`Tests/Cbor.lean`) |
| `Lanes/Lib/Encoding/Cbor/Classes.lean` | | Typed values to and from `Cbor`, not bytes; each reads back (`Cbor.nat?_ofNat`, `Cbor.int?_ofInt`, the `LawfulCbor` instances) |
| `Lanes/Lib/Encoding/Cbor/Decode.lean` | `oracles/cbor2` | Also RFC 8949's examples of Appendix A and its malformed inputs of Appendix F (`Tests/Cbor.lean`); proved to read back what the encoder writes (`Cbor.decode_encode`). Known: cbor2 refuses a map with two keys Python counts equal, such as `true` and `1`, where Lanes reads both; cbor2 reads a NaN's payload only in part |
| `Lanes/Lib/Encoding/Cbor/Derive.lean` | | Typed values to and from `Cbor`, not bytes; each reads back (`Cbor.Fields.readObject_object`, `Cbor.Codec.ofAlts`), and `Tests/Cbor.lean` pins the shapes against the JSON's |
| `Lanes/Lib/Encoding/Cbor/Encode.lean` | `oracles/cbor2` | Also Appendix A (`Tests/Cbor.lean`). Known: cbor2's canonical order puts shorter keys first (RFC 7049), where RFC 8949 §4.2.1 sorts them bytewise; cbor2 writes every NaN as `f97e00` |
| `Lanes/Lib/Encoding/Csv.lean` | `oracles/go/csv` | Known: Go reads CRLF inside a quoted field as LF, where we keep the field as written |
| `Lanes/Lib/Encoding/Der.lean` | `oracles/go/der` | Also X.690's examples (`Tests/Oracle/Der.lean`); proved to read exactly what it writes (`Der.read?_eq_some_iff`). Known: Go reads a tag number past 30, any depth where ours stops at `Der.Limits.maxDepth`, a UTCTime without seconds, a time with an offset from UTC and a GeneralizedTime with a fraction of a second, an INTEGER past `Der.maxIntegerBytes` and an OBJECT IDENTIFIER past `Der.maxOidBytes`, and refuses a subidentifier of 2^31 or more |
| `Lanes/Lib/Encoding/Digits.lean` | | Numbers in a base, read back as written (`Lanes/Lib/Encoding/Digits.lean`'s theorems); compared through every format that uses them |
| `Lanes/Lib/Encoding/Float.lean` | `oracles/go/float` | Known: Go reads `inf`, `infinity` and `nan` in any case, hexadecimal floats and an underscore between digits, has no bound on a text's length, and takes the first 800 of more digits before the point for the whole number; proved to read exactly its grammar (`Binary64.parse_iff`) and to read back what it writes (`Binary64.parse_format`) |
| `Lanes/Lib/Encoding/Pem.lean` | `oracles/go/pem` | Known: Go reads RFC 1421's headers, Base64 whose unused bits are set, and goes on to the next BEGIN line when a block does not read; proved to read back what it writes (`Pem.decode_write`) |
| `Lanes/Lib/Encoding/Protobuf.lean` | `oracles/opentelemetry` | Through the OTLP exports it writes (`Tests/Oracle/Otlp.lean`); proved to read back what it writes (`Lanes.Protobuf.read_encode`) |
| `Lanes/Lib/Encoding/QuotedPrintable.lean` | `oracles/go/quotedprintable` | Known: Go takes a `=` not followed by two hex digits, bytes past ASCII, a CR alone and a `=` that ends the text, and refuses blanks between a soft break's `=` and its line break; proved to read back what `Mail.quotedPrintable` writes (`QuotedPrintable.decode_quotedPrintable`) |
| `Lanes/Lib/Encoding/Utf16.lean` | `oracles/go/utf16` | Known: Go reads a surrogate not in a pair as U+FFFD, where `decode` refuses it; proved to read back as written (`Utf16.decode_eq_some_iff`) |
| `Lanes/Lib/Encoding/Varint.lean` | `oracles/go/varint` | Proved to read back what it writes (`Varint.readU_encodeU`, `Varint.readS_encodeS`) |
| `Lanes/Lib/File.lean` | | Not a format: a file replaced whole by the proved plan (`Tests/FileSystem.lean`, `Tests/Crypto.lean`) |
| `Lanes/Lib/Encoding/Fields.lean` | | Fields and constructors for any format of values, not a format; their laws are proved (`Lanes.Fields.pair`, `Lanes.Alts.sum`) |
| `Lanes/Lib/Encoding/Json.lean` | | Imports the modules below |
| `Lanes/Lib/Encoding/Json/Basic.lean` | | Values, not a format |
| `Lanes/Lib/Encoding/Json/Classes.lean` | | Typed values to and from `Json`, not text |
| `Lanes/Lib/Encoding/Json/Derive.lean` | | Typed values to and from `Json`, not text; each reads back (`Json.Fields.readObject_object`, `Json.Codec.ofAlts`), and `Tests/Derive.lean` pins the shapes; an object tagged by a field (`Json.Codec.typed`, `Json.Codec.typedOr`, `Json.Codec.typedOr_written`) is pinned by `Tests/Anthropic.lean` |
| `Lanes/Lib/Encoding/Json/Grammar.lean` | | RFC 8259's grammar, the spec the parser and printers are proved against; JSONTestSuite (`Tests/Json.lean`) |
| `Lanes/Lib/Encoding/Json/Parser.lean` | `oracles/go/json` | |
| `Lanes/Lib/Encoding/Json/Printer.lean` | `oracles/go/json` | Go parses what the printer writes in the parser's cases; proved to read back (`Json.parse_compress`) |
| `Lanes/Lib/Glob.lean` | `oracles/go/path` | Known: `**` as a whole name of a pattern matches across `/`, where Go reads it as `*` |
| `Lanes/Lib/Log.lean` | | Proved one line of JSON text that the parser reads back as the record (`Log.render_oneLine`, `Log.parse_render`); its fields in `slog`'s order checked by hand (`Tests/Log.lean`) |
| `Lanes/Lib/Metrics.lean` | `oracles/go/expfmt` | |
| `Lanes/Lib/Mail.lean` | | Imports the modules below |
| `Lanes/Lib/Mail/Address.lean` | `oracles/go/mail` | Mailboxes and lists against `net/mail` (`Tests/Oracle/NameAddr.lean`, `oracles/go/mail/nameaddr.jsonl`). Known: Go reads comments, groups, domain literals, a tab of a quoted string and an empty entry of a list, reads an encoded word that does not decode as an atom or with U+FFFD, keeps a control character one decodes to, drops one of an unknown charset after another word, reads a character past ASCII of general category Cc, Cf (but U+200C and U+200D), Zl or Zp, written or encoded, reads a default-ignorable character (U+200C and U+200D among them), U+2800, a space past ASCII, a character whose NFKD holds a separator of an address and U+3002 in a local part or a domain, and has no bounds; ours takes blanks before `@` and `>`. Proved to accept exactly its grammar (`Lanes.Mail.NameAddr.read?_iff`) |
| `Lanes/Lib/Mail/SeparatorForms.lean` | `oracles/unicode` | Data `scripts/unicode-tables.py` writes from `UnicodeData.txt`; every code point against the NFKD of Python's `unicodedata` (`oracles/unicode/separators.jsonl`, `Tests/Oracle/NameAddr.lean`) |
| `Lanes/Lib/Mail/Basic.lean` | `oracles/go/mail` | The address check against `net/mail` (`Tests/Aws/Mail.lean`): Go takes more forms, each a known difference |
| `Lanes/Lib/Mail/Message.lean` | `oracles/aiosmtpd` | Python's `email` reads the messages written (`Tests/Oracle/Message.lean`): each mailbox's name and address, the subject, the bodies and no defect. Known: Python makes each run of blanks in a name one space and counts a control character in a header as a defect, encoded or not. Proved to be CR LF lines within 998 octets (`Mail.Message.wellformed`) |
| `Lanes/Lib/Mail/Outbox.lean` | | Not a format: what an answer means to the outbox and to the email model, tested (`Tests/Smtp.lean`) |
| `Lanes/Lib/Mail/Smtp.lean` | `oracles/aiosmtpd` | A state machine: RFC 5321's, 3207's and 4954's example sessions and sessions recorded from aiosmtpd, replayed (`Tests/Smtp.lean`), and run live against aiosmtpd when its environment is there; what it decides is proved (`Lanes/Lib/Mail/SmtpSound.lean`) |
| `Lanes/Lib/Net/Dial.lean` | | Decisions, not a format: proved (`Dial.Lookups.latest_run`, `Dial.Dialing.sound_run`), model-checked (`Tests/Dial.lean`) and tested against PostgreSQL over TLS (`Tests/PostgresCores.lean`) |
| `Lanes/Lib/Net/Channel.lean` | | Decisions, not a format: proved (`Channel.Reading.sound_run`, `Channel.Ending.sound_run`), model-checked (`Tests/Channel.lean`) and tested over TLS against OpenSSL's client and `openssl s_client` (`Tests/CoresTls.lean`) |
| `Lanes/Lib/Net/Deadline.lean` | | Decisions, not a format: proved (`Deadline.Watch.wake_close`, `Deadline.Watch.wake_sleep`), model-checked (`Tests/Deadline.lean`) and tested on PostgreSQL (`Tests/PostgresLive.lean`) |
| `Lanes/Lib/Net/Ip.lean` | `oracles/go/netip` | |
| `Lanes/Lib/Net/Percent.lean` | `oracles/go/url` | Through the URL's cases, which decode and encode with it (`Tests/Oracle/Url.lean`) |
| `Lanes/Lib/Net/PublicSuffix.lean` | `oracles/publicsuffix` | The list's tests at the commit the rules are from, in `lake test` (`Tests/PublicSuffix.lean`) |
| `Lanes/Lib/Net/PublicSuffix/List.lean` | | Data, not a format: the list's rules as `scripts/public-suffix-list.py` writes them |
| `Lanes/Lib/Net/Url.lean` | `oracles/go/url` | |
| `Lanes/Lib/Otlp/Basic.lean` | `oracles/opentelemetry` | Through the exports of `Lanes/Lib/Otlp/Trace.lean`, `Lanes/Lib/Otlp/Metrics.lean` and `Lanes/Lib/Otlp/Logs.lean` |
| `Lanes/Lib/Otlp/Batch.lean` | | Not a format: the exporter's queue, a pure machine, proved bounded and counted (`Lanes.Otlp.Batch.step_bounded`, `Lanes.Otlp.Batch.step_counted`) |
| `Lanes/Lib/Otlp/Logs.lean` | `oracles/opentelemetry` | |
| `Lanes/Lib/Otlp/Metrics.lean` | `oracles/opentelemetry` | |
| `Lanes/Lib/Otlp/Trace.lean` | `oracles/opentelemetry` | |
| `Lanes/Lib/Path.lean` | `oracles/go/path` | `clean` and `join` against `path.Clean` and `path.Join`; `under` has no counterpart in Go's `path` and is proved (`Path.under_names`) |
| `Lanes/Lib/Pool.lean` | | Decisions, not a format: proved (`Pool.run_size`, `Pool.never_again`) and model-checked (`Tests/PostgresPool.lean`) |
| `Lanes/Lib/RateLimit.lean` | `oracles/go/rate` | |
| `Lanes/Lib/RateLimit/Table.lean` | | Not a format: a bucket per key, each `RateLimit.allow`, whose answers are Go's; the bounds are proved (`RateLimit.Table.size_allow_le`, `RateLimit.Table.allowed_le`) and its dropping and refusing tested (`Tests/Oracle/RateLimit.lean`) |
| `Lanes/Lib/Time/Civil.lean` | `oracles/go/time` | Through the formats, whose dates it computes |
| `Lanes/Lib/Time/Format.lean` | `oracles/go/time` | |
| `Lanes/Lib/Trace/Context.lean` | `oracles/opentelemetry` | Known: Python's regex takes a final newline after the flags and refuses one inside an extension, where ours refuses the first and takes the second; the HTTP request reader passes neither in a header; proved to read back what it writes (`Lanes.Trace.Parent.parse?_render`, `Lanes.Trace.State.parse?_render`) |
| `Lanes/Lib/Unicode/BidiClass.lean` | `oracles/precis` | Every code point, surrogates included, against `unicodedata.bidirectional` of the same Unicode version (`Tests/Oracle/Precis.lean`) |
| `Lanes/Lib/Unicode/BidiClassRuns.lean` | | Data, not a format: `UnicodeData.txt`'s bidi classes as `scripts/unicode-tables.py` writes them |
| `Lanes/Lib/Unicode/CaseFold.lean` | `oracles/unicode` | Every code point that folds, and generated text, against `str.casefold` of the same Unicode version (`Tests/Oracle/CaseFold.lean`) |
| `Lanes/Lib/Unicode/CaseFolding.lean` | | Data, not a format: `CaseFolding.txt`'s mappings as `scripts/unicode-case-folding.py` writes them |
| `Lanes/Lib/Unicode/GeneralCategory.lean` | `oracles/unicode` | Every code point, surrogates included, against `unicodedata.category` of the same Unicode version (`Tests/Oracle/GeneralCategory.lean`) |
| `Lanes/Lib/Unicode/GeneralCategoryRuns.lean` | | Data, not a format: `UnicodeData.txt`'s categories as `scripts/unicode-tables.py` writes them |
| `Lanes/Lib/Unicode/Hex.lean` | `oracles/unicode` | Through the tables it reads |
| `Lanes/Lib/Unicode/MarkRuns.lean` | | Data, not a format: eleven properties, a letter each, as `scripts/unicode-tables.py` writes them |
| `Lanes/Lib/Unicode/Marks.lean` | `oracles/precis` | Each mark of every code point against precis_i18n's tables and Python's NFKC and combining class (`Tests/Oracle/Precis.lean`) |
| `Lanes/Lib/Unicode/NormalizationData.lean` | | Data, not a format: combining classes, canonical mappings and composition exclusions as `scripts/unicode-tables.py` writes them |
| `Lanes/Lib/Unicode/Normalize.lean` | `oracles/unicode` | Every line of `NormalizationTest.txt` and every character outside its part 1, in `lake test`; generated text against `unicodedata.normalize` of the same Unicode version (`Tests/Oracle/Normalize.lean`) |
| `Lanes/Lib/Unicode/Precis.lean` | `oracles/precis` | RFC 8265's tables of examples; the three profiles on generated strings and the mappings of every code point against precis_i18n and `str.lower` (`Tests/Oracle/Precis.lean`). Known: Python's Final_Sigma, and precis_i18n's NFKC of a halfwidth Hangul letter |
| `Lanes/Lib/Unicode/Precis/Context.lean` | `oracles/precis` | Each contextual rule and the Bidi Rule, where it holds and where it fails, and generated strings against precis_i18n (`Tests/Oracle/Precis.lean`) |
| `Lanes/Lib/Unicode/Precis/Property.lean` | `oracles/precis` | The derived property of every code point against precis_i18n (`Tests/Oracle/Precis.lean`) |
| `Lanes/Lib/Unicode/PrecisData.lean` | | Data, not a format: the width and lowercase mappings as `scripts/unicode-tables.py` writes them |
| `Lanes/Lib/Unicode/Runs.lean` | `oracles/unicode` | Through the general categories; the index is proved to answer as its runs (`Unicode.RunTable.get_ofRuns`) |
| `Lanes/Web/Auth/Callback.lean` | | Not a format: the order of a callback's decisions, proved (`OAuth.Callback.accepted`) and model-checked (`Tests/OAuth.lean`) |
| `Lanes/Web/Auth/IdToken.lean` | | The claims of an ID token, decided and proved (`OAuth.IdToken.verify_accepted`); its JWS is `Jose`'s |
| `Lanes/Web/Auth/Jose.lean` | `oracles/jwcrypto` | |
| `Lanes/Web/Auth/Login.lean` | | Not a format: failed attempts and sessions, and their bounds |
| `Lanes/Web/Auth/OAuth.lean` | | A flow, model-checked against an attacker's browser (`Tests/OAuth.lean`); the providers' documents are recorded (`oracles/google`) |
| `Lanes/Web/Auth/Password.lean` | | PHC strings of Argon2id: read and written back as libsodium's `crypto_pwhash_str` wrote four (`Tests/Crypto.lean`), and proved to read back as written (`Auth.Phc.parse?_encode`); no reference is run on generated strings, since none is linked in CI's toolchain |
| `Lanes/Web/Auth/Rows.lean` | | Not a format: rows of the typed store, whose SQL is the driver's (`Tests/Oracle/Service/Db.lean`) |
| `Lanes/Web/Auth/Token.lean` | | Tokens only Lanes writes and reads; proved to accept exactly what it signs, before it expires (`Auth.verify_eq_some`) |
| `Lanes/Web/Html/Basic.lean` | | Proved against a model of the HTML tokenizer (`Html.lex_render`); not yet compared with html5lib or a browser |
| `Lanes/Web/Html/Entities.lean` | `oracles/go/html` | The table: every name is asked of Go's `html.UnescapeString` (`Tests/Oracle/Html.lean`, replayed in `lake test`). Known: Go leaves out `&nLt;` and `&nGt;` |
| `Lanes/Web/Html/Htmx.lean` | | Attributes from routes, not a format of its own |
| `Lanes/Web/Html/Sanitize.lean` | | Its output is proved to hold only what the policy allows (`Html.sanitize_safe`), whatever its reader makes of the input; the reader is tested on attacks written by hand and on generated inputs, whose output it must read back as written (`Tests/Oracle/Html.lean`). A comparison with html5lib's tokenizer is owed |
| `Lanes/Web/Html/Syntax.lean` | | The template syntax, elaborated to `Html.Basic`'s values |
| `Lanes/Web/Html/Unescape.lean` | `oracles/go/html` | Known: Go reads `&#x;` as U+FFFD and keeps a decimal reference of one digit without `;`, where the WHATWG standard keeps the first as written and reads the second |
| `Lanes/Web/Http/Basic.lean` | | HTTP as data, not text |
| `Lanes/Web/Http/Compress.lean` | | Decisions on a response and its codings, not a format: tested in `Tests/Compress.lean`; its bytes are `Gzip`'s |
| `Lanes/Web/Http/Conn.lean` | | A connection's decisions, proved (`Lanes/Web/Http/ConnSound.lean`); its bytes are `Wire`'s and `ReadRequest`'s |
| `Lanes/Web/Http/Cookie.lean` | `oracles/go/cookie` | A `Cookie` header against `http.ParseCookie`, and the `Set-Cookie` header it writes as `http.ParseSetCookie` reads it (`Tests/Oracle/Cookie.lean`); also proved to read back what it writes (`Lanes/Web/Http/CookieSound.lean`). Known: Go refuses a whole `Cookie` header for one piece RFC 6265 4.2.1 does not allow (no `=`, an empty piece, a name that is not a token, a value outside cookie-octet), where ours drops a piece with no `=` or no name and keeps the others as written; Go leaves a `Max-Age` past 2^63 - 1 unparsed |
| `Lanes/Web/Http/Front.lean` | | Decisions, not a format |
| `Lanes/Web/Http/Gate.lean` | | Decisions, not a format |
| `Lanes/Web/Http/Grammar.lean` | | RFC 9110's tokens and field values, used by the reader and the writer |
| `Lanes/Web/Http/Accept.lean` | | Decisions, not a format |
| `Lanes/Web/Http/Admit.lean` | | Decisions and a system, not a format |
| `Lanes/Web/Http/Direct.lean` | | Decisions, not a format |
| `Lanes/Web/Http/LiveWire.lean` | `Tests/LiveServe.lean` | A format of our own between an instance and its clients: values, spans, versions and tokens read back what was written (`Tests/LiveServe.lean`); a version is PostgreSQL's snapshot text, whose oracle is the server (`Lanes/Services/Postgres/Live.lean`'s row) |
| `Lanes/Web/Http/Loopback.lean` | | A front end with no socket for tests, not a format: its bytes are `Conn`'s and `Wire`'s |
| `Lanes/Web/Http/FileType.lean` | `oracles/go/mime` | `mime.TypeByExtension`, recorded in `oracles/go/mime/extensions.jsonl`. Go adds a MIME database to its own table, on unix the machine's; the program points Go's loader at the database pinned beside it, `oracles/go/mime/globs2` (FreeDesktop's shared-mime-info 2.4, GPL 2.0 or later, as Ubuntu 24.04 installs it), and at no other file, so the answers are the same on every machine. Known: that database has more extensions than ours, gives `.otf` to OpenDocument and `.wav` IANA's `audio/vnd.wave` where ours has `font/otf` and `audio/wav`, and has no `.webmanifest`; Go lowers letters that are not ASCII |
| `Lanes/Web/Http/MediaType.lean` | `oracles/go/mime` | |
| `Lanes/Web/Http/Multipart.lean` | `oracles/go/multipart` | Go's `Reader` is laxer, each a `known` difference in `Tests/Oracle/Multipart.lean`: it reads a body with no delimiter as no parts, takes a bare line feed for CR LF, a delimiter not on a line of its own as text, header names that are no tokens, folded header lines, headers that are not UTF-8, and a body that ends after a delimiter with no last delimiter; ours refuses them. Proved to read back what it writes (`Multipart.parse_write`) |
| `Lanes/Web/Http/Streaming.lean` | | Decisions, not a format: proved (`Streaming.sentDue_taken`, `Streaming.Heads.lookup_enter`), model-checked with `Conn.step` (`Tests/Streaming.lean`) and tested on loops (`Tests/CoresStream.lean`) |
| `Lanes/Web/Http/Offload.lean` | | Decisions, not a format: proved (`Offload.World.sound_run`, `Offload.World.begin_waits`), model-checked (`Tests/Offload.lean`) and tested on loops (`Tests/CoresOffload.lean`), with one thread |
| `Lanes/Web/Http/Ops.lean` | | Routes and access for the operators' endpoints; their page is `Metrics`' |
| `Lanes/Web/Http/ReadRequest.lean` | `oracles/go/requests` | Go's, Node's and h11's servers on `Tests/ReadRequest.corpus`, by hand and not in CI; `lake test` replays the corpus against the reader's own verdicts |
| `Lanes/Web/Http/Route.lean` | | Routes as values, proved (`Lanes/Web/Http/RouteSound.lean`) |
| `Lanes/Web/Http/Shutdown.lean` | | When a draining server stops, not a format or a service: proved (`Shutdown.step_stop`), and run with a real SIGTERM in `Tests/Ops.lean` |
| `Lanes/Web/Http/SigV4.lean` | `oracles/botocore` | |
| `Lanes/Web/Http/Sniff.lean` | `oracles/go/sniff` | `http.DetectContentType`. Known: Go adds a charset to text types, reads 512 bytes where WHATWG's resource header is 1445, matches a byte order mark only in a body of four bytes or more, and checks an MP4's major brand only within its box, where WHATWG checks it whatever the box's size |
| `Lanes/Web/Http/SharedCache.lean` | | RFC 9111's rules for a shared cache, as decisions on a response, not a format; checked against a seeded bug in `Tests/SharedCache.lean`. A run through a real CDN or Varnish is owed |
| `Lanes/Web/Http/Sse.lean` | | Proved to read what it writes against a model of the WHATWG reader (`Lanes/Web/Http/SseSound.lean`); a comparison with another reader, a browser's, is owed |
| `Lanes/Web/Http/Stream.lean` | | Pieces and parts of a streamed body through the gate, not a format: the bytes are `Conn`'s and `Wire`'s |
| `Lanes/Web/Http/Trace.lean` | | Not a format: the `traceparent` it reads and writes is `Lanes/Lib/Trace/Context.lean`'s, and the spans `Lanes/Lib/Otlp/Trace.lean`'s |
| `Lanes/Web/Http/Upgrade.lean` | | The interface of a protocol a connection switches to, not a format |
| `Lanes/Web/Http/View.lean` | | Reads answered from the state, not a format |
| `Lanes/Web/Http/Waiting.lean` | | Request ids, not a format |
| `Lanes/Web/Store.lean` | | An interface, not a format |
| `Lanes/Web/Http/WebSocket.lean` | `oracles/websockets` | Its frames proved to read back (`WebSocket.decode_encode`); RFC 6455's examples (`Tests/Oracle/WebSocket.lean`). Known: websockets' Sans-I/O layer leaves a text's UTF-8 to the layer above, fails a close inside a fragmented message, and counts a control frame against a fragmented message's limit |
| `Lanes/Web/Http/WebSocketSession.lean` | `oracles/websockets` | A socket's decisions behind the gate; its frames are `WebSocket`'s, proved to be ones a client reads back (`WebSocket.Session.step_writes`). Live against websockets' client (`oracles/websockets/live.py`, run by `Tests/WebSocket.lean` when the oracle's environment is there) |
| `Lanes/Web/Http/Wire.lean` | | Owed for `Response.read`: no reference reads generated responses beside it, and `oracles/go/requests` runs the request reader only. The writer is proved against the reader (`Lanes/Web/Http/WireSound.lean`); the responses it reads are those of `openssl s_server` (`Tests/Tls.lean`) and moto (`oracles/moto`) |
| `Lanes/Web/Http/WireSpec.lean` | | The spec the wire format is proved against |

## Outside models

| Model | Recorded run | Or why not |
| --- | --- | --- |
| `Lanes/Outside/Basic.lean` | | What an outside may do, `Outside`, and no service |
| `Lanes/Outside/Cache.lean` | `oracles/redis/redis.jsonl` | Its gets, sets and deletes, against Redis with eviction, expiry, lost answers and a restart from a snapshot, which it allows only with `stale`; also checked against a seeded bug in `Tests/Cache.lean`. Leases are memcached's, and no run is recorded from memcached |
| `Lanes/Outside/Clock.lean` | | A clock is not a service to record: its jumps and skew are what NTP and the kernel document; checked against a seeded bug in `Tests/WallClock.lean` |
| `Lanes/Outside/Effects/Basic.lean` | | The class of services with a lifecycle; its instances are below |
| `Lanes/Outside/Effects/Email.lean` | `oracles/moto/ses.jsonl` | Through SES. SMTP's sessions with aiosmtpd are recorded (`oracles/aiosmtpd`) but not checked against the model: no system sends through SMTP in them |
| `Lanes/Outside/Environment.lean` | `Tests/Environment.lean` | Not a service: the model is any list of variables, so there is nothing a real environment could do that it does not allow. Run live: a reader on the process's environment reads what `IO.getEnv` reads. Its parsers of values are Lean's `String.toNat?` and `String.toInt?` and a fixed list of words, with no standard to read differently |
| `Lanes/Outside/Events.lean` | | Owed, with Payments: stripe-mock sends no webhook; runs written by hand (`Tests/Outside.lean`) and with the fake Stripe (`Tests/Stripe.lean`) |
| `Lanes/Outside/FileSystem.lean` | `Tests/FileSystem.lean` | The model below as an outside; runs written by hand, with `io` errors and a power loss |
| `Lanes/Outside/FileSystem/Basic.lean` | `Tests/FileSystem.lean` | Run live, not recorded: every `lake test` makes a script of calls in a temporary directory and checks each answer, errors included, against the model's. A loss of power cannot be run: what it leaves is the model's assumption, trusted (`TRUSTED.md`) |
| `Lanes/Outside/FileSystem/Log.lean` | | A pattern proved on the model, not a service; checked at every crash point in `Tests/FileSystem.lean` |
| `Lanes/Outside/FileSystem/Replace.lean` | | A pattern proved on the model, not a service; checked at every crash point in `Tests/FileSystem.lean`, and run by `File.replace` |
| `Lanes/Outside/Idempotent.lean` | | Owed, with Payments: SES and S3 take no idempotency key, and stripe-mock reads none; runs written by hand (`Tests/Outside.lean`) and with the fake Stripe (`Tests/Stripe.lean`) |
| `Lanes/Outside/ObjectStore.lean` | `oracles/moto/s3.jsonl`, `oracles/moto/s3-post.jsonl` | `POST` uploads as writes granted to a browser |
| `Lanes/Outside/PubSub.lean` | `oracles/redis/redis-pubsub.jsonl` | Through Redis's pub/sub, with the subscriber's connection killed between publishes; runs written by hand (`Tests/Redis/Model.lean`). PostgreSQL's `NOTIFY` is not checked against it |
| `Lanes/Outside/Queue.lean` | `oracles/moto/sqs.jsonl` | A standard queue with a dead-letter queue, and a FIFO queue, through `Aws.Sqs`. Known: moto 5.2.6 deletes a message with any receipt it was given, where SQS may keep it after a delete with a stale one; the model allows both |
| `Lanes/Outside/Rpc.lean` | `oracles/moto/s3.jsonl`, `oracles/moto/ses.jsonl` | The calls the object store's and the email model are made of |
| `Lanes/Outside/Store/Basic.lean` | `oracles/postgres/store.jsonl` | |
| `Lanes/Db/Model.lean` | `oracles/postgres/db.jsonl`, `oracles/postgres/histories.jsonl`, `oracles/postgres/faults.jsonl` | "The typed store against PostgreSQL" |
| `Lanes/Db/Migration.lean` | `oracles/postgres/migrations.jsonl` | It has no SQL: the oracle compares five migrations' SQL, written in the test, with their functions; "The typed store against PostgreSQL" |
| `Lanes/Outside/Throttle.lean` | | Owed: no service in CI answers 429 as a real one does; checked against a seeded bug in `Tests/Throttle.lean` |

## The typed store against PostgreSQL

Every proof about an application's data is a proof against the model of the store
(`Lanes/Db/Query.lean`, `Lanes/Db/Model.lean`). These oracles compare the model with PostgreSQL.

- Nightly CI runs them on the distribution's PostgreSQL 16 and on 16.16, 17.12 and 18.7
  (`.github/workflows/services.yml`).
- `oracles/postgres/run.sh --version V` runs them on the version `V` that
  `oracles/postgres/build.sh` builds from pinned source: 16.15, 16.16, 17.11, 17.12 or 18.7.
- `LANES_ORACLE_CASES` is the number of generated cases of each, 2,000 in `run.sh`.

What they run on:

- `db` (`Tests/Oracle/Service/Db.lean`) runs through the driver
  (`Lanes/Services/Postgres/IO/Db.lean`): 500 calls one at a time, 240 three at once, migrations
  and ids.
- `edges`, `histories` and `faults` run on a connection of their own
  (`Tests/Oracle/Service/Wire.lean`): a socket and the pure connection, `Postgres.Conn.step`.
  They follow the same pure functions as the driver (`Sql.start`, `Sql.reply`, `Sql.committed`,
  `Retry.next`) and use nothing of `Lanes/Services/Postgres/IO/`.
- Their schema (`Tests/Oracle/Service/Pg.lean`) has each column type as a key, as an index
  column and as a nullable column, a key of four columns, a table of key columns only, two
  unique indexes on one table, and a jobs table.
- Their values are the edges of each type: 19 integers with both extremes, 33 texts (empty,
  control characters, U+0080, U+FFFF, U+10000, U+10FFFF, quotes, a backslash) and 15 byte
  strings (empty, zero bytes, bytes that are not UTF-8, all 256 values). `lake test` checks the
  pools hold them (`Edges.poolsWitnessed`).

`edges` (`Tests/Oracle/Service/Edges.lean`), one call at a time:

- 80,000 calls. Every answer is compared with `Txn.run`. After each 40 calls the rows are read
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

`histories` (`Tests/Oracle/Service/Histories.lean`), transactions open at once:

- Two or three connections, advanced a round trip at a time in a chosen order. A connection
  that waits for a lock is passed over.
- Each call is recorded when it begins and when its result is known. `State.run` then checks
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

`faults` (`Tests/Oracle/Service/Faults.lean`), connections lost:

- 2,000 calls of one attempt. At a request chosen at random, `COMMIT` included, the client
  closes its socket once the request is sent, or the backend is ended (`pg_terminate_backend`)
  before or after the request is sent.
- Once the backend is gone every row is read, and `State.run` checks the run: committed took
  effect, failed did not, unknown did either.
- A call is answered unknown only when the last request it sent was its `COMMIT`. A call
  whose backend was ended before `COMMIT` was sent never took effect.
- Not established: where inside `COMMIT` a fault landed. In the runs, of 2,000 calls a
  version, a socket closed once `COMMIT` was sent left 137 calls that changed rows, and each
  took effect. A backend ended once `COMMIT` was sent had answered, or left a call that did
  not take effect (2 to 7 a version).
- The driver's new attempt after a lost connection is not run: the oracle's connection is its
  own.

`migrations` (`Tests/Oracle/Service/Migrations.lean`), a migration's SQL against its function
(`Db.Migration`):

- Five migrations: a column added with a default, a nullable column added, `runs` added to a
  jobs table (`Jobs.Queue.addRuns`), a table made and filled from another, and rows rewritten
  where a condition holds.
- From every database of at most three candidate rows of the tables before it (two for two of
  them), keyed, with integers -1, 0, 1 and 2^63 − 1 and texts empty, `a` and `é`, the SQL runs in
  a schema of its own inside a transaction that is rolled back (`Postgres.Typed.runMigration`,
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
| `Lanes/Services/Anthropic.lean` | | Imports the modules below |
| `Lanes/Services/Anthropic/Client.lean` | | Decisions, not a format: what a status reads as and when to try again are tested case by case (`Tests/Anthropic.lean`) and proved (`Anthropic.again_retryable`, `Anthropic.again_stream`, `Anthropic.again_bounded`, `Anthropic.again_after`); the request's body is `Messages.lean`'s |
| `Lanes/Services/Anthropic/Messages.lean` | `oracles/anthropic` | See "Anthropic" below |
| `Lanes/Services/Anthropic/Model.lean` | | Owed: no run is recorded from the API, for want of a key in CI (issue #654); see "Anthropic" below |
| `Lanes/Services/Anthropic/Stream.lean` | `oracles/anthropic` | See "Anthropic" below |
| `Lanes/Services/Anthropic/Testing.lean` | | A fake for tests, not a client |
| `Lanes/Services/Aws.lean` | | Imports the modules below |
| `Lanes/Services/Aws/CloudFront.lean` | `oracles/botocore` | The policy and the whole link, signature included, against botocore's `CloudFrontSigner` |
| `Lanes/Services/Aws/Imds.lean` | | Client only: tested against fakes of the metadata service (IMDSv2) and of a container's endpoint, written from AWS's documentation, run in `Tests/Aws/Imds.lean`; no emulator of either runs in CI |
| `Lanes/Services/Aws/Refresh.lean` | | A policy, not a format: proved (`Aws.Refresh.current_fresh`, `Aws.Refresh.refresh_in_time`) and model-checked against a model of the metadata service (`Tests/Aws/Refresh.lean`) |
| `Lanes/Services/Aws/Ses.lean` | `oracles/moto` | The calls against moto; its address check is `Lanes/Lib/Mail/Basic.lean`'s |
| `Lanes/Services/Aws/Sqs.lean` | `oracles/moto/sqs.jsonl` | The calls against moto (`Tests/Aws/SqsMoto.lean`) |
| `Lanes/Services/Oidc.lean` | | Imports the modules below |
| `Lanes/Services/Oidc/GitHub.lean` | | Client only: GitHub's answers in the shapes its REST documentation gives, written by hand (`Tests/Oidc/GitHub.lean`); none is recorded from GitHub |
| `Lanes/Services/Oidc/Google.lean` | `oracles/google` | The preset's endpoints, issuers and algorithms against Google's discovery document and JWK Set as recorded (`Tests/Oidc/Google.lean`) |
| `Lanes/Services/Postgres.lean` | | Imports the modules below |
| `Lanes/Services/Postgres/Attempt.lean` | `oracles/postgres/db.jsonl` | An attempt's requests, not a format: the oracle's transactions run through `Stage.next` against PostgreSQL itself (`Tests/Oracle/Service/Db.lean`); proved (`Postgres.Stage.next_committed`) |
| `Lanes/Services/Postgres/Bytes.lean` | `Tests/Postgres.lean`, `oracles/postgres` | The fields of the messages, in the sessions recorded from PostgreSQL 16 and psql 16 (`Tests/Postgres/`) |
| `Lanes/Services/Postgres/ConnInfo.lean` | `oracles/libpq` | Connection strings and URIs against `PQconninfoParse`, and service files against what `PQconnectStartParams` takes from them (`Tests/Oracle/Libpq.lean`). Known: libpq keeps percent-decoded bytes that are not UTF-8, which a Lean string cannot hold |
| `Lanes/Services/Postgres/Conn.lean` | `Tests/Postgres.lean`, `oracles/postgres` | A state machine, not a format: the recorded sessions, and the live runs |
| `Lanes/Services/Postgres/Live.lean` | `Tests/PostgresLiveStore.lean` | A snapshot as PostgreSQL 16 writes it, read with `Lanes/Web/Http/LiveWire.lean`, and whether it sees a transaction PostgreSQL notified, against the server; the payload is a format of our own between instances, which reads back what it wrote (`Tests/PostgresLiveStore.lean`) |
| `Lanes/Services/Postgres/Message.lean` | `Tests/Postgres.lean`, `oracles/postgres`, `Tests/PostgresListen.lean` | The messages, in the recorded sessions; written and read again against a live server; notifications as a live server sends them |
| `Lanes/Services/Postgres/Scram.lean` | `Tests/Postgres.lean`, `Tests/PostgresTls.lean` | RFC 7677's example and libpq's recorded session; with channel binding, Python's `hashlib` and PostgreSQL 16 with TLS |
| `Lanes/Services/Postgres/Settings.lean` | `Tests/PostgresLive.lean`, `oracles/libpq` | libpq's variables and password file: `psql` connects with the same, against PostgreSQL 16; its strings and service files through `ConnInfo.lean`'s oracle; which source wins, by hand from libpq's documentation (`Tests/PostgresSettings.lean`) |
| `Lanes/Services/Postgres/Sql.lean` | `oracles/postgres/edges.jsonl`, `oracles/postgres/db.jsonl` | "The typed store against PostgreSQL"; a value reads back from its parameter (`Postgres.Sql.decode_param`) |
| `Lanes/Services/Postgres/Probe.lean` | | Decisions, not a format: proved (`Listen.Probe.wake_dead`, `Listen.Probe.follow_quiet`), model-checked (`Tests/ListenProbe.lean`) and tested on PostgreSQL behind a path that dies (`Tests/PostgresListen.lean`) |
| `Lanes/Services/Postgres/Migration.lean` | `oracles/postgres/migrations.jsonl` | It is the oracle's comparison: the SQL it builds is the store's own (`Postgres.Sql`), compared under `Lanes/Services/Postgres/Sql.lean` |
| `Lanes/Services/Postgres/Testing.lean` | `oracles/postgres/migrations.jsonl` | The test kit that runs a migration's SQL for the oracle and an application's checks, not a client |
| `Lanes/Services/Postgres/Table.lean` | `oracles/postgres` | The SQL of the store's operations, against PostgreSQL itself |
| `Lanes/Services/Redis.lean` | | Imports the modules below |
| `Lanes/Services/Redis/Conn.lean` | | A state machine, not a format: its bytes are `Resp.lean`'s; tested pure, on generated runs and live against `redis-server` (`Tests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Model.lean` | `oracles/redis/redis.jsonl` | With eviction, a time to live passing, a command held past its deadline by `DEBUG SLEEP`, `CLIENT KILL` and `DEBUG RELOAD NOSAVE`; each fault the run shows is refused with it turned off (`Tests/Redis/Oracle.lean`). Not run against a failover between replicas, which the reload stands in for |
| `Lanes/Services/Redis/Request.lean` | | Commands and the meaning of their replies, not a format: every command live against `redis-server` (`Tests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Subscriber.lean` | | Decisions, not a format: tested pure and live across a killed connection (`Tests/Redis/Client.lean`) |
| `Lanes/Services/Redis/Resp.lean` | `oracles/hiredis` | Every whole value read from the front of generated inputs and how the reader stops, and a command's bytes (`Tests/Redis/Resp.lean`); proved to read back what it writes (`Redis.Value.read_encode`). Known: hiredis reads a double as C's `strtod` does and refuses one `strtod` reads as infinite; takes a simple string, an error or a verbatim string's format that is not UTF-8, a big number with zeros in front, `-0` or no digits, and an attribute; waits for a bulk string or an aggregate past `Limits` |
| `Lanes/Services/S3.lean` | | Imports the modules below |
| `Lanes/Services/S3/Basic.lean` | `oracles/moto`, `oracles/botocore` | Its calls signed as botocore signs, and run against moto |
| `Lanes/Services/S3/Multipart.lean` | `oracles/moto/s3-multipart.jsonl`, `Tests/S3Upload.lean` | The flow and the calls by hand against moto (`Tests/Oracle/Service/S3Multipart.lean`), where a completed object's ETag is the one `etagOf` gives its parts, as on the fake (`Tests/S3Upload.lean`), and its SHA-256 the composite of its parts', live only (moto gives no `-N`); botocore 1.44's presigned `UploadPart` recorded as a vector; the flow model-checked against `Lanes/Services/S3/MultipartModel.lean` (`Tests/Multipart.lean`). Known: moto 5.2.6 answers `500`, not `404 NoSuchUpload`, to a part or a Complete sent after an abort; an abort of an upload aborted or completed it answers `404 NoSuchUpload`, which the model takes as `gone` |
| `Lanes/Services/S3/MultipartModel.lean` | `oracles/moto/s3-multipart.jsonl` | Parts by their size and digests, not their bytes; a part or a Complete refused for its checksum (`BadDigest`) is a `refused` like any other |
| `Lanes/Services/S3/Post.lean` | `oracles/moto/s3-post.jsonl`, `Tests/S3Upload.lean` | Forms posted to moto (`Tests/Oracle/Service/S3Post.lean`): moto reads the form and stores the file at its key, with its type. Known: moto 5.2.6 reads no policy, so it admits a file over the range, another key and an expired policy, which `Post.check` refuses as S3 documents; that check is AWS's documented example and botocore 1.44's `generate_presigned_post`, recorded as vectors, and the policy is proved to read back (`S3.Post.form_policy`) |
| `Lanes/Services/S3/Testing.lean` | | A fake for tests, not a client: it checks signatures with the client's own `SigV4`, so the client is compared with moto and botocore, not with it |
| `Lanes/Services/S3/Xml.lean` | `oracles/go/xml` | |
| `Lanes/Services/Sqlite/Attempt.lean` | `Tests/Sqlite/Sql.lean` | An attempt's requests, not a format: generated transactions run through `Stage.next` against SQLite itself; proved (`Sqlite.Stage.next_committed`) |
| `Lanes/Services/Sqlite/Basic.lean` | `Tests/Sqlite/Binding.lean` | SQLite's values and result codes, as the SQLite linked gives them; where a reply stops against its Lean reference (`Answer.bounded`) |
| `Lanes/Services/Sqlite/Store.lean` | `oracles/sqlite/sqlite.jsonl` | The store's own tables and the catalog's columns, not a format: against SQLite itself (`Tests/Sqlite/Store.lean`) |
| `Lanes/Services/Sqlite/Sql.lean` | `Tests/Sqlite/Sql.lean` | Every answer of 520 generated calls, and the tables after them, against `Op.apply`, on the SQLite linked; a value reads back from its parameter (`Sqlite.Sql.decode_param`) |
| `Lanes/Services/Stripe.lean` | | Imports the modules below |
| `Lanes/Services/Stripe/Client.lean` | `oracles/stripe` | See "Stripe" below |
| `Lanes/Services/Stripe/Payments.lean` | | Owed: no recorded run until a run in test mode (issue #411); see "Stripe" below |
| `Lanes/Services/Stripe/Testing.lean` | | A fake for tests, not a client |

### Anthropic

- **Anthropic's Python SDK** (`Tests/Oracle/Anthropic.lean`, a pure oracle). A reply's body is
  read as a `Reply` and by the SDK's `Message`, validated in strict mode. The answer is the id,
  the model, the stop reason and sequence, the four counts of tokens, and each block as its type
  and fields. Bodies are generated with the fields the service adds, blocks of each type,
  thinking among them, and some edited: a field taken out, or given a value of another type.
- Generated bodies have blocks of every type the SDK names, some with a field more than ours
  reads (`citations`, `caller`, a field of no type), which ours keeps whole and summarises by
  their type's fields.
- **The SDK's stream** (the same package, op `stream`). A streamed reply's body is folded by
  `Outcome.ofBody` and given to the SDK's `client.messages.stream` through an HTTP transport
  that sends nothing. The answer is how the stream ended (`stop`, `error` or `cut`) and the reply
  so far. Streams are generated from a reply's blocks, text cut into deltas and inputs into
  pieces of JSON, with pings, events of another type and deltas the block does not take among
  them; then some are cut short, at an event or within one, some ended by an `error` event, and
  some written with CRLF. A stream the SDK raises on, other than by its `error` event, is one
  ours finds malformed.
- Each block is summarised by its type's fields: text with its count of citations, a tool's and
  a server tool's use with their input.
- Known: in a stream cut inside a tool's input, the SDK parses the JSON so far, and ours keeps
  the input the block started with. A stopped input that does not read as JSON, as one cut at
  `max_tokens`, the SDK parses as far as it can, and ours keeps as the string that came.
- Known: the SDK passes over a delta its block does not take, which ours finds malformed; the
  generator writes one in a block in nineteen. The SDK fails on a `message_delta` without
  `usage`, as the API's documentation shows one, and ours keeps the counts.
- Known: the SDK's types name the blocks and stop reasons of its release, and want `type` to be
  `message` and `role` to be `assistant`. Ours keeps a block of another type, reads any stop
  reason, and reads neither `type` nor `role`, so it reads a reply the SDK refuses. These are
  generated only in bodies with no other edit.
- Known: the SDK reads a count of tokens as any integer, and ours as a natural number. The SDK in
  strict mode reads a count only as an integer literal, and ours reads `25.0` and `1e2` by their
  value.
- **The SDK's request type** (the same package, op `request`). The body of a generated `Request`,
  with each kind of block, tools, metadata, stop sequences and a temperature, is validated by
  `MessageCreateParamsNonStreaming` in strict mode, which checks each field's name and the type
  of its value. Pydantic validates a request's blocks loosely: it takes a text block without its
  text.
- **The model has no recorded run from the API.** Recording one needs a key, which CI does not
  have. The client's runs against the fake (`Tests/Anthropic.lean`) are checked against the
  model with `Outside.allows`: a reply, a tool's use, a reply cut at `max_tokens`, limits tried
  again after a `retry-after-ms` and a `retry-after` in seconds, failures tried again until
  `retries_max`, a failure marked `x-should-retry: false`, a refusal, a spent limit, a cut stream, a
  failed stream, another key, and no answer by the deadline. The fake is written from the API's
  documentation, so it checks the client against the documentation, not the model against the
  service. With `ANTHROPIC_API_KEY` set, `lake test` sends one small request to the API and
  checks its run against the model too.

### Stripe

Two references, and what neither checks.

- **Stripe's Python library** (`Tests/Oracle/Stripe.lean`, a pure oracle). The request
  `Stripe.call` writes is compared with the one the library sends for the same payment: the
  method, the path, the bearer token, the idempotency key, the content type and the form's
  fields in order; Python's `parse_qsl` reads our body as the same fields. `Stripe.verified` is
  compared with `WebhookSignature.verify_header` on headers signed, signed with another secret,
  with several signatures, and edited.
- Known: the library reads a header's time with Python's `int`, which takes a sign, blanks,
  underscores and any number of digits. Ours takes 1 to 18 digits.
- **stripe-mock** (`Tests/Oracle/Service/Stripe.lean`, `oracles/stripe/run.sh`). It validates a
  request against Stripe's OpenAPI description of `POST /v1/payment_intents`. It takes each
  request the client writes: a payment, one with metadata, one of a customer's saved method.
  It refuses the same request with a field Stripe does not have, and without its currency.
  `Stripe.interpret` reads the PaymentIntent it answers with. The record is each request's
  fields and status, and `lake test` checks that the client still writes the fields taken.
- **The payment model has no recorded run.** stripe-mock answers from fixtures. It reads no
  idempotency key, so a repeat under a key gets another payment, and a card that succeeds is
  answered in `requires_payment_method`. The oracle checks both as known differences, and
  checks no run against the model.
- Owed, to Stripe's test mode, which needs the owner's key: a repeat under a key, a repeat that
  asks for something else, a `402`, the statuses after a confirmation, and a webhook's event as
  Stripe sends it. `Stripe.event?` reads an event by Stripe's documentation, and the fake
  (`Lanes/Services/Stripe/Testing.lean`) writes one the same way.
