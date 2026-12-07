# Gates versus claims

An audit of commit `d5193e7` (`main`). It changes no file outside `audits/`.

## Headline findings

- There are 1052 gates on 1051 distinct theorems. `docs/CLAIMS.md` names 602 of them after `proved:`.
- 123 gates are on theorems no claim names, but that a claimed theorem's proof uses. The claimed theorem's own gate already checks them.
- 326 gates are on facts no claim rests on. In a sample of 30, 14 read as real guarantees that deserve a `proved:` line and 16 as lemmas that need no gate.
- Every `proved:` name has a gate. `lake exe lanes lint` reports no findings.
- One theorem is gated twice: `Lanes.Model.Outside.after_invariant`, in `LanesTests/Axioms/Model.lean` (line 43) and `LanesTests/Axioms/Outside.lean` (line 11).
- Lint checks one direction only (claim → gate). Nothing checks gate → claim. That is why the two sets drifted apart.

## The three classes

- **(a) claimed**: a `proved:` line of `docs/CLAIMS.md` names the gated theorem.
- **(b) covered**: not named, but in the closure of a claimed theorem's proof. `#print axioms` on the claimed theorem walks the same closure, so a `sorry` or axiom in a (b) theorem already stops the claimed theorem's gate.
- **(c) neither**: no claimed theorem reaches it.

## Counts per gate file

| Gate file | Gates | (a) claimed | (b) covered | (c) neither |
| --- | ---: | ---: | ---: | ---: |
| `LanesTests/Axioms/Check.lean` | 59 | 45 | 4 | 10 |
| `LanesTests/Axioms/Data.lean` | 1 | 1 | 0 | 0 |
| `LanesTests/Axioms/Db.lean` | 135 | 132 | 3 | 0 |
| `LanesTests/Axioms/Lib.lean` | 175 | 60 | 26 | 89 |
| `LanesTests/Axioms/Model.lean` | 21 | 18 | 2 | 1 |
| `LanesTests/Axioms/Outside.lean` | 37 | 15 | 2 | 20 |
| `LanesTests/Axioms/Services.lean` | 155 | 80 | 23 | 52 |
| `LanesTests/Axioms/Testing.lean` | 7 | 7 | 0 | 0 |
| `LanesTests/Axioms/Tests.lean` | 2 | 0 | 0 | 2 |
| `LanesTests/Axioms/Web.lean` | 409 | 198 | 63 | 148 |
| `examples/chat/Proofs/Axioms.lean` | 6 | 6 | 0 | 0 |
| `examples/counter/Proofs/Axioms.lean` | 7 | 7 | 0 | 0 |
| `examples/payments/Proofs/Axioms.lean` | 22 | 22 | 0 | 0 |
| `examples/rookery/Proofs/Axioms.lean` | 15 | 11 | 0 | 4 |
| **Total** | **1051** | **602** | **123** | **326** |

- The duplicate gate is counted once, under `LanesTests/Axioms/Model.lean`.
- 1047 gated names are theorems and 4 are definitions.
- Of the 123 (b) gates, 67 are named directly in a claimed theorem's proof. The other 56 are reached through intermediate lemmas.
- Of the 326 (c) gates, 282 are named by no other declaration at all in the library, its gate files or the examples. They are leaves: stated, proved, and used by nothing.
- 42 (c) gates are used by another gated theorem that is itself (c).
- 171 (a) theorems are also used by another claimed theorem. They stay: a claim names them.

## How the classes were found

- Gates: every line `#guard_msgs in #print axioms X` before any `#exit` in `LanesTests/Axioms/*.lean` and `examples/*/Proofs/Axioms.lean`. The module is the `-- <module>` line above it.
- Claims: the backticked names after each `proved:` in `docs/CLAIMS.md`, cut where `extractProvedAfter` in `LanesCli/Lint.lean` cuts them (a sentence end or the next status word). This gives 602 distinct names on 160 lines.
- Use: a Lean script over the built environment, kept beside this file as `audits/gates-cover.lean.txt`. It imports every built module of `Lanes/` and the gate files with `importAll`, so theorem bodies are present. It ran once for the library and once for each example with the example's modules added.
- The closure of a claimed theorem starts at the constants its proof term names. It then follows the body and the type of every declaration outside `Init`, `Std` and `Lean`. This is the walk `#print axioms` does, less the core library.
- So "(b)" means: reached from a claimed theorem's *proof*. A gated theorem that a claimed theorem only mentions in its statement would not count; all but 4 gated names are theorems, so this case does not arise for them.

## (c): the sample of 30

The sample is every eleventh (c) gate in file and line order, starting at the sixth. Verdicts are my reading of the statement and its docstring. I did not search `docs/CLAIMS.md` for a sentence that already says the same thing under another theorem, except where noted.

| Theorem | Verdict | Why |
| --- | --- | --- |
| `Lanes.Check.search_deadlock_free` | guarantee | Soundness of the checker's deadlock check. `docs/CLAIMS.md` has no line on deadlocks. |
| `Lanes.Base32.encodeList_eq_encodeListTR` | lemma | A `@[csimp]` equation between a function and its tail-recursive form. |
| `Lanes.Json.getArr?_eq_ok` | lemma | Characterises one accessor. |
| `Lanes.fromJson?_toJson_string` | lemma | `LawfulJson` restated at `String`; one term. |
| `Lanes.Json.text_pretty` | guarantee | `pretty` writes an RFC 8259 text that means the value. |
| `Lanes.Metrics.sanitize_of_valid` | lemma | `sanitize` is the identity on valid names. |
| `Lanes.Channel.of_empty` | lemma | Unfolds one case of `Decrypted.of`. |
| `Lanes.RateLimit.credit_reserve_le` | guarantee | A bucket never holds more than `cap` after a reserve: a stated bound. |
| `Lanes.TimerQueue.WellFormed.push` | lemma | Invariant preservation for one operation. The guarantee is that `pop?` returns a minimum. |
| `Lanes.Idempotent.keys_nodup` | guarantee | No two effects of the modelled service share a key, in every run. |
| `Lanes.Effects.observe_routes` | lemma | Structural fact about one model step. |
| `Lanes.Postgres.Conn.start_queue` | lemma | The start state has an empty queue. |
| `Lanes.Postgres.Frame.read_more` | guarantee | The PostgreSQL reader buffers at most `message_max` bytes: a byte bound. |
| `Lanes.Postgres.SslMode.defaultForAll_disable` | guarantee | TLS is off by default only when every host is loopback: a security default. |
| `Lanes.S3.Imds.chain_container` | lemma | One case of the credential chain. |
| `Lanes.Redis.TlsMode.trustFor_require` | lemma | `rfl`. |
| `Lanes.Jose.verify_ok` | guarantee | An accepted token was signed by a listed key that fits its algorithm. |
| `Lanes.Html.nameChar_safe` | lemma | Supports the escaping theorems; not a claim alone. |
| `Lanes.Http.Request.param?_eq_lookup` | lemma | Restates an accessor as `lookup`. |
| `Lanes.Http.Conn.answer_ignored` | guarantee | A second answer to a request changes nothing: the connection-level half of "answers no request more often than it arrived". |
| `Lanes.Http.Conn.flushSwitch_switch` | guarantee | A connection is handed over only after every earlier response is written. |
| `Lanes.Http.Conn.wakeStream_bounded` | lemma | One step keeps `Bounded`. No claimed run theorem uses it, so it is either dead or the run theorem misses this step: worth a look. |
| `Lanes.Http.Hub.Mailboxes.remove_isolates` | guarantee | Removing one socket leaves every other socket's queue alone. |
| `Lanes.Http.Request.read_more` | guarantee | The HTTP reader buffers under `message_max` bytes of a request: a byte bound. |
| `Lanes.SigV4.canonicalHeaders_sorted` | lemma | A shape property of the canonical request; the oracle checks the signature. |
| `Lanes.Http.Response.read_append` | guarantee | A client answer read on an open connection is final. |
| `Lanes.MediaType.parse_format_eq` | guarantee | RFC 9110 case-insensitivity of media types. Small, but it is a protocol rule. |
| `Lanes.Http.Request.form_parseMultipart` | lemma | Relates two accessors. |
| `Lanes.Http.Route.under_link` | lemma | An API law of `Route.under`. |
| `Rookery.api_again` | guarantee | An example's idempotent replay returns the recorded answer and writes nothing. |

- Guarantees: 14 of 30. Lemmas: 16 of 30.
- The guarantees cluster in three kinds: byte and count bounds (`read_more`, `credit_reserve_le`), security defaults and checks (`defaultForAll_disable`, `verify_ok`), and "does nothing else" facts (`answer_ignored`, `remove_isolates`, `read_append`).
- The lemmas cluster in three kinds too: one-case unfoldings and `rfl` facts, accessor characterisations (`…_eq_lookup`, `…_eq_ok`), and single-step invariant preservation whose run theorem is the real claim.
- `Lanes.Http.Conn.wakeStream_bounded` is a step lemma that no claimed run theorem reaches. Either `Lanes.Http.Conn.run_buffer` is proved by another route, or the run it covers has no wake step. I did not resolve which.

## What removing (b) and lemma-like (c) would leave

- Remove all (b): 123 gates go. No check is lost. Each is inside the closure of a claimed theorem's gate.
- Remove lemma-like (c): at the sample's rate (16/30), about 174 of 326 gates go. The remaining 152 or so get a `proved:` line each, or join an existing line.
- What is left: about 754 gates, each named by a claim. That is 602 now and about 152 after the (c) guarantees are written up. The figure is an estimate from a sample of 30; the range is wide.
- What removing a lemma-like (c) gate gives up: a `sorry` in that lemma would no longer stop a build through a gate. Lint rule `no-sorry` still finds it by text, and `trusted-listed` still finds `axiom` and `native_decide`. An unused lemma with a hole proves nothing a user relies on.
- The stronger step for the 282 leaf (c) theorems that turn out to be lemmas is to delete the theorem, not only its gate ("Every line earns its place").

## The rule that would keep it that way

One rule, in lint rule `claims`, makes the check two-way:

- **Every gated name is named after a `proved:` in `docs/CLAIMS.md`.** A gate with no claim is a finding, as a claim with no gate is now.
- With it, (b) and (c) cannot come back: a new gate needs a sentence saying what it guarantees.
- An example's gates would be held to the same rule against `docs/CLAIMS.md`, which already names 46 of the examples' 50 gated theorems.
- The rule is text-only, like the rest of `lanes lint`. It needs no elaborator.
- `AGENTS.md` would change one sentence: "Add new gates to `LanesTests/Axioms/<Area>.lean`" gains "for theorems a `proved:` line names, and no others".
- A baseline file in the manner of `LanesCli/seams-baseline.txt` could hold the 449 names of today, with `--fix` only removing, so the rule can land before the cleanup.

## `proved:` names with no gate

None. My extraction finds 602 distinct names and each has a gate. `lake exe lanes lint` agrees: "552 files, no findings".

## What I verified and what I inferred

Verified:

- The gate and claim counts, by script over the files at this commit.
- Classes (a), (b) and (c), by the Lean script over a full build of the library, the gate files and the four examples (`lake build` in each). Every gated name was found in an environment with its body.
- That lint passes at this commit.
- The statements of the 30 sampled theorems, read in their source files.

Inferred:

- The verdicts on the sample are judgement.
- The "about 174" and "about 152" figures extrapolate 30 verdicts to 326 gates.
- That a (b) gate adds no check assumes `#print axioms` on the claimed theorem reaches it. The script follows the same edges (proof terms, bodies and types), but it is my script, not Lean's `collectAxioms`.

Not done:

- I did not check each (c) guarantee against the prose of `docs/CLAIMS.md` for a claim that says it in words without naming it.
- The script skips modules that define `main` and the SQLite modules outside the default build, as `scripts/visibility/uses.sh` does for `main`. No gated name was missing.

## (c): the full list, by module

"Used by" counts declarations whose body names the theorem; 0 means a leaf. † marks a theorem used by another gated (c) theorem.


### `LanesTests/Axioms/Check.lean` (10)

**`Lanes.Check.SearchSound`** (8)

- `Lanes.Check.search_deadlock` — used by 0
- `Lanes.Check.search_witness` † — used by 1
- `Lanes.Check.search_states_le` — used by 0
- `Lanes.Check.search_witness_spec` — used by 0
- `Lanes.Check.search_unreached` † — used by 1
- `Lanes.Check.search_deadlock_free` — used by 0
- `Lanes.Check.search_reached` — used by 0
- `Lanes.Check.search_unreached_exists` — used by 0

**`Lanes.Check.DstSound`** (2)

- `Lanes.Check.dstWithRole_reached_spec` — used by 0
- `Lanes.Check.dstWithPolicy_reached_spec` — used by 0


### `LanesTests/Axioms/Lib.lean` (89)

**`Lanes.Lib.Encoding.DerSound`** (2)

- `Lanes.Der.octets?_eq_some_iff` — used by 0
- `Lanes.Der.sequence?_eq_some_iff` — used by 0

**`Lanes.Lib.Crypto.PublicKey`** (2)

- `Lanes.Bytes.size_ofNat` — used by 0
- `Lanes.Rsa.powMod_eq` — used by 0

**`Lanes.Lib.Encoding.Base32`** (4)

- `Lanes.Base32.decode_encode` — used by 0
- `Lanes.Base32.length_encode` — used by 0
- `Lanes.Base32.encodeList_eq_encodeListTR` — used by 0
- `Lanes.Base32.decodeList_eq_decodeListTR` — used by 0

**`Lanes.Lib.Encoding.Base64`** (5)

- `Lanes.Base64.length_encode` † — used by 1
- `Lanes.Base64.encodeList_eq_encodeListTR` — used by 0
- `Lanes.Base64.decodeList_eq_decodeListTR` — used by 0
- `Lanes.Base64.decode_eq_none_of_not_allowed` — used by 0
- `Lanes.Base64.decode_eq_none_of_length` — used by 0

**`Lanes.Lib.Encoding.Json.BasicSound`** (9)

- `Lanes.Json.isNull_iff` — used by 0
- `Lanes.Json.getBool?_eq_ok` — used by 0
- `Lanes.Json.getStr?_eq_ok` — used by 0
- `Lanes.Json.getNum?_eq_ok` — used by 0
- `Lanes.Json.getArr?_eq_ok` — used by 0
- `Lanes.Json.getObj?_eq_ok` — used by 0
- `Lanes.Json.getInt?_eq_ok` — used by 0
- `Lanes.Json.getNat?_eq_ok` — used by 0
- `Lanes.Json.getArrVal?_eq_ok` — used by 0

**`Lanes.Lib.Encoding.Json.Classes`** (15)

- `Lanes.fromJson?_toJson_json` — used by 0
- `Lanes.fromJson?_toJson_jsonNumber` — used by 0
- `Lanes.fromJson?_toJson_unit` — used by 0
- `Lanes.fromJson?_toJson_bool` — used by 0
- `Lanes.fromJson?_toJson_nat` — used by 0
- `Lanes.fromJson?_toJson_int` — used by 0
- `Lanes.fromJson?_toJson_string` — used by 0
- `Lanes.fromJson?_toJson_fin` — used by 0
- `Lanes.fromJson?_toJson_array` — used by 0
- `Lanes.fromJson?_toJson_list` — used by 0
- `Lanes.fromJson?_toJson_prod` — used by 0
- `Lanes.fromJson?_toJson_none` — used by 0
- `Lanes.fromJson?_toJson_int64` — used by 0
- `Lanes.fromJson?_toJson_subtype` — used by 0
- `Lanes.fromJson?_toJson_option` — used by 0

**`Lanes.Lib.Encoding.Json.ParserSound`** (1)

- `Lanes.Json.parse_pretty` — used by 0

**`Lanes.Lib.Encoding.Json.PrinterSound`** (4)

- `Lanes.Json.text_compress` — used by 0
- `Lanes.Json.text_pretty` — used by 0
- `Lanes.Json.fromUTF8?_compress` — used by 0
- `Lanes.Json.fromUTF8?_pretty` — used by 0

**`Lanes.Lib.Metrics`** (9)

- `Lanes.Metrics.Histogram.observeAll_eq` † — used by 1
- `Lanes.Metrics.Histogram.buckets_pairwise` — used by 0
- `Lanes.Metrics.Histogram.buckets_getLast` — used by 0
- `Lanes.Metrics.readLabelValue_escapeLabel` — used by 0
- `Lanes.Metrics.readHelp_escapeHelp` — used by 0
- `Lanes.Metrics.newline_not_mem_escapeLabel` — used by 0
- `Lanes.Metrics.newline_not_mem_escapeHelp` — used by 0
- `Lanes.Metrics.valid_sanitize` — used by 0
- `Lanes.Metrics.sanitize_of_valid` — used by 0

**`Lanes.Lib.Net.Ip`** (12)

- `Lanes.Ip.longestZeroRun_none` — used by 0
- `Lanes.Ip.Prefix.contains_iff` — used by 0
- `Lanes.Ip.isLoopback_v4` — used by 0
- `Lanes.Ip.isLoopback_v6` — used by 0
- `Lanes.Net.Address.preferred_spec` — used by 0
- `Lanes.Net.Address.preferred_isSome` — used by 0
- `Lanes.Ip.Prefix.masked_masked` — used by 0
- `Lanes.Ip.Prefix.contains_masked` — used by 0
- `Lanes.Ip.Addr.ofBytes?_toBytes` — used by 0
- `Lanes.Ip.Addr.toBytes_ofBytes?` — used by 0
- `Lanes.Ip.Addr.ofStd_toStd` — used by 0
- `Lanes.Ip.Addr.toStd_ofStd` — used by 0

**`Lanes.Lib.Net.ChannelSound`** (3)

- `Lanes.Channel.next_give` — used by 0
- `Lanes.Channel.next_failed` — used by 0
- `Lanes.Channel.of_empty` — used by 0

**`Lanes.Lib.Net.UrlSound`** (7)

- `Lanes.Url.dotFree_removeDots` † — used by 2
- `Lanes.Url.removeDots_of_dotFree` † — used by 2
- `Lanes.Url.removeDots_removeDots` † — used by 1
- `Lanes.Url.resolve_of_scheme` † — used by 1
- `Lanes.Url.resolve_of_absolute` — used by 0
- `Lanes.Url.dotFree_resolve` — used by 0
- `Lanes.Url.normalize_normalize` — used by 0

**`Lanes.Lib.Pool`** (2)

- `Lanes.Pool.run_out` † — used by 1
- `Lanes.Pool.never_again` — used by 0

**`Lanes.Lib.RateLimit`** (4)

- `Lanes.RateLimit.credit_allow_le` † — used by 1
- `Lanes.RateLimit.credit_reserve_le` — used by 0
- `Lanes.RateLimit.credit_allowAll_le` — used by 0
- `Lanes.RateLimit.allow_after_reserve` — used by 0

**`Lanes.Lib.RateLimit.Table`** (1)

- `Lanes.RateLimit.Table.allowed_le` — used by 0

**`Lanes.Lib.Time.Civil`** (2)

- `Lanes.Civil.ofDays_toDays` † — used by 1
- `Lanes.Civil.ofUnix_toUnix` — used by 0

**`Lanes.Lib.TimerQueue`** (7)

- `Lanes.TimerQueue.WellFormed.empty` † — used by 1
- `Lanes.TimerQueue.WellFormed.push` — used by 0
- `Lanes.TimerQueue.perm_push` — used by 0
- `Lanes.TimerQueue.WellFormed.pop?` † — used by 1
- `Lanes.TimerQueue.perm_pop?` † — used by 1
- `Lanes.TimerQueue.pop?_min` † — used by 1
- `Lanes.TimerQueue.popDue_spec` — used by 0


### `LanesTests/Axioms/Model.lean` (1)

**`Lanes.Model.Outside`** (1)

- `Lanes.Model.Outside.after_both_iff` — used by 1


### `LanesTests/Axioms/Outside.lean` (20)

**`Lanes.Outside.Basic`** (2)

- `Lanes.Outside.after_both` — used by 0
- `Lanes.Model.Outside.run_induction` — used by 0

**`Lanes.Outside.Rpc`** (2)

- `Lanes.Rpc.allow_answer` † — used by 1
- `Lanes.Rpc.outside_read` — used by 0

**`Lanes.Outside.Idempotent`** (2)

- `Lanes.Idempotent.keys_nodup` — used by 0
- `Lanes.Idempotent.answer_repeat` — used by 0

**`Lanes.Outside.ObjectStore`** (1)

- `Lanes.ObjectStore.held_sent` — used by 0

**`Lanes.Outside.Effects.Basic`** (9)

- `Lanes.Effects.at_most_once` — used by 0
- `Lanes.Effects.Lifecycle.reaches_terminal` † — used by 2
- `Lanes.Effects.sound_after` — used by 0
- `Lanes.Effects.Sound.allow` † — used by 1
- `Lanes.Effects.Sound.observe` — used by 0
- `Lanes.Effects.Sound.shows_reply` — used by 0
- `Lanes.Effects.Sound.shows_report` — used by 0
- `Lanes.Effects.allow_requests` — used by 0
- `Lanes.Effects.observe_routes` — used by 0

**`Lanes.Outside.Clock`** (3)

- `Lanes.Clock.outside_ge` — used by 0
- `Lanes.Clock.wall_latest_le` † — used by 1
- `Lanes.Clock.wall_back_le` — used by 0

**`Lanes.Outside.Cache`** (1)

- `Lanes.Cache.fill_unleased` — used by 0


### `LanesTests/Axioms/Services.lean` (52)

**`Lanes.Services.Postgres.Bytes`** (1)

- `Lanes.Postgres.inverse_byte` — used by 0

**`Lanes.Services.Postgres.ConnSound`** (15)

- `Lanes.Postgres.Conn.step_committed` — used by 0
- `Lanes.Postgres.Conn.step_query` — used by 0
- `Lanes.Postgres.Conn.valid_decode` — used by 0
- `Lanes.Postgres.Conn.encode_wire` — used by 0
- `Lanes.Postgres.Conn.run_queue` — used by 0
- `Lanes.Postgres.Conn.start_queue` — used by 0
- `Lanes.Postgres.Conn.step_buffer` — used by 0
- `Lanes.Postgres.Conn.onMessage_sasl_authOk` — used by 0
- `Lanes.Postgres.Conn.onMessage_opened` — used by 0
- `Lanes.Postgres.Conn.step_refusedTls` — used by 0
- `Lanes.Postgres.Conn.step_startTls` — used by 0
- `Lanes.Postgres.Conn.step_secured` — used by 0
- `Lanes.Postgres.Conn.choose_endPoint` † — used by 1
- `Lanes.Postgres.Conn.run_bound` — used by 0
- `Lanes.Postgres.Conn.onMessage_binds` — used by 0

**`Lanes.Services.Postgres.Settings`** (9)

- `Lanes.Postgres.Client.Config.sslmode_default` — used by 0
- `Lanes.Postgres.SslMode.defaultFor_loopback` — used by 0
- `Lanes.Postgres.Address.name_remote` — used by 0
- `Lanes.Postgres.SslMode.defaultForAll_disable` — used by 0
- `Lanes.Postgres.SslMode.defaultForAll_single` — used by 0
- `Lanes.Postgres.TargetSessionAttrs.accepts_readWrite` — used by 0
- `Lanes.Postgres.TargetSessionAttrs.accepts_primary` — used by 0
- `Lanes.Postgres.TargetSessionAttrs.passes_last` — used by 0
- `Lanes.Postgres.PassFile.ownerOnly_bits` — used by 0

**`Lanes.Services.Postgres.MessageSound`** (2)

- `Lanes.Postgres.Frame.read_more` — used by 0
- `Lanes.Postgres.Frame.read_done` † — used by 1

**`Lanes.Services.Postgres.Probe`** (2)

- `Lanes.Postgres.Listen.Probe.wake_ask` — used by 0
- `Lanes.Postgres.Listen.Probe.wake_sleep` — used by 0

**`Lanes.Services.Postgres.Scram`** (5)

- `Lanes.Postgres.Scram.respond_nonce` — used by 0
- `Lanes.Postgres.Scram.respond_iterations` — used by 0
- `Lanes.Postgres.Scram.respond_binds` † — used by 1
- `Lanes.Postgres.Scram.Binding.data_endPoint` — used by 0
- `Lanes.Postgres.Scram.saslPrep_ascii` — used by 0

**`Lanes.Services.Postgres.Sql`** (2)

- `Lanes.Postgres.Sql.decode_param` † — used by 1
- `Lanes.Postgres.Sql.decodeRow_param` — used by 0

**`Lanes.Services.S3.Basic`** (1)

- `Lanes.S3.expiryWithin_none` — used by 0

**`Lanes.Services.S3.Imds`** (4)

- `Lanes.S3.Imds.containerSource?_container` † — used by 1
- `Lanes.S3.Imds.chain_keys` — used by 0
- `Lanes.S3.Imds.chain_container` — used by 0
- `Lanes.S3.Imds.chain_instance` — used by 0

**`Lanes.Services.S3.MultipartModel`** (1)

- `Lanes.Multipart.completed_sent` — used by 0

**`Lanes.Services.S3.Refresh`** (5)

- `Lanes.S3.Refresh.backoff_le` — used by 0
- `Lanes.S3.Refresh.retry_within` — used by 0
- `Lanes.S3.Refresh.accept_due` † — used by 1
- `Lanes.S3.Refresh.refresh_in_time` — used by 0
- `Lanes.S3.Refresh.currentHeld_creds` — used by 0

**`Lanes.Services.Redis.Tls`** (5)

- `Lanes.Redis.TlsMode.trustFor_default_loopback` — used by 0
- `Lanes.Redis.TlsMode.trustFor_default_remote` — used by 0
- `Lanes.Redis.TlsMode.trustFor_default_none` — used by 0
- `Lanes.Redis.TlsMode.trustFor_require` — used by 0
- `Lanes.Redis.TlsMode.trustFor_disable` — used by 0


### `LanesTests/Axioms/Tests.lean` (2)

**`LanesTests.Migration`** (1)

- `LanesTests.Migration.addStars_keeps` — used by 0

**`LanesTests.Oracle.Url`** (1)

- `LanesTests.Oracle.Url.resolve_examples` — used by 0


### `LanesTests/Axioms/Web.lean` (148)

**`Lanes.Web.Auth.IdToken`** (7)

- `Lanes.OAuth.IdToken.Accepted.issuer` — used by 0
- `Lanes.OAuth.IdToken.Accepted.audience` — used by 0
- `Lanes.OAuth.IdToken.Accepted.authorizedParty` — used by 0
- `Lanes.OAuth.IdToken.Accepted.nonce` — used by 0
- `Lanes.OAuth.IdToken.Accepted.started` — used by 0
- `Lanes.OAuth.IdToken.Accepted.unexpired` — used by 0
- `Lanes.OAuth.DisplayName.length_le` — used by 0

**`Lanes.Web.Auth.Jose`** (1)

- `Lanes.Jose.verify_ok` — used by 0

**`Lanes.Web.Auth.Login`** (1)

- `Lanes.Auth.Attempts.locked_stays` — used by 0

**`Lanes.Web.Auth.OAuth`** (2)

- `Lanes.OAuth.Used.length_claim` — used by 0
- `Lanes.OAuth.Identity.under_cons` — used by 0

**`Lanes.Web.Auth.Password`** (4)

- `Lanes.Auth.Phc.parse?_encode` † — used by 1
- `Lanes.Auth.Stored.read?_text` — used by 0
- `Lanes.Auth.Password.verify_hash` — used by 0
- `Lanes.Auth.Password.verify_phc` — used by 0

**`Lanes.Web.Auth.Token`** (1)

- `Lanes.Auth.verify_rotate` — used by 0

**`Lanes.Web.Html.Basic`** (1)

- `Lanes.Html.escape_safe` — used by 0

**`Lanes.Web.Html.SanitizeSound`** (1)

- `Lanes.Html.lex_sanitize` — used by 0

**`Lanes.Web.Html.BasicSound`** (4)

- `Lanes.Html.nameChar_safe` — used by 0
- `Lanes.Html.render_void` — used by 0
- `Lanes.Html.safeUrl_eq` † — used by 1
- `Lanes.Html.safeUrl_scheme` — used by 0

**`Lanes.Web.Html.HtmxSound`** (5)

- `Lanes.Hx.methodAttr_inj` † — used by 1
- `Lanes.Hx.request_match?` — used by 0
- `Lanes.Hx.mem_eventName` † — used by 1
- `Lanes.Hx.eventName_plain` † — used by 1
- `Lanes.Hx.render_plain` — used by 0

**`Lanes.Web.Http.AcceptSound`** (1)

- `Lanes.Http.Acceptor.settle_taken` — used by 0

**`Lanes.Web.Http.GateSound`** (1)

- `Lanes.Http.Gate.Pending.holds_empty` — used by 0

**`Lanes.Web.Http.Basic`** (6)

- `Lanes.Http.Request.param?_eq_lookup` — used by 0
- `Lanes.Http.Request.header?_eq_lookup` — used by 0
- `Lanes.Http.Request.field?_eq_lookup` — used by 0
- `Lanes.Http.Request.form_encodeForm` — used by 0
- `Lanes.Http.Request.form_parseMultipart` — used by 0
- `Lanes.Http.Request.file?_parseMultipart` — used by 0

**`Lanes.Web.Http.ConnSound`** (31)

- `Lanes.Http.Conn.wantsInput_room` — used by 0
- `Lanes.Http.Conn.wantsInput_watching` — used by 0
- `Lanes.Http.Conn.run_submits` — used by 0
- `Lanes.Http.Conn.step_closed` — used by 0
- `Lanes.Http.Conn.step_notReading` — used by 0
- `Lanes.Http.Conn.step_reading` — used by 0
- `Lanes.Http.Conn.step_tick` — used by 0
- `Lanes.Http.Conn.answer_ignored` — used by 0
- `Lanes.Http.Conn.answer_waiting` — used by 0
- `Lanes.Http.Conn.sendable_writable` † — used by 1
- `Lanes.Http.Conn.read_encode` — used by 0
- `Lanes.Http.Conn.sendable_date` — used by 0
- `Lanes.Http.Conn.step_refused` — used by 0
- `Lanes.Http.Conn.take_refused` — used by 0
- `Lanes.Http.Conn.expire_refused` — used by 0
- `Lanes.Http.Conn.respond_opens` — used by 0
- `Lanes.Http.Conn.respond_ignored` — used by 0
- `Lanes.Http.Conn.respond_upgrading` — used by 0
- `Lanes.Http.Conn.flushSwitch_switch` — used by 0
- `Lanes.Http.Conn.pulled_part` — used by 0
- `Lanes.Http.Conn.pulled_ignored` — used by 0
- `Lanes.Http.Conn.pulled_large` — used by 0
- `Lanes.Http.Conn.flushStream_ended` † — used by 2
- `Lanes.Http.Conn.step_ended_events` — used by 0
- `Lanes.Http.Conn.step_ending` — used by 0
- `Lanes.Http.Conn.step_stop_ending` — used by 0
- `Lanes.Http.Conn.step_responded_ending_events` — used by 0
- `Lanes.Http.Conn.step_responded_ending_bytes` — used by 0
- `Lanes.Http.Conn.gather_length` — used by 0
- `Lanes.Http.Conn.wakeStream_bounded` — used by 0
- `Lanes.Http.Conn.wakeStream_remembers` — used by 0

**`Lanes.Web.Http.CookieSound`** (1)

- `Lanes.Http.Request.bodyWithin_iff` — used by 0

**`Lanes.Web.Http.HubSound`** (9)

- `Lanes.Http.Hub.State.Within.empty` — used by 0
- `Lanes.Http.Hub.State.Consistent.empty` — used by 0
- `Lanes.Http.Hub.State.subscribe_mem` — used by 0
- `Lanes.Http.Hub.State.leave_not_mem` — used by 0
- `Lanes.Http.Hub.State.leave_other` — used by 0
- `Lanes.Http.Hub.Mailboxes.Bounded.empty` — used by 0
- `Lanes.Http.Hub.Mailboxes.push_bounded` — used by 0
- `Lanes.Http.Hub.Mailboxes.push_isolates` — used by 0
- `Lanes.Http.Hub.Mailboxes.remove_isolates` — used by 0

**`Lanes.Web.Http.Ops`** (6)

- `Lanes.Http.Ops.route?_default` — used by 0
- `Lanes.Http.Ops.route?_some` — used by 0
- `Lanes.Http.Ops.lookup_bumpKey` — used by 0
- `Lanes.Http.Ops.RequestId.accept?_eq_some` † — used by 1
- `Lanes.Http.Ops.RequestId.accept?_ofBytes` — used by 0
- `Lanes.Http.Ops.RequestId.header_tag` — used by 0

**`Lanes.Web.Http.OpsSound`** (2)

- `Lanes.Http.Ops.Refused.parse_line` — used by 0
- `Lanes.Http.Ops.Refused.oneLine` — used by 0

**`Lanes.Web.Http.ReadRequestSound`** (4)

- `Lanes.Http.Request.read_extract` † — used by 2
- `Lanes.Http.Request.read_append` — used by 0
- `Lanes.Http.Request.read_more` — used by 0
- `Lanes.Http.Request.read_wire_extract` — used by 0

**`Lanes.Web.Http.RouteSound`** (5)

- `Lanes.Http.Slug.ofString?_text` † — used by 1
- `Lanes.Http.Slug.ofString?_eq_some` — used by 0
- `Lanes.Http.dispatch_eq_none` — used by 0
- `Lanes.Http.RoutePath.link_target` † — used by 1
- `Lanes.Http.TypedRoute.match?_target` — used by 0

**`Lanes.Web.Http.SseSound`** (2)

- `Lanes.Http.Sse.parse_written` — used by 0
- `Lanes.Http.Sse.Event.ofResponse_valid` — used by 0

**`Lanes.Web.Http.SigV4Sound`** (7)

- `Lanes.SigV4.encode_chunks` — used by 0
- `Lanes.SigV4.decodePath_canonicalPath` — used by 0
- `Lanes.SigV4.sortQuery_sorted` † — used by 1
- `Lanes.SigV4.canonicalQuery_sortQuery` — used by 0
- `Lanes.SigV4.canonicalHeaders_sorted` — used by 0
- `Lanes.SigV4.mem_canonicalHeaders` † — used by 1
- `Lanes.SigV4.canonicalHeaders_lower` — used by 0

**`Lanes.Web.Http.Waiting`** (3)

- `Lanes.Http.Waiting.exec_waiting` — used by 0
- `Lanes.Http.Waiting.exec_answered` — used by 0
- `Lanes.Http.Waiting.exec_drain` — used by 0

**`Lanes.Web.Http.Wire`** (3)

- `Lanes.Http.Response.read_ended` — used by 0
- `Lanes.Http.Request.headOnly_plain` — used by 0
- `Lanes.Http.Response.readHead_ended` — used by 0

**`Lanes.Web.Http.WireSound`** (8)

- `Lanes.Http.Response.read_more` — used by 0
- `Lanes.Http.Response.read_some` † — used by 1
- `Lanes.Http.Response.read_append` — used by 0
- `Lanes.Http.Response.read_wire_extract` — used by 0
- `Lanes.Http.Response.read_wireChunked_extract` — used by 0
- `Lanes.Http.Response.read_wireAfter_extract` † — used by 1
- `Lanes.Http.Response.read_wireToEnd` — used by 0
- `Lanes.Http.Response.read_wireToEnd_open` — used by 0

**`Lanes.Web.Http.MultipartSound`** (5)

- `Lanes.Multipart.parse_write` — used by 0
- `Lanes.Multipart.length_le_of_parse` — used by 0
- `Lanes.Multipart.headers_le_of_parse` — used by 0
- `Lanes.Multipart.name?_field` — used by 0
- `Lanes.Multipart.filename?_file` — used by 0

**`Lanes.Web.Http.MediaTypeSound`** (2)

- `Lanes.MediaType.parse_format_eq` — used by 0
- `Lanes.MediaType.parse_print` — used by 0

**`Lanes.Web.Http.Shutdown`** (1)

- `Lanes.Http.Shutdown.step_signal` — used by 0

**`Lanes.Web.Http.StreamingSound`** (7)

- `Lanes.Http.Streaming.Heads.mem_enter` — used by 0
- `Lanes.Http.Streaming.ask_begin` — used by 0
- `Lanes.Http.Streaming.ask_submit` — used by 0
- `Lanes.Http.Streaming.event_pull` — used by 0
- `Lanes.Http.Streaming.event_piece` — used by 0
- `Lanes.Http.Streaming.event_head` — used by 0
- `Lanes.Http.Streaming.event_whole` — used by 0

**`Lanes.Web.Http.RouterSound`** (3)

- `Lanes.WebSocket.Session.push_close` — used by 0
- `Lanes.Http.Effect.RouteEff.bind_pure` — used by 0
- `Lanes.Http.Effect.RouteEff.bind_assoc` — used by 0

**`Lanes.Web.Http.TrustedProxy`** (3)

- `Lanes.Http.TrustedProxyConfig.resolveClient_untrusted_ignores_xff` — used by 0
- `Lanes.Http.TrustedProxyConfig.resolveClient_none_peer_ignores_xff` — used by 0
- `Lanes.Http.TrustedProxyConfig.resolveClient_empty_trusted_ignores_xff` — used by 0

**`Lanes.Web.Http.Negotiate`** (3)

- `Lanes.Http.prefersJson_no_accept` — used by 0
- `Lanes.Http.formatError_json_accept` — used by 0
- `Lanes.Http.formatError_text_default` — used by 0

**`Lanes.Web.Http.Route`** (5)

- `Lanes.Http.Path.parseInt64?_printInt64` — used by 1
- `Lanes.Http.Path.printInt64_of_parseInt64?` — used by 0
- `Lanes.Http.RoutePath.match?_link` † — used by 1
- `Lanes.Http.Route.under_link` — used by 0
- `Lanes.Http.TypedRoute.match?_link` † — used by 1

**`Lanes.Web.Http.Static`** (3)

- `Lanes.Http.Static.respond_not_modified_since` — used by 0
- `Lanes.Http.Static.respond_partial_content` — used by 0
- `Lanes.Http.Static.respond_range_not_satisfiable` — used by 0


### `examples/rookery/Proofs/Axioms.lean` (4)

**`Proofs.Domain`** (4)

- `Rookery.postsForeignKey_always` — used by 0
- `Rookery.followsForeignKey_always` — used by 0
- `Rookery.api_again` — used by 0
- `Rookery.api_reused` — used by 0

## (b): the list, with one claimed theorem that reaches each

The number is the distance: 1 means the claimed theorem's proof names it directly.


### `LanesTests/Axioms/Check.lean` (4)

- `Lanes.Check.fingerprint_deadlock` ← `Lanes.Check.fingerprint_ok_spec` (2)
- `Lanes.Check.fingerprint_witness` ← `Lanes.Check.fingerprint_ok_spec` (2)
- `Lanes.Check.fingerprint_fingerprinted` ← `Lanes.Check.fingerprint_ok_spec` (1)
- `Lanes.Check.Service.Tasks.invariant_all` ← `Lanes.Db.Lease.calls_claimed` (1), and 4 more

### `LanesTests/Axioms/Db.lean` (3)

- `Lanes.Db.Columns.toRow_of_ofRow` ← `Shop.first_keeps` (4), and 35 more
- `Lanes.Db.Columns.table` ← `Chat.preserves` (2), and 35 more
- `Lanes.Db.Lease.Proof.tasks` ← `Lanes.Db.Lease.calls_claimed` (1), and 6 more

### `LanesTests/Axioms/Lib.lean` (26)

- `Lanes.Bytes.unhex?_hex` ← `Lanes.Auth.checkForm_other` (2), and 1 more
- `Lanes.Base64.decode_encode` ← `Lanes.Postgres.Live.cell?_cell` (1), and 8 more
- `Lanes.Base64.allowed_of_mem_encode` ← `Lanes.Postgres.Live.change?_change` (2), and 3 more
- `Lanes.Digits.ofChars?_toChars` ← `Lanes.Auth.boxAd_inj` (2), and 13 more
- `Lanes.Digits.ofChars?_fixed` ← `Lanes.TimeFormat.parseHttpDate_print` (2), and 2 more
- `Lanes.Digits.head_toChars` ← `Lanes.Auth.unbox?_box_expired` (2), and 11 more
- `Lanes.Digits.join_split` ← `Lanes.Ip.parse_print` (2), and 7 more
- `Lanes.Json.getObjVal?_eq_ok` ← `Lanes.Json.Codec.object` (4), and 19 more
- `Lanes.Json.getObjVal?_mkObj` ← `Lanes.Json.Codec.object` (3), and 19 more
- `Lanes.fromJson?_toJson_some` ← `Rookery.router_enforces_csrf` (6), and 2 more
- `Lanes.Json.Fields.readObject_object` ← `Lanes.Json.Codec.object` (1), and 18 more
- `Lanes.Json.Parser.rest_next` ← `Lanes.Json.parse_compress` (4), and 12 more
- `Lanes.Json.Parser.rest_eq_nil` ← `Lanes.Json.parse_compress` (2), and 12 more
- `Lanes.Json.parse_complete` ← `Lanes.Json.parse_compress` (1), and 12 more
- `Lanes.Json.parse_sound` ← `Lanes.Json.parse_iff` (1)
- `Lanes.Json.number_toString` ← `Lanes.Json.parse_compress` (3), and 11 more
- `Lanes.Json.ofScientific_mantissa` ← `Lanes.Json.parse_compress` (5), and 11 more
- `Lanes.Json.compress_printable` ← `Lanes.Log.render_oneLine` (2), and 1 more
- `Lanes.Log.render_printable` ← `Lanes.Log.render_oneLine` (1), and 1 more
- `Lanes.Log.parse_render` ← `Lanes.Http.Ops.Access.parse_line` (1)
- `Lanes.Ip.longestZeroRun_some` ← `Lanes.Ip.parse_print` (3), and 2 more
- `Lanes.Http.percentDecode_percentEncode` ← `Lanes.Http.parseForm_encodeForm` (1), and 2 more
- `Lanes.Http.percentEncode_plain` ← `Lanes.Http.parseForm_encodeForm` (1)
- `Lanes.Url.parse_print_of_valid` ← `Lanes.Url.parse_print` (1)
- `Lanes.Civil.toDays_ofDays` ← `Lanes.S3.Post.admitted_bounded` (3)
- `Lanes.Civil.toUnix_ofUnix` ← `Lanes.S3.Post.admitted_bounded` (2)

### `LanesTests/Axioms/Model.lean` (2)

- `Lanes.Model.Process.model_tr_of_next` ← `Lanes.Model.Process.model_refines_spec` (1)
- `Lanes.Model.Outside.after_invariant` ← `Lanes.Cache.read_sent` (3), and 6 more

### `LanesTests/Axioms/Outside.lean` (2)

- `Lanes.Rpc.server_invariant` ← `Lanes.Cache.read_sent` (1), and 6 more
- `Lanes.Idempotent.Holds.at_most_once` ← `Lanes.Idempotent.at_most_once` (1), and 1 more

### `LanesTests/Axioms/Services.lean` (23)

- `Lanes.Postgres.inverse_u16` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.inverse_u32` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.inverse_str` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.inverse_value` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.take_append` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.untilNul_append` ← `Lanes.Postgres.Frontend.decode_encode` (2), and 1 more
- `Lanes.Postgres.many_append` ← `Lanes.Postgres.Backend.read_encode` (2), and 1 more
- `Lanes.Postgres.inverse_list16` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.getTerminated_append` ← `Lanes.Postgres.Frontend.decode_encode` (2), and 1 more
- `Lanes.Postgres.whole_append` ← `Lanes.Postgres.Frontend.decode_encode` (1), and 1 more
- `Lanes.Postgres.Conn.step_fifo` ← `Lanes.Postgres.Conn.run_fifo` (1)
- `Lanes.Postgres.Conn.step_closed` ← `Lanes.Postgres.Conn.tls_first` (3)
- `Lanes.Postgres.Conn.run_beforeTls` ← `Lanes.Postgres.Conn.tls_first` (1)
- `Lanes.Postgres.Conn.step_beforeTls` ← `Lanes.Postgres.Conn.tls_first` (2)
- `Lanes.Postgres.Backend.decodeBody_body` ← `Lanes.Postgres.Backend.read_encode` (1)
- `Lanes.Postgres.Frontend.encode_eq_wire` ← `Lanes.Postgres.Frontend.decode_encode` (1)
- `Lanes.Postgres.Backend.decode_eq_decodeBody` ← `Lanes.Postgres.Backend.read_encode` (1)
- `Lanes.Postgres.Conn.touchPrepared_length` ← `Lanes.Postgres.Conn.run_prepared` (3)
- `Lanes.Postgres.Conn.touchPrepared_mem` ← `Lanes.Postgres.Conn.step_grows` (2), and 1 more
- `Lanes.Multipart.read_listed` ← `Lanes.Multipart.read_rejected` (1), and 2 more
- `Lanes.S3.Post.form_policy` ← `Lanes.S3.Post.admitted_bounded` (1)
- `Lanes.S3.Post.decode?_encode` ← `Lanes.S3.Post.admitted_bounded` (2)
- `Lanes.S3.Post.expiration_parse` ← `Lanes.S3.Post.admitted_bounded` (1)

### `LanesTests/Axioms/Web.lean` (63)

- `Lanes.OAuth.IdToken.check_ok_iff` ← `Lanes.OAuth.Callback.accepted` (2), and 2 more
- `Lanes.OAuth.IdToken.accept_ok_iff` ← `Lanes.OAuth.Callback.accepted` (1), and 2 more
- `Lanes.Jose.Alg.parse?_eq_some` ← `Lanes.OAuth.IdToken.verify_accepted` (3)
- `Lanes.Jose.readHeader_alg` ← `Lanes.OAuth.IdToken.verify_accepted` (2)
- `Lanes.Jose.Compact.read_alg` ← `Lanes.OAuth.IdToken.verify_accepted` (1)
- `Lanes.Jose.Compact.verify_ok` ← `Lanes.OAuth.IdToken.verify_accepted` (1)
- `Lanes.Auth.Attempts.bounded_fail` ← `Lanes.Auth.Rows.Failures.failRow_bounded` (1), and 6 more
- `Lanes.Auth.Attempts.bounded_succeed` ← `Lanes.Auth.Rows.Failures.succeedRow_bounded` (1), and 5 more
- `Lanes.Auth.Attempts.fail_repeat` ← `Lanes.Auth.Attempts.locked_unlock_repeat` (1)
- `Lanes.OAuth.same_iff` ← `Lanes.OAuth.check_ok` (1), and 3 more
- `Lanes.OAuth.Used.claim_ok` ← `Lanes.OAuth.Callback.accepted` (1)
- `Lanes.OAuth.Used.claim_holds` ← `Lanes.OAuth.Used.accepted_once` (5)
- `Lanes.OAuth.Used.claim_ok_holds` ← `Lanes.OAuth.Used.accepted_once` (3)
- `Lanes.OAuth.Used.accepted_later` ← `Lanes.OAuth.Used.accepted_once` (1)
- `Lanes.OAuth.Keys.lookup_fetch` ← `Lanes.OAuth.Keys.claim_once` (2)
- `Lanes.OAuth.Keys.no_fetch_within` ← `Lanes.OAuth.Keys.claim_once` (1)
- `Lanes.Auth.verify_sign` ← `Lanes.Http.Effect.anonCsrf_verify_valid` (1)
- `Lanes.Auth.checkForm_formToken` ← `Lanes.Http.Effect.anonCsrf_verify_valid` (1)
- `Lanes.Auth.verify_expired` ← `Lanes.Http.Effect.anonCsrf_verify_expired` (1)
- `Lanes.Auth.message_inj` ← `Lanes.Auth.verify_sign_other` (1)
- `Lanes.Auth.formMessage_inj` ← `Lanes.Auth.checkForm_other` (1)
- `Lanes.Auth.frame_append_inj` ← `Lanes.Auth.boxAd_inj` (1), and 2 more
- `Lanes.Html.mem_safeName` ← `Lanes.Html.lex_render` (5)
- `Lanes.Http.Acceptor.place_room` ← `Lanes.Http.Acceptor.step_sound` (1), and 1 more
- `Lanes.Http.Conn.step_remembers` ← `Lanes.Http.Conn.run_remembers` (1)
- `Lanes.Http.readSetCookie_header` ← `Lanes.Http.setCookie_read` (1)
- `Lanes.Http.Hub.State.unsubscribe_consistent` ← `Lanes.Http.Hub.State.leave_consistent` (3)
- `Lanes.Http.Hub.State.unsubscribe_not_mem` ← `Lanes.Http.Hub.State.leave_consistent` (4)
- `Lanes.Http.visible_of_tokenChar` ← `Lanes.Http.Request.read_blankInName` (1), and 13 more
- `Lanes.Http.plain_of_visible` ← `Lanes.Http.Client.Proxy.connectLines_plain` (2), and 3 more
- `Lanes.Http.Ops.allows_eq_true` ← `Lanes.Http.Ops.route?_metrics` (1), and 1 more
- `Lanes.Http.findL_lines` ← `Lanes.Http.Request.read_wire` (2), and 6 more
- `Lanes.Http.Request.scanHead_more` ← `Lanes.Http.Conn.look_more` (1), and 3 more
- `Lanes.Http.Request.scanHead_holds` ← `Lanes.Http.Conn.run_remembers` (5)
- `Lanes.Http.Request.Chunked.Holds.more` ← `Lanes.Http.Conn.look_more` (1)
- `Lanes.Http.Request.Chunked.Holds.next` ← `Lanes.Http.Conn.run_remembers` (5)
- `Lanes.Http.Request.read_done` ← `Lanes.Http.Conn.run_buffer` (2)
- `Lanes.Http.Request.readHead_headWire` ← `Lanes.Http.Request.read_wire` (1), and 6 more
- `Lanes.Http.Request.readHead_tokens` ← `Lanes.Http.Conn.run_handed` (2)
- `Lanes.Http.Request.read_tokens` ← `Lanes.Http.Conn.run_handed` (2)
- `Lanes.Http.Route.match?_link` ← `Lanes.Http.dispatch_link` (2)
- `Lanes.Http.Route.link_target` ← `Lanes.Http.dispatch_link` (2)
- `Lanes.Http.Route.match?_target` ← `Lanes.Http.dispatch_link` (1)
- `Lanes.Http.dispatch_eq_some` ← `Lanes.Http.dispatch_link` (1)
- `Lanes.SigV4.sortQuery_perm` ← `Lanes.SigV4.target_sign` (2)
- `Lanes.Http.Waiting.exec_handed` ← `Lanes.Http.Waiting.exec_handed_nodup` (1)
- `Lanes.Http.Request.head_plain` ← `Lanes.Http.Request.read_wire` (2)
- `Lanes.Http.Request.fields_token` ← `Lanes.Http.Request.read_wire` (3)
- `Lanes.Http.Request.target_visible` ← `Lanes.Http.Request.read_wire` (2)
- `Lanes.WebSocket.applyMask_applyMask` ← `Lanes.WebSocket.decode_encode` (1)
- `Lanes.Http.Response.read_wireChunked` ← `Lanes.Http.Conn.read_streamed` (1)
- `Lanes.Http.Response.read_wireAfter` ← `Lanes.Http.Response.read_wire` (1)
- `Lanes.WebSocket.size_closePayload` ← `Lanes.WebSocket.Session.step_outboxBounded` (3), and 2 more
- `Lanes.WebSocket.Conn.receive_sends` ← `Lanes.WebSocket.Session.step_writes` (2)
- `Lanes.MediaType.isQdtext_of` ← `Lanes.MediaType.parse_format` (7)
- `Lanes.MediaType.quoted_esc` ← `Lanes.MediaType.parse_format` (5)
- `Lanes.Http.Effect.defaultCheckCsrf_none_origin` ← `Lanes.Http.Effect.checkCsrf_none_origin` (1)
- `Lanes.Http.Effect.defaultCheckCsrf_bearer` ← `Lanes.Http.Effect.checkCsrf_bearer` (1)
- `Lanes.Http.Effect.defaultCheckCsrf_cookie_none_keys` ← `Lanes.Http.Effect.checkCsrf_cookie_none_keys` (1)
- `Lanes.Http.Effect.defaultCheckCsrf_missing_origin_headers` ← `Lanes.Http.Effect.checkCsrf_missing_origin_headers` (1)
- `Lanes.Http.Effect.defaultCheckCsrf_anon_none_keys` ← `Lanes.Http.Effect.checkCsrf_anon_none_keys` (1)
- `Lanes.Http.Effect.defaultCheckCsrf_anon_missing_cookie` ← `Lanes.Http.Effect.checkCsrf_anon_missing_cookie` (1)
- `Lanes.Http.Effect.AuthScheme.checkCsrf_eq_default` ← `Lanes.Http.Effect.checkCsrf_anon_missing_cookie` (1), and 5 more
