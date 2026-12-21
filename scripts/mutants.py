#!/usr/bin/env python3
"""Mutation gate for trusted code.

Each mutant below breaks one duty of a file listed in TRUST.md. A check must fail on every
one of them: a mutant that passes is a claim nothing checks. The check is `lanesTest` unless
the entry names another as its fifth part (see `CHECKS`): `postgres` runs the same tests beside
a PostgreSQL that `scripts/with-postgres` makes, so it needs PostgreSQL's binaries, which the
workflow installs. Run from the repository root; it takes a minute or two per mutant, so it is
run by hand and nightly, not on every push.

    python3 scripts/mutants.py            # those checked by lanesTest
    python3 scripts/mutants.py --all      # also those checked by something slower
    python3 scripts/mutants.py tls        # those whose name contains "tls"
    python3 scripts/mutants.py --list     # print every mutant and run nothing
    python3 scripts/mutants.py --help     # print this and run nothing

CI runs the list in pieces on several machines and then puts the verdicts together:

    python3 scripts/mutants.py --all --shard 2/8 --json v2.json
    python3 scripts/mutants.py --collect v*.json

`--shard i/n` takes every n-th mutant from the i-th on, so the n shards hold each mutant
exactly once (`--list --shard i/n` shows a shard). Every run first
runs each check it needs on the code as it is, and stops if one does not pass: a broken baseline
would kill every mutant. `--json` writes the verdicts to a file; `--collect` reads such files, checks that
together they hold every mutant once, prints them, and fails as the gate does.

A mutant is killed when a test fails on it, or when it no longer builds, which is how a
theorem kills one. A run that does not end, or ends without a test that failed, has noticed
the mutant and asserted nothing: it is reported as HUNG or CRASHED, apart from the kills, and
is a test to write. The gate fails on a mutant that survives, on one that only hangs, and on
one whose text is no longer in the file.

A hang has two deadlines. `lanesTest` runs its groups of tests under `LANES_TEST_LIMIT_S`
(`GROUP_LIMIT_S` here), reports a group that has not ended as a failure that names it, and goes
on: the mutant is HUNG with the group's name, soon after that limit. A run that still does not
end, as one of `lanesCheck` whose search no longer ends, is killed at the check's `limit_s`.

This is a list of known ways to break trusted code, each caught. It is not a measure of what
the tests cover: each row of TRUST.md says what its tests check and what they do not.

Mutants against theorems are not listed: they are made from the text.

    python3 scripts/mutants.py --generated --list
    python3 scripts/mutants.py --generated --shard 1/8 --minutes 150 --json g1.json
    python3 scripts/mutants.py --collect-generated --shards 8 g*.json

A file is mutated when a theorem that TRUST.md gives as proved is gated under its module
in LanesTests/Axioms/, and it is not trusted code. The theorems of `WireSound` rest on `Wire.lean`,
and those of `Db.Sound` on the modules of Lanes that `Db/Sound.lean` imports, outside the proof
layer. In each `def` or `abbrev` of it whose type does not end in `Prop` (a statement, not code),
a line that does the work is changed: a record update is dropped (`{ s with a := b }` becomes
`s`), a `.push`, `.erase` or `.insert` is dropped, or a bound moves by one (`≤` becomes `<`, and
back). Only the first place on a line that an operator fits is changed. The check is `lake
build`, which builds every proof and gate, then `lanesTest`, and for a file of `Lanes/Check/`
also `lanesCheck`. Each mutant ends as one of these:

- proved: `lake build` stopped with a Lean error at a line of a `theorem`, a `lemma`, an
  `example` or a command such as `lanes_gate`.
- killed: a Lean error at a line of another definition only, or a test that failed.
- invalid: a Lean error inside the mutated declaration itself. It is no mutant.
- ERROR: the build did not end in time, was stopped by a signal, failed on the machine (a full
  disk, memory), or failed with no Lean error at a line (a linker error). It is an error of the
  run and is never counted as a kill.
- SURVIVED, HUNG, CRASHED: as above. A survivor is a line no theorem and no test notices; it is
  printed with the claims that rest on its file. A hang is a mutant a proof should fail: where
  the count or the search it leaves unbounded is a measure, a theorem that the measure falls.

`--resume g1.json` on `--generated` reruns the baseline, survivors, hangs, crashes,
errors and the untried tail. Use only on unchanged sources or after adding proofs. The workflow verifies
the source revision, and the script checks the shard, order and claims.

`--minutes` stops a shard when its time is spent, and the report says how many of the mutants
were run. `--collect-generated` fails when the report of one of the `--shards` is missing or
did not finish, on a baseline that did not pass, on an error, and on a mutant that only
hangs; never on a survivor. A run
that is sent SIGTERM or SIGHUP writes back the file it mutated before it ends.
"""
import contextlib
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import tempfile
import time

MUTANTS = [
    ("router: a scheme resolved by a query asks it of another credential source than the request's",
     "Lanes/Web/Http/Router/Policy.lean",
     "          | some raw => .query (q raw.user raw.source) (afterDbCheck raw)",
     "          | some raw => .query (q raw.user .header) (afterDbCheck raw)"),
    ("router: a scheme resolved by a query runs the route with another credential source than the one it asked",
     "Lanes/Web/Http/Router/Policy.lean",
     "          source := raw.source\n          csrfToken := raw.csrfToken }))",
     "          source := .header\n          csrfToken := raw.csrfToken }))"),
    ("http stream: a stream to a client that sent Connection: close is not read for its end",
     "Lanes/Web/Http/Conn.lean",
     "  !c.reading && match c.slots with\n    | .stream _ :: _ => true",
     "  false && match c.slots with\n    | .stream _ :: _ => true"),
    ("http stream: a stream that opens after stop goes on until the client leaves",
     "Lanes/Web/Http/Conn.lean",
     "  if c.ending then slot.stop else slot\n",
     "  slot\n"),
    ("http client: a stream of events is read past its deadline", "Lanes/Testing/Http.lean",
     "(Async.within timeout_ms (discard (observing read)))",
     "(some <$> (discard (observing read)))"),
    ("http client: no deadline", "Lanes/Web/IO/Client.lean",
     "  if !(← deadline.arm config.timeout_ms onTimeout) then", "  if false then"),
    ("deadline: the work is given five times its time", "Lanes/Lib/Net/IO/Deadline.lean",
     "Std.Internal.UV.Timer.mk (Deadline.clampMs timeout_ms) false",
     "Std.Internal.UV.Timer.mk (Deadline.clampMs (timeout_ms * 5)) false"),
    ("http client: the socket of a call given up on is left open", "Lanes/Web/IO/Client.lean",
     "  let onTimeout : BaseIO Unit := do\n    timedOut.set true\n    baseTransport.closeSocket",
     "  let onTimeout : BaseIO Unit := do\n    timedOut.set true"),
    ("http client: the Host header leaves out a port that is not the scheme's",
     "Lanes/Web/Http/Client.lean",
     "  else host ++ \":\" ++ toString call.port", "  else host"),
    ("http client: the answer to a HEAD is read as if it had a body", "Lanes/Web/IO/Client.lean",
     "    let some answer ← attempt .broken (readResponse transport (!isHead) config.maxResponseBytes)",
     "    let some answer ← attempt .broken (readResponse transport true config.maxResponseBytes)"),
    ("s3: the answer is taken from another operation", "Lanes/Services/S3/IO/Client.lean",
     "SigV4.Outcome.ofClient (interpret op)",
     "SigV4.Outcome.ofClient (interpret .list)"),
    ("s3: an upload sends no part's checksum", "Lanes/Services/S3/IO/Client.lean",
     "            let digest := if f.checksums then some (Base64.encode .std (Sha256.hash chunk)) else none",
     "            let digest := none"),
    ("tls: the certificate is not verified", "native/tls.c",
     "SSL_set_verify(ssl, SSL_VERIFY_PEER, NULL);", "SSL_set_verify(ssl, 0, NULL);"),
    ("tls: the name the certificate is for is not checked", "native/tls.c",
     "                   : (!check || SSL_set1_host(ssl, name))\n                     && SSL_ctrl(",
     "                   : SSL_ctrl("),
    ("tls: the address the certificate is for is not checked", "native/tls.c",
     "int named = ip ? !check || X509_VERIFY_PARAM_set1_ip_asc(param, name)", "int named = ip ? 1"),
    ("tls: the name is not sent (SNI)", "native/tls.c",
     """(!check || SSL_set1_host(ssl, name))
                     && SSL_ctrl(ssl, SSL_CTRL_SET_TLSEXT_HOSTNAME, TLSEXT_NAMETYPE_host_name,
                                 (void *)name);""",
     "(!check || SSL_set1_host(ssl, name));"),
    ("tls: no ALPN protocol is offered", "native/tls.c",
     "    if (named && protos != 0)\n", "    if (0)\n"),
    ("tls: the server's certificate is not given", "native/tls.c",
     "    if (size > 0 && i2d_X509(cert, &out) == size) lean_to_sarray(bytes)->m_size = (size_t)size;",
     "    if (size > 0 && i2d_X509(cert, &out) == size) lean_to_sarray(bytes)->m_size = 0;"),
    ("postgres client: verifyFull checks the chain only", "Lanes/Services/Postgres/IO/Engine.lean",
     "    | .verifyFull => false",
     "    | .verifyFull => true"),
    ("postgres client: after the handshake, bytes are sent in the clear",
     "Lanes/Services/Postgres/IO/Engine.lean",
     "  | .up =>\n    let some sealed ← Channel.encrypt line.session bytes | return none\n    writeRaw line sealed",
     "  | .up => writeRaw line bytes"),
    ("postgres client: a request has no deadline", "Lanes/Services/Postgres/CoreMachine.lean",
     "    if !line.wire.closed && waits && line.wire.since_ms + allowed ≤ now then id :: slow else slow",
     "    if false then id :: slow else slow", "postgres"),
    ("postgres client: a statement outside a transaction cut off in flight is told it failed",
     "Lanes/Services/Postgres/CoreMachine.lean",
     "  | .statement _ | .batch .continueTx _ => !inTx\n  | .begin _ | .beginThen .. | .batch (.begin _) _ | .rollback => false",
     "  | .statement _ | .batch .continueTx _ => false\n  | .begin _ | .beginThen .. | .batch (.begin _) _ | .rollback => false",
     "postgres"),
    ("deadline: a request's deadline is the one of the request before it",
     "Lanes/Lib/Net/Deadline.lean",
     "  | .idle watched | .busy _ watched => (.busy (now + timeout_ms) true, .go (!watched))",
     "  | .busy due_ms watched => (.busy due_ms true, .go (!watched))\n"
     "  | .idle watched => (.busy (now + timeout_ms) true, .go (!watched))"),
    ("deadline: the watcher leaves a request in flight unwatched",
     "Lanes/Lib/Net/Deadline.lean",
     "(.late, .close) else (.busy due_ms watched, .sleep (due_ms - now))",
     "(.late, .close) else (.busy due_ms false, .leave)"),
    ("tls: the trust store given is not the one used", "Lanes/Lib/Net/IO/Tls.lean",
     "  | .file path => pure path", "  | .file _ => pure (systemFiles.headD \"\")"),
    ("https client: the call is made in the clear", "Lanes/Web/IO/Client.lean",
     "    | .https => attempt .tls (upgrade .empty)",
     "    | .https => pure base"),
    ("https client: the end of the connection is taken for the server's close_notify",
     "Lanes/Lib/Net/IO/Transport.lean",
     "    if ← session.closed then return none\n    throw (.userError \"TLS connection closed without close_notify\")",
     "    return none"),
    ("tls server: TLS 1.2 suites are not limited to forward-secret AEAD ones", "native/tls.c",
     '"ECDHE-ECDSA-AES128-GCM-SHA256:ECDHE-RSA-AES128-GCM-SHA256:"', '"ALL:"'),
    ("tls server: no ALPN protocol is chosen", "native/tls.c",
     "    SSL_CTX_set_alpn_select_cb(ctx, lanes_tls_select, NULL);\n", ""),
    ("tls server: a client that offers no protocol the server speaks is served", "native/tls.c",
     "        return SSL_TLSEXT_ERR_ALERT_FATAL;", "        return 3;"),
    ("tls channel: what is written is sent in the clear", "Lanes/Lib/Net/IO/Channel.lean",
     "  | some s =>\n    match ← (do s.write bytes; s.take).toBaseIO with\n"
     "    | .ok sealed => return some sealed\n    | .error _ => return none",
     "  | some _ => return some bytes"),
    ("tls channel: a connection ends without close_notify", "Lanes/Lib/Net/IO/Channel.lean",
     "  if let some s := tls then discard s.shutdown.toBaseIO\n", ""),
    ("tls channel: farewell does not flush what the TLS session gave",
     "Lanes/Lib/Net/IO/Channel.lean",
     "  if let some s := tls then discard s.shutdown.toBaseIO\n  pending tls",
     "  if let some s := tls then discard s.shutdown.toBaseIO\n  return .empty"),
    ("signature: every signature checks", "native/verify.c",
     "        ok = ctx && EVP_DigestVerifyInit_ex(ctx, NULL, \"SHA256\", NULL, NULL, key, NULL)",
     "        ok = 1 || EVP_DigestVerifyInit_ex(ctx, NULL, \"SHA256\", NULL, NULL, key, NULL)"),
    ("signature: an ECDSA signature is handed over as JWS writes it, not as DER",
     "Lanes/Lib/Crypto/PublicKey.lean",
     "      if 0 < r && r < p256Order && 0 < s && s < p256Order then\n        some (Der.sequence",
     "      if 0 < r && r < p256Order && 0 < s && s < p256Order then some sig else if false then\n        some (Der.sequence"),
    ("jose: a key checks a signature of the other algorithm", "Lanes/Web/Auth/Jose.lean",
     "    | .eddsa, .ed25519 .. => true\n    | _, _ => false",
     "    | .eddsa, .ed25519 .. => true\n    | _, _ => true"),
    ("jose: the kid a token names is ignored", "Lanes/Web/Auth/Jose.lean",
     "keys.filter fun k => k.fits c.alg && (c.kid.isNone || k.kid == c.kid)",
     "keys.filter fun k => k.fits c.alg"),
    ("id token: the audience is not checked", "Lanes/Web/Auth/IdToken.lean",
     "  else if x.clientId ∉ c.aud then .error .audience", "  else if false then .error .audience"),
    ("id token: the expiry is not checked", "Lanes/Web/Auth/IdToken.lean",
     "  else if c.exp + x.skew_s ≤ x.now_s then .error .expired",
     "  else if false then .error .expired"),
    ("id token: the nonce is not checked", "Lanes/Web/Auth/IdToken.lean",
     "  else if c.nonce != some x.nonce then .error .nonce", "  else if false then .error .nonce"),
    ("oauth: a state is accepted from another browser", "Lanes/Web/Auth/OAuth.lean",
     "    if !same t.state state then .error .otherBrowser",
     "    if false then .error .otherBrowser"),
    ("oauth: a ticket is read past its expiry", "Lanes/Web/Auth/OAuth.lean",
     "  box.unbox? (.of key) (now_ms / 1000) cookie",
     "  box.unbox? (.of key) 0 cookie"),
    ("box: a token past the bound a browser keeps is made", "Lanes/Web/Auth/Token.lean",
     "  if t.utf8ByteSize ≤ box_max then some t else none",
     "  some t"),
    ("box: no value is ever sealed", "Lanes/Web/Auth/Token.lean",
     "  if t.utf8ByteSize ≤ box_max then some t else none",
     "  none"),
    ("sealed cookie: no value is ever sealed", "Lanes/Web/Http/SealedCookie.lean",
     "  (c.box.box keys (at_s + ttl_s) a scope).map c.withValue",
     "  (none : Option Cookie)"),
    ("sealed cookie: its clear does not expire it", "Lanes/Web/Http/SealedCookie.lean",
     "def clear (c : SealedCookie α) : Cookie := (c.withValue \"\").expired",
     "def clear (c : SealedCookie α) : Cookie := c.withValue \"\""),
    ("sealed cookie: a browser-session cookie outlives the browser", "Lanes/Web/Http/SealedCookie.lean",
     "  | .browserSession => none",
     "  | .browserSession => some 86400"),
    ("sealed cookie: no __Host- prefix over HTTPS", "Lanes/Web/Http/SealedCookie.lean",
     "def cookieName (c : SealedCookie α) : String := hostCookie c.name c.secure",
     "def cookieName (c : SealedCookie α) : String := c.name"),
    ("csrf: a token in the header is not read", "Lanes/Web/Http/Router/Policy.lean",
     "  (req.header? csrf.header.toLower).orElse fun _ => req.field? csrf.field",
     "  req.field? csrf.field"),
    ("random: fresh secret bytes are all zero", "Lanes/Lib/Crypto/Random.lean",
     "  return ⟨bytes.val, Nat.le_of_eq bytes.property.symm⟩",
     "  return ⟨ByteArray.mk (Array.replicate 32 0), by decide⟩"),
    ("oauth: no binding cookie is ever made", "Lanes/Web/Auth/OAuth.lean",
     "  box.box (.of key) (t.expires_ms / 1000 + 3600) t",
     "  (none : Option String)"),
    ("box: a token past the bound is decrypted", "Lanes/Web/Auth/Token.lean",
     "  if token.utf8ByteSize ≤ box_max then",
     "  if true then"),
    ("oauth: a state accepted is not used up", "Lanes/Web/Auth/Rows.lean",
     "  ref.insert { state, expires_ms }",
     "  ref.upsert { state, expires_ms } *> pure true"),
    ("oauth: pruning deletes unexpired states", "Lanes/Web/Auth/Rows.lean",
     "  ref.deleteWhereCount ((colExpires hget hset hvalid).lt cutoff_ms)",
     "  ref.deleteWhereCount ((colExpires hget hset hvalid).ge cutoff_ms)"),
    ("oauth: a sign-in that has expired is accepted", "Lanes/Web/Auth/OAuth.lean",
     "    else if t.expires_ms ≤ now_ms then .error .expired",
     "    else if false then .error .expired"),
    ("oauth: a JWK Set is fetched for every unknown kid", "Lanes/Web/Auth/OAuth.lean",
     "    else if t + settings.minRefresh_ms ≤ now_ms then .fetch", "    else if true then .fetch"),
    ("oauth: http provider URLs are accepted when HTTPS is required", "Lanes/Web/Auth/OAuth.lean",
     "    | some \"http\" => if requireHttps then none else some false",
     "    | some \"http\" => some false"),
    ("sign-in: secure start allows http provider URLs", "Lanes/Web/IO/SignIn.lean",
     "  if let some url := urls.find? (Endpoint.parse · config.secure |>.isNone) then",
     "  if let some url := urls.find? (Endpoint.parse · false |>.isNone) then"),
    ("handler: a fault is answered as its step said it, though an earlier step took effect",
     "Lanes/Web/Http/Router/RouteM.lean",
     "  | .error fault => .response ((fault.after e).response formatError request)",
     "  | .error fault => .response (fault.response formatError request)"),
    ("handler: a WebSocket's onConnect fault is answered as its step said it, after an outside call",
     "Lanes/Web/Http/Router/Endpoint.lean",
     "          | .error fault => .response ((fault.after e).response formatErr ctx.request)",
     "          | .error fault => .response (fault.response formatErr ctx.request)"),
    ("handler: a read route answers a fault as its step said it, though an earlier step took effect",
     "Lanes/Web/Http/Router/Endpoint.lean",
     "      (HandlerM.answer (Cmd := Cmd) formatErr ctx.request\n"
     "        (handle { ctx with captures := a, params := b, me := cap })).mapCmd (fun c => nomatch c)",
     "      (HandlerM.bindFrom .clean (HandlerM.run (handle { ctx with captures := a, params := b, me := cap }))\n"
     "        fun _ x => .done (HandlerM.answered (Cmd := Cmd) formatErr ctx.request .clean x)).mapCmd\n"
     "          (fun c => nomatch c)"),
    ("handler: a commit is not an effect of the request", "Lanes/Web/Http/Router/RouteM.lean",
     "  | .txn c k', k => .txn c fun o => bindFrom (e.join (Effects.ofOutcome o)) (k' o) k",
     "  | .txn c k', k => .txn c fun o => bindFrom e (k' o) k"),
    ("handler: an outside call is not an effect of the request", "Lanes/Web/Http/Router/RouteM.lean",
     "    .call request deadline_ms fun reply => bindFrom (e.join .taken) (k' reply) k",
     "    .call request deadline_ms fun reply => bindFrom e (k' reply) k"),
    ("sign-in: an abort of claimState leaves the ticket cookie", "Lanes/Web/Auth/Callback.lean",
     "              | .aborted e => return clear (onAbort e)",
     "              | .aborted e => return onAbort e"),
    ("sign-in: a claimState that failed clears the ticket a retry needs", "Lanes/Web/Auth/Callback.lean",
     "              | .failed _ => Http.HandlerM.fail .failed",
     "              | .failed _ => return clear (Http.StoreFault.failed.response formatError r.request)"),
    ("sign-in: a claimState of unknown outcome leaves the ticket cookie", "Lanes/Web/Auth/Callback.lean",
     "              | .unknown _ => return clear (Http.StoreFault.unknown.response formatError r.request)",
     "              | .unknown _ => Http.HandlerM.fail .unknown"),
    ("sign-in: a token exchange not answered after the claim is answered as a retry", "Lanes/Web/Auth/Callback.lean",
     "                | .unknown => return clear (onRefused p.name .unfinished r)",
     "                | .unknown => Http.HandlerM.fail .unknown"),
    ("sign-in: a failed store call after the claim is answered as a retry", "Lanes/Web/Auth/Callback.lean",
     "                  | .error .failed => return clear (onRefused p.name .unfinished r)",
     "                  | .error .failed => Http.HandlerM.fail .failed"),
    ("sign-in: an onSignedIn of unknown outcome is told to begin again", "Lanes/Web/Auth/Callback.lean",
     "                  | .error .unknown => return clear (formatError r.request 504 maySignedIn)",
     "                  | .error .unknown => return clear (onRefused p.name .unfinished r)"),
    ("sign-in: a callback of an unknown provider leaves the ticket cookie", "Lanes/Web/Auth/Callback.lean",
     "          | none => return clear (Http.Response.text \"not found\\n\" 404)",
     "          | none => return Http.Response.text \"not found\\n\" 404"),
    ("sign-in: the state of a sign-in callback is not claimed", "Lanes/Web/Auth/Callback.lean",
     "              | .ok false => return clear (onRefused p.name .used r)\n"
     "              | .ok true =>",
     "              | .ok false | .ok true =>"),
    ("router: a call's result is given to the gate under another call's id",
     "Lanes/Web/Http/Router/Serving.lean",
     "  | .response response => ({ s with running := s.running.erase id }, [.answer id response])",
     "  | .response response => ({ s with running := s.running.erase id }, [.answer (id + 1) response])"),
    ("store counts: core tallies are not merged when read",
     "Lanes/Db/IO/Counts.lean",
     "  (← c.parts.get).foldlM (fun sum part => return sum.merge (← part.get)) (← c.tallies.get)",
     "  c.tallies.get"),
    ("ops: readiness stays 200 through a drain", "Lanes/Web/IO/Ops.lean",
     "stopping := probe.stopping || draining }", "stopping := probe.stopping }"),
    ("ops: a connection refused at the bound is not counted", "Lanes/Web/IO/Ops.lean",
     "  if ops.config.counting then ops.stats.modify (·.refuse)",
     "  if false then ops.stats.modify (·.refuse)"),
    ("ops: the metrics page leaves out what the configuration reads", "Lanes/Web/IO/Ops.lean",
     "  return families stats gauges ++ (← ops.config.metrics)",
     "  return families stats gauges"),
    ("ops: the metrics page is shown to a peer elsewhere, as to the loopback address",
     "Lanes/Web/IO/Ops.lean",
     "    match route? ops.config peer request with",
     "    match route? ops.config (Ip.parse \"127.0.0.1\") request with"),
    ("ops: an operator's request is also handed on to the system", "Lanes/Web/IO/Ops.lean",
     "        finish (Ops.answer endpoint (← ops.health p) \"\")",
     "        submit request fun _ => pure ()\n        finish (Ops.answer endpoint (← ops.health p) \"\")"),
    ("ops: a request id of any length is taken from the client", "Lanes/Web/IO/Ops.lean",
     "(RequestId.accept? config.requestId_max)", "(RequestId.accept? (config.requestId_max + 1000))"),
    ("ops: the response is not tagged with its request id", "Lanes/Web/IO/Ops.lean",
     "    answer (if config.requestIds then RequestId.tag id response else response)",
     "    answer response"),
    ("ops: every new request id is the same", "Lanes/Web/IO/Ops.lean",
     "  | .ok bytes => return RequestId.ofBytes bytes.data.toList",
     "  | .ok _ => return RequestId.ofBytes (List.replicate 8 0)"),
    ("aws credentials: a fetch waits the client's timeout, not its own deadline",
     "Lanes/Services/S3/IO/Credentials.lean",
     "Client.exchange call { client with timeout_ms }", "Client.exchange call client"),
    ("aws credentials: a fetch waits its deadline, not the client's shorter timeout",
     "Lanes/Services/S3/IO/Credentials.lean",
     "((← IO.monoMsNow) - start) client.timeout_ms with", "((← IO.monoMsNow) - start) deadline_ms with"),
    ("aws credentials: a fetch's deadline is not counted from its start",
     "Lanes/Services/S3/IO/Credentials.lean",
     "deadline_ms ((← IO.monoMsNow) - start)", "deadline_ms 0"),
    ("aws credentials: the refresh waits a second whatever its wake",
     "Lanes/Services/S3/IO/Credentials.lean",
     "p.wake.wait ((← p.state.get).wait_ms (← nowMs))", "p.wake.wait 1000"),
    ("aws credentials: read hands out credentials past their expiry",
     "Lanes/Services/S3/IO/Credentials.lean",
     "  return Refresh.current p.config (← p.state.get) (← nowMs)",
     "  return (← p.state.get).held.map (·.creds)"),
    ("aws credentials: what is signed with gets credentials past their expiry",
     "Lanes/Services/S3/IO/Credentials.lean",
     "  return (Refresh.currentHeld p.config (← p.state.get) (← nowMs)).map fun h =>",
     "  return (← p.state.get).held.map fun h =>"),
    ("aws credentials: a provider stopped goes on fetching", "Lanes/Services/S3/IO/Credentials.lean",
     "        if ← p.stopped.get then break\n        runStep p source tokenFile client",
     "        if false then break\n        runStep p source tokenFile client"),
    ("jobs http: the job's id is not sent", "Lanes/Web/IO/Jobs.lean",
     "      (replaceKey header (call.run.sentKey name (named call.work)) call.work)",
     "      call.work"),
    ("jobs http: the job's id is sent beside a key the call had", "Lanes/Web/Http/Client.lean",
     "  if (headerValue? call.request.headers header).isSome then call",
     "  if false then call"),
    ("jobs http: an attempt waits the client's timeout, not its deadline", "Lanes/Web/IO/Jobs.lean",
     "{ config with timeout_ms := min config.timeout_ms deadline_ms }", "config"),
    ("jobs http: an attempt waits its deadline, not the client's shorter timeout",
     "Lanes/Web/IO/Jobs.lean", "min config.timeout_ms deadline_ms", "deadline_ms"),
    ("pool: a client whose deadline passed is not told to the policy",
     "Lanes/Lib/Net/IO/Pool.lean",
     "    if waited.isNone then p.tell (.expire client)",
     "    if false then p.tell (.expire client)"),
    ("pool: a connection handed back broken is taken as reusable",
     "Lanes/Lib/Net/IO/Pool.lean",
     "  p.tell (.checkin conn (← p.isReusable s))",
     "  let _ ← p.isReusable s\n  p.tell (.checkin conn true)", "postgres"),
    ("pool: the policy is not told that the pool closes",
     "Lanes/Lib/Net/IO/Pool.lean",
     "  p.tell .close\n",
     "  pure ()\n"),
    ("postgres store: a server whose cores the pool cannot give a connection each starts",
     "Lanes/Services/Postgres/IO/Core.lean",
     "    if let some why := sliceProblem pool.policy.max runner_max place.cores then",
     "    if let some why := sliceProblem pool.policy.max runner_max 0 then"),
    ("postgres store: prepare takes tables that differ from those declared",
     "Lanes/Services/Postgres/Script.lean",
     "  return (← checkTables schema allowExtraColumns) ++ (← checkSequences sequences)",
     "  return (← checkSequences sequences)", "postgres"),
    ("postgres store: BEGIN is sent at another isolation than asked",
     "Lanes/Services/Postgres/Attempt.lean",
     "      else .beginThen iso (Sql.sqlOpStatement execOp)",
     "      else .beginThen .readCommitted (Sql.sqlOpStatement execOp)"),
    ("postgres store: the first statement is sent without its BEGIN",
     "Lanes/Services/Postgres/Attempt.lean",
     "      else .beginThen iso (Sql.sqlOpStatement execOp)",
     "      else .statement (Sql.sqlOpStatement execOp)"),
    ("postgres store: a batch's BEGIN is sent at another isolation than asked",
     "Lanes/Services/Postgres/Attempt.lean",
     "    let req := .batch (if inTx then .continueTx else .begin iso) (pairs.map fun (_, e) => Sql.sqlOpStatement e)",
     "    let req := .batch (if inTx then .continueTx else .begin .readCommitted) (pairs.map fun (_, e) => Sql.sqlOpStatement e)"),
    ("postgres store: a transaction with no operation does not commit",
     "Lanes/Services/Postgres/Attempt.lean",
     "    if !inTx then .done (.committed (a, version, spans))",
     "    if !inTx then .done .dropped"),
    ("postgres store: a COMMIT answered committed does not end the attempt committed",
     "Lanes/Services/Postgres/Attempt.lean",
     "    .done (Sql.committed (a, version, spans) reply)",
     "    .done .unknown"),
    ("postgres store ids: the first id of a block is given to two calls",
     "Lanes/Services/Postgres/CoreMachine.lean",
     "  let supply' := st.supply.refill cfg.policy.max first block 1",
     "  let supply' := st.supply.refill cfg.policy.max first block 0", "postgres"),
    ("postgres store ids: calls one after another take ids of one block",
     "Lanes/Services/Postgres/CoreMachine.lean",
     "st.supply.take cfg.policy.max 1", "st.supply.take 1 1", "postgres"),
    ("postgres store ids: a sequence that differs from the one declared is taken",
     "Lanes/Services/Postgres/Script.lean",
     "  | some r => return Sql.sequencesDiff sequences r.rows", "  | some _ => return []", "postgres"),
    ("postgres store: a query's attempt begins as a transaction's",
     "Lanes/Services/Postgres/CoreState.lean",
     "  | .read => .serializableReadOnly",
     "  | .read => .serializable", "postgres"),
    ("postgres store: an attempt is not counted", "Lanes/Services/Postgres/CoreMachine.lean",
     "  let ctx := emit ctx (.count job.call (.attempted attempt))\n", "", "postgres"),
    ("postgres store: a call's end is not counted", "Lanes/Services/Postgres/CoreMachine.lean",
     "    let ctx := emit { ctx with st := { st with rstates } } (.count job.call (.ended outcome))\n",
     "    let ctx := { ctx with st := { st with rstates } }\n", "postgres"),
    ("jobs worker: a round that claimed does not wake the ticker", "Lanes/Web/IO/Jobs.lean",
     "          if !followers.isEmpty || start matches .attempt _ then wake.give",
     "          if false then wake.give"),
    ("jobs worker: the jobs a round claimed are not attempted", "Lanes/Web/IO/Jobs.lean",
     "            | .ok result => pure (Lease.follow result)",
     "            | .ok _ => pure []"),
    ("jobs worker: an attempt is given another deadline than its own", "Lanes/Web/IO/Jobs.lean",
     "    match ← observing (call request deadline_ms) with",
     "    match ← observing (call request 30000) with", "postgres"),
    ("lease worker: an attempt not answered is recorded done", "Lanes/Db/Lease.lean",
     '      record q cfg onEnd job (.retry "no answer") (cfg.finish_retries_max + 1)',
     "      record q cfg onEnd job .ok (cfg.finish_retries_max + 1)"),
    ("lease worker: a finish the store failed is not sent again", "Lanes/Db/Lease.lean",
     "      | none => record job verdict tries",
     "      | none => .done .abandoned"),
    ("lease worker: the jobs a round claimed start no attempts", "Lanes/Db/Lease.lean",
     "  | .claimed jobs => jobs.map .attempt",
     "  | .claimed _ => []"),
    ("crypto: the comparison reads only the first byte", "native/lanes.c",
     "CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size) == 0",
     "CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size != 0) == 0"),
    ("crypto: sha-256 of half the message", "native/lanes.c",
     "SHA256(lean_sarray_cptr(msg), lean_sarray_size(msg), lean_sarray_cptr(out))",
     "SHA256(lean_sarray_cptr(msg), lean_sarray_size(msg) / 2, lean_sarray_cptr(out))"),
    ("crypto: an hmac key cut to a block", "native/lanes.c",
     "lean_sarray_cptr(key), (int)size,",
     "lean_sarray_cptr(key), (int)(size > 64 ? 64 : size),"),
    ("crypto: argon2id in one lane whatever is asked", "native/lanes.c",
     'OSSL_PARAM_BLD_push_uint32(bld, "lanes", lanes)',
     'OSSL_PARAM_BLD_push_uint32(bld, "lanes", 1)'),
    ("hkdf: a block is made without the info", "Lanes/Lib/Crypto/Hkdf.lean",
     "hmac prk (last ++ info ++ ", "hmac prk (last ++ "),
    ("hkdf: blocks are numbered from zero", "Lanes/Lib/Crypto/Hkdf.lean",
     "⟨#[(k + 1).toUInt8]⟩", "⟨#[k.toUInt8]⟩"),
    ("aead: the associated data is left out of what is encrypted", "native/aead.c",
     "lean_sarray_size(ad))\n        && lanes_update(ctx, at,",
     "0)\n        && lanes_update(ctx, at,"),
    ("aead: a message is given whatever its tag", "native/aead.c",
     "&& EVP_CipherFinal_ex(ctx, out_ptr + written, &last) == 1",
     "&& (EVP_CipherFinal_ex(ctx, out_ptr + written, &last), 1)"),
    ("aead: chacha20-poly1305 encrypts as aes-256-gcm", "native/aead.c",
     "return lanes_seal(EVP_chacha20_poly1305(),", "return lanes_seal(EVP_aes_256_gcm(),"),
    ("live runner: unverified watch tokens are accepted", "Lanes/Web/IO/Live.lean",
     "  | .create ws =>\n    let some verified := verifySubWatches r.keys now_s session maxTokBytes ws\n      | return SubResponse.toHttpResponse 403 (.err \"denied\" \"a token does not verify\")",
     "  | .create ws =>\n    let verified := (verifySubWatches r.keys now_s session maxTokBytes ws).getD []"),
    ("live runner: commit announcements are dropped", "Lanes/Web/IO/Live.lean",
     "    | .commit k cs => discard (inbox.sync.send (.commit k cs)).toBaseIO",
     "    | .commit _ _ => pure ()"),
    ("live runner: periodic recheck timer never fires", "Lanes/Web/IO/Live.lean",
     "      if rechecked_ms + opts.recheck_ms ≤ now then",
     "      if false then"),
    ("memory store: a transaction runs at another moment than its caller's", "Lanes/Db/IO/Memory.lean",
     "    let (attempt, cs, held) := held.txn trackChanges moment t",
     "    let (attempt, cs, held) := held.txn trackChanges {} t"),
    ("sqlite store: a call runs at another moment than its caller's",
     "Lanes/Services/Sqlite/IO/Database.lean",
     "    let first := Stage.begin query trackLive moment t",
     "    let first := Stage.begin query trackLive {} t"),
    ("memory store: schema mismatch is ignored at start", "Lanes/Db/IO/Memory.lean",
     "  if problems.isEmpty then return .ok () else return .error problems",
     "  return .ok ()"),
    ("memory store: commit listeners are never woken", "Lanes/Db/IO/Memory.lean",
     "    db.listeners.wake",
     "    pure ()"),
    ("cores: a core's own listener is not asked again at its tick", "Lanes/Web/IO/Cores/Loop.lean",
     "  if let some listener := core.listener then core.acceptDirect listener\n",
     "  pure ()\n"),
    ("router: per-subrouter rate limit check is skipped", "Lanes/Web/Http/Router/Serving.lean",
     "        match ep.rateLimit with",
     "        match (none : Option RateLimitPolicy) with"),
    ("router: live token is omitted from live query responses", "Lanes/Web/IO/Router/Run.lean",
     "    return Live.Shell.mint runner.opts runner.keys (now_ms / 1000) req route v spans",
     "    return { Live.Shell.mint runner.opts runner.keys (now_ms / 1000) req route v spans with token := none }"),
    ("router: a live region watches its page without the query string", "Lanes/Web/Http/Router/RouteM.lean",
     "  mk (.watch q fun\n    | .ok (a, v, spans) =>\n      .offload (.liveToken request.target v spans) fun tok =>",
     "  mk (.watch q fun\n    | .ok (a, v, spans) =>\n      .offload (.liveToken ({ request with query := [] }).target v spans) fun tok =>"),
    ("router: a live region is marked with no route to fetch again", "Lanes/Web/Http/Router/RouteM.lean",
     "    [⟨\"id\", some id.name⟩, ⟨\"data-lanes-live\", some of.route⟩]",
     "    [⟨\"id\", some id.name⟩]"),
    ("cores: a core that stops does not tell its gate", "Lanes/Web/IO/Cores/Loop.lean",
     "    let (pending, acts) := Gate.Pending.stop (α := ReqId × Request) pending\n",
     "    let (pending, acts) : Gate.Pending × List (Gate.Act (ReqId × Request)) := (pending, [])\n"),
    ("cores: prepare is skipped when forwarding admitted requests", "Lanes/Web/IO/Cores/Loop.lean",
     "| .forward (id, request) => core.served.enter id (core.prepare request)",
     "| .forward (id, request) => core.served.enter id request"),
    ("cores: acceptor ignores connections_max bound", "Lanes/Web/IO/Cores/Acceptor.lean",
     "  match decide a.connections_max held.toList with",
     "  match decide (a.connections_max + 1000) held.toList with"),
    ("cores: a core's own listener ignores connections_max bound", "Lanes/Web/IO/Cores/Loop.lean",
     "(Conn.Count.admit core.config.connections_max)",
     "(Conn.Count.admit (core.config.connections_max + 1000))"),
    ("cores: a connection that closes is not given back to the own listeners' count", "Lanes/Web/IO/Cores/Loop.lean",
     "    core.shared.reuseConns.modify Conn.Count.leave\n",
     "    pure ()\n"),
    ("sqlite: failed migration is not rolled back", "Lanes/Services/Sqlite/IO/Database.lean",
     "  unless errors.isEmpty do discard <| s.ask .rollback",
     "  pure ()"),
    ("sqlite: schema mismatch is ignored at start", "Lanes/Services/Sqlite/IO/Database.lean",
     "    return (← checkTables s schema db.cfg.allowExtraColumns)",
     "    return []"),
    ("sqlite c: multiple SQL statements in one prepare are accepted", "native/sqlite.c",
     "    if (tail && *tail != '\\0') {",
     "    if (0 && tail && *tail != '\\0') {"),
    ("sqlite c: rows_max limit is ignored", "native/sqlite.c",
     "        if (count == rows_max) { failure = lanes_sqlite_failure(SQLITE_TOOBIG, \"more rows than rows_max\"); break; }",
     "        if (0 && count == rows_max) { failure = lanes_sqlite_failure(SQLITE_TOOBIG, \"more rows than rows_max\"); break; }"),
    ("sqlite c: bytes_max limit is ignored", "native/sqlite.c",
     "    if (n > bytes_max - *total) { *failure = lanes_sqlite_failure(SQLITE_TOOBIG, \"more bytes than bytes_max\"); return 0; }",
     "    if (0 && n > bytes_max - *total) { *failure = lanes_sqlite_failure(SQLITE_TOOBIG, \"more bytes than bytes_max\"); return 0; }"),
    ("loop c: peer address is never reported", "native/loop.c",
     "    if (getpeername((int)fd, (struct sockaddr *)&a, &size) == 0) {",
     "    if (0 && getpeername((int)fd, (struct sockaddr *)&a, &size) == 0) {"),
    ("loop c: peer EOF is treated as EAGAIN instead of ended", "native/loop.c",
     "    if (n == 0) return lean_box(2);",
     "    if (n == 0) return lean_box(1);"),
]


# A group of tests that has not ended after `GROUP_LIMIT_S` is reported by `lanesTest` itself, by
# name; the longest group takes about a minute and a half on a busy machine. `limit_s` is when a
# run that has not ended is killed: well above how long the check takes on the code as it is
# (`lanesTest` takes about three minutes on a busy machine), since a mutant that delays timers
# makes every run that waits for one slower.
GROUP_LIMIT_S = 180
TESTS = f"LANES_TEST_LIMIT_S={GROUP_LIMIT_S} ./.lake/build/bin/lanesTest"
CHECKS = {
    "lanesTest": dict(cwd=".", build="lake build lanesTest", run=TESTS, limit_s=360),
    # The same tests beside a PostgreSQL with TLS made for the run, as the nightly services
    # workflow runs them; without PostgreSQL it fails, and the baseline stops the run.
    "postgres": dict(cwd=".", build="lake build lanesTest",
                     run=f"scripts/with-postgres --tls env {TESTS}", limit_s=420),
}

# Every proof and gate, then the tests: what a mutant against a theorem must fail. A build that
# has not ended after `build_limit_s` is an error of the run, not a kill.
PROOFS = dict(cwd=".", build="lake build && lake build lanesTest",
              run=TESTS, limit_s=360, build_limit_s=3600)
# A mutant of the model checker must also fail its larger checks.
PROOFS_AND_CHECKS = dict(PROOFS, build="lake build && lake build lanesTest lanesCheck",
                         run=f"{TESTS} && ./.lake/build/bin/lanesCheck",
                         limit_s=480)


def check_of(path):
    return PROOFS_AND_CHECKS if path.startswith("Lanes/Check/") else PROOFS


DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial|unsafe)\s+)*"
    r"(def|abbrev|theorem|lemma|instance|structure|inductive|class|example|opaque|macro|syntax"
    r"|elab|initialize|deriving|attribute)\b")
ATOM = r"(?:[\w.!?']+|\([^()]*\))"
OPERATORS = [
    ("the update is dropped", re.compile(r"\{ ([A-Za-z_][\w.]*) with [^{}]+ \}"), r"\1"),
    ("the push or erase is dropped", re.compile(rf"\.(?:push|erase) {ATOM}"), ""),
    ("the insert is dropped", re.compile(rf"\.insert {ATOM} {ATOM}"), ""),
    ("≤ becomes <", re.compile(r" ≤ "), " < "),
    ("< becomes ≤", re.compile(r" < "), " ≤ "),
]
# A failed build is a kill only when Lean reports an error at a line of a Lean file.
LEAN_ERROR = re.compile(r"^error: (?:\./)*(\S+?\.lean):(\d+):\d+:", re.M)
# What a machine, not a mutant, makes fail.
INFRASTRUCTURE = re.compile(
    r"No space left on device|Disk quota exceeded|Cannot allocate memory|out of memory"
    r"|Read-only file system|Input/output error|exited with code (?:13[4-9]|1[4-9]\d|2\d\d)"
    r"|signal \d+|Killed", re.I)
PROOF_KINDS = ("theorem", "lemma", "example", "#")
# The failure `lanesTest` reports for a group of tests that did not end (`LanesTests.Live.bounded`).
HUNG_GROUP = re.compile(r": not ended after \d+ ms$")


def sources(module):
    """The files the theorems of `module` rest on: `X.lean` for `XSound` or `XProofs`, and for
    `X/Sound` or `X/Proofs` the modules of Lanes it imports, outside the proof layer."""
    path = module.replace(".", "/") + ".lean"
    file = pathlib.Path(path)
    if path.endswith(("/Sound.lean", "/Proofs.lean")) and file.exists():
        imports = re.findall(r"^(?:public )?import (Lanes\.[\w.]+)", file.read_text(), re.M)
        return sorted({p for m in imports if not m.startswith("Lanes.Proof")
                       for p in sources(m)})
    for suffix in ("Sound.lean", "Proofs.lean"):
        base = path[:-len(suffix)] + ".lean"
        if path.endswith(suffix) and pathlib.Path(base).exists():
            return [base]
    return [path]


def trusted_entries(trusted):
    """The files TRUST.md lists as trusted, each with its line count (`` `path`, N lines ``, as
    `lanes lint` reads them): not those its prose names."""
    return set(re.findall(r"`([^`\n]+\.(?:lean|c|h))`, \d+ lines", trusted))


def claimed_files():
    """The files to mutate, each with the claims that rest on it: those `sources` gives for the
    modules under which LanesTests/Axioms/ gates a theorem TRUST.md gives as proved, without
    trusted code."""
    module_of = {}
    for gate in sorted(pathlib.Path("LanesTests/Axioms").glob("*.lean")):
        module = None
        in_gate = False
        for lineno, text in enumerate(gate.read_text().splitlines(), 1):
            if m := re.match(r"-- ([A-Z][\w.]*)$", text):
                module = m.group(1)
            elif re.match(r"-- Lanes\.", text):
                raise ValueError(f"{gate}:{lineno}: malformed module header: {text!r}")
            else:
                code = text.split("--", 1)[0]
                if not in_gate:
                    if m := re.match(r"\s*lanes_gate\s*\[(.*)", code):
                        in_gate = True
                        code = m.group(1)
                    else:
                        continue
                if in_gate:
                    if "]" in code:
                        body, _ = code.split("]", 1)
                        in_gate = False
                    else:
                        body = code
                    for part in body.split(","):
                        name = part.strip()
                        if name:
                            module_of[name] = module
    trusted = trusted_entries(pathlib.Path("TRUST.md").read_text())
    files = {}
    for text in pathlib.Path("TRUST.md").read_text().splitlines():
        for after in text.split("proved:")[1:]:
            after = re.split(r" (?:tested|checked|trusted|trusts|measured):", after)[0]
            for name in re.findall(r"`([^`]+)`", after):
                module = module_of.get(name)
                if not module or not module.startswith("Lanes."):
                    continue
                for path in sources(module):
                    if "/IO/" in path or path in trusted or not pathlib.Path(path).exists():
                        continue
                    claim = text.lstrip("- ").split(" proved:")[0]
                    files.setdefault(path, [])
                    if claim not in files[path]:
                        files[path].append(claim)
    return files


def is_top(text, depth):
    """Whether a line starts a declaration or a command at the top of a file."""
    return bool(text[:1].strip()) and depth == 0 and not text.startswith(
        ("|", "termination_by", "decreasing_by", "where"))


def states_prop(lines, start):
    """Whether the declaration from line `start` has a type that ends in `Prop`: a statement,
    which a mutant would change, not code a theorem is about."""
    header = []
    for k, text in enumerate(lines[start:start + 20]):
        if k and (text.lstrip().startswith("|") or is_top(text, 0)):
            break
        header.append(text.split("--")[0])
        if ":=" in text or text.rstrip().endswith(" where"):
            break
    head = " ".join(header).split(":=")[0]
    head = re.sub(r"\s+where\s*$", "", head)
    return bool(re.search(r"\bProp\s*$", head))


def mutants_in(path, lines):
    """The mutants of one file: (name, line index, new line, the first and last line of its
    declaration from 1)."""
    kind, depth, spans, start, found = None, 0, {}, 0, []
    for i, text in enumerate(lines + ["end"]):
        if is_top(text, depth):
            for k in range(start, i):
                spans[k] = (start + 1, i)
            m = DECLARATION.match(text)
            kind, start = (m.group(1) if m else None), i
            if kind in ("def", "abbrev") and states_prop(lines, i):
                kind = "prop"
        code = text.split("--")[0]
        inside = depth > 0 or "/-" in code
        depth += text.count("/-") - text.count("-/")
        if i == len(lines) or inside or kind not in ("def", "abbrev"):
            continue
        for what, pattern, new in OPERATORS:
            m = pattern.search(code)
            bound = "becomes" in what
            if not m or (bound and (i == start or re.search(r" : |∀|∃|→|↔", code[:m.start()]))):
                continue
            changed = code[:m.start()] + m.expand(new) + code[m.end():] + text[len(code):]
            found.append((f"{path}:{i + 1}: {what}", i, changed))
    return [(name, i, changed, spans[i]) for name, i, changed in found]


def generated():
    """The mutants against theorems: (name, path, line index, new line, the first and last
    line of its declaration from 1, the claims of its file)."""
    out = []
    for path, claims in sorted(claimed_files().items()):
        lines = pathlib.Path(path).read_text().splitlines()
        out += [(name, path, i, changed, span, claims)
                for name, i, changed, span in mutants_in(path, lines)]
    return out


def kind_at(path, number):
    """The kind of the declaration or command that holds line `number` (from 1) of `path`:
    `theorem`, `def`, ..., or `#` for a command such as `lanes_gate`."""
    try:
        lines = pathlib.Path(path).read_text().splitlines()
    except OSError:
        return None
    for text in reversed(lines[:number]):
        if text.startswith("#") or text.startswith("lanes_gate"):
            return "#"
        if m := DECLARATION.match(text):
            return m.group(1)
    return None


def verdict_generated(path, span, check=PROOFS):
    """How a mutant of `path` in the declaration `span` ends: `proved` when a theorem, an
    example or a gate stops building, `nobuild` when another definition does, `invalid` when its
    own declaration does, `error` when the build fails without a Lean error at a line or for a
    reason of the machine, and otherwise as the tests end (`verdict`)."""
    code, out = sh(check["build"], check["cwd"], check["build_limit_s"])
    if code is None:
        return "error", f"the build had not ended after {check['build_limit_s']} s"
    if code != 0:
        if code < 0 or code > 128:
            return "error", f"the build was stopped by a signal (code {code})"
        if infra := INFRASTRUCTURE.search(out):
            return "error", f"the build failed on the machine ({infra.group(0)})"
        places = [(p, int(n)) for p, n in LEAN_ERROR.findall(out)]
        if not places:
            errors = [t.strip() for t in out.splitlines() if "error" in t]
            return "error", ("the build failed with no Lean error at a line"
                             f" ({errors[0] if errors else 'nothing reported'})")
        if any(p == path and span[0] <= n <= span[1] for p, n in places):
            return "invalid", "its own declaration does not build"
        for p, n in places:
            if kind_at(p, n) in PROOF_KINDS:
                return "proved", f"{p}:{n} does not build"
        p, n = places[0]
        return "nobuild", f"{p}:{n}, a {kind_at(p, n) or 'declaration'}, does not build"
    return verdict(dict(check, build="true"))


def reusable(report, label, mutants):
    """A matching prefix from the same sources. Retry survivors as added proofs might kill them.
    Always retry hangs, crashes and errors. The workflow checks the source revision before downloading."""
    old = report["verdicts"]
    if (report["shard"] != label or report["of"] != len(mutants) or report["baseline"]
            or len(old) > len(mutants) or (report["done"] and len(old) != len(mutants))):
        sys.exit(f"cannot resume shard {label}: wrong shard, length or failed baseline")
    for verdict, (name, _, _, _, _, claims) in zip(old, mutants):
        if (verdict["name"] != name or verdict["claims"] != claims
                or verdict["how"] not in GENERATED_WORDS):
            sys.exit(f"cannot resume shard {label}: unexpected verdict at {name}")
    return {v["name"]: v for v in old
            if v["how"] in ("proved", "nobuild", "failed", "invalid")}


def added_proofs(changes):
    """Lean targets for a purely additive change to LanesTests. Any edit to an existing
    file (including an import or a gate) requires the ordinary full survivor check."""
    targets = []
    for change in changes.splitlines():
        match = re.fullmatch(r"A\t(LanesTests(?:/[A-Za-z][A-Za-z0-9_]*)+)\.lean", change)
        if not match:
            return []
        targets.append(match[1].replace("/", "."))
    return targets


def run_generated(args, value):
    """The mutants against theorems of a shard, until `--minutes` are spent."""
    mutants = generated()
    if "--shard" in value:
        i, n = shard(value["--shard"])
        mutants = mutants[i - 1::n]
    if "--list" in args:
        for name, path, *_ in mutants:
            more = " [and lanesCheck]" if check_of(path) is PROOFS_AND_CHECKS else ""
            print(name + more)
        print(f"{len(mutants)} mutants against theorems in {len(claimed_files())} files")
        return
    report = {"shard": value.get("--shard"), "baseline": [], "verdicts": [], "of": len(mutants),
              "done": False}

    def save():
        if "--json" in value:
            pathlib.Path(value["--json"]).write_text(json.dumps(report, indent=1) + "\n")

    previous = {}
    survivors = set()
    targets = []
    if "--resume" in value:
        old = json.loads(pathlib.Path(value["--resume"]).read_text())
        previous = reusable(old, report["shard"], mutants)
        survivors = {v["name"] for v in old["verdicts"] if v["how"] == "passed"}
        targets = os.environ.get("LANES_ADDED_PROOFS", "").split()
        if any(not re.fullmatch(r"LanesTests(?:\.[A-Za-z][A-Za-z0-9_]*)+", t) for t in targets):
            sys.exit("invalid added proof target")
        print(f"reusing {len(previous)} verdicts, checking {len(mutants) - len(previous)}", flush=True)
    base = PROOFS_AND_CHECKS if any(check_of(m[1]) is PROOFS_AND_CHECKS for m in mutants) else PROOFS
    how, word = verdict(base)
    print(f"baseline proofs: {word}", flush=True)
    if how != "passed":
        report["baseline"].append(f"proofs on the code as it is: {word}")
        save()
        sys.exit(1)
    end = time.monotonic() + 60 * float(value.get("--minutes", 1e9))
    finished = True
    for name, path, i, changed, span, claims in mutants:
        if name in previous:
            report["verdicts"].append(previous[name])
            continue
        if time.monotonic() > end:
            finished = False
            break
        file = pathlib.Path(path)
        lines = file.read_text().split("\n")
        with mutated(file, "\n".join(lines[:i] + [changed] + lines[i + 1:])):
            # Only new standalone modules differ. Run them against the actual mutant.
            # A failed build needs the normal classifier. It is never itself a kill.
            if targets and name in survivors and sh("lake build " + " ".join(targets))[0] == 0:
                how, word = "passed", "tests passed in prior run, added proofs still build"
            else:
                how, word = verdict_generated(path, span, check_of(path))
        report["verdicts"].append(dict(name=name, how=how, word=word, claims=claims))
        save()
        print(f"{GENERATED_WORDS[how]} {name}: {word}", flush=True)
    sh(base["build"])
    report["done"] = finished
    save()
    print(f"{len(report['verdicts'])} of {len(mutants)} run")


def collect_generated(args):
    """Prints what the shards found, the mutants nothing noticed with the claims of their
    files. Fails when a shard's report is missing or incomplete, on a baseline that did not
    pass, on an error of the run, and on a mutant that only hangs; never on a survivor."""
    if "--shards" not in args or args.index("--shards") + 1 == len(args):
        sys.exit("--collect-generated needs --shards n")
    k = args.index("--shards")
    shards = int(args[k + 1])
    files = args[:k] + args[k + 2:]
    counts, problems, unnoticed, total, seen = {}, [], [], 0, {}
    for f in files:
        data = json.loads(pathlib.Path(f).read_text())
        label = data.get("shard") or "1/1"
        if label in seen:
            problems.append(f"TWICE    shard {label}: in {seen[label]} and {f}")
        seen[label] = f
        if label.partition("/")[2] != str(shards):
            problems.append(f"UNKNOWN  shard {label} in {f}: the run has {shards} shards")
        problems += [f"BASELINE {b}" for b in data["baseline"]]
        if not data.get("done") and not data["baseline"]:
            problems.append(f"UNFINISHED shard {label}: its report ends after "
                            f"{len(data['verdicts'])} of {data['of']} mutants")
        total += data["of"]
        for v in data["verdicts"]:
            counts[v["how"]] = counts.get(v["how"], 0) + 1
            if v["how"] in ("passed", "hung", "crashed"):
                unnoticed.append(v)
            if v["how"] == "error":
                problems.append(f"ERROR    {v['name']}: {v['word']}")
    problems += [f"MISSING  shard {i}/{shards}: no report" for i in range(1, shards + 1)
                 if f"{i}/{shards}" not in seen]
    for v in unnoticed:
        print(f"{GENERATED_WORDS[v['how']]} {v['name']}: {v['word']}")
        for claim in v["claims"]:
            print(f"    rests on it: {claim[:160]}")
    for problem in problems:
        print(problem)

    def n(how):
        return counts.get(how, 0)
    if n("hung"):
        print(f"{n('hung')} only hang, named above as HUNG: each is a theorem or a test to write")
    print(f"mutants against theorems: {sum(counts.values())} of {total} run; "
          f"{n('proved')} killed by a proof, {n('nobuild')} by another definition that no "
          f"longer builds, {n('failed')} by a test, {n('passed')} survived, {n('hung')} only "
          f"hang, {n('crashed')} only crash, {n('invalid')} invalid, {n('error')} errors of the run")
    sys.exit(1 if problems or n("hung") else 0)


WORDS = {
    "failed": "killed  ", "nobuild": "killed  ", "crashed": "CRASHED ", "hung": "HUNG    ",
    "passed": "SURVIVED", "stale": "STALE   ", "missing": "MISSING ", "error": "ERROR   ",
}
FAILING = ("passed", "hung", "crashed", "error", "stale", "missing")
GENERATED_WORDS = dict(WORDS, proved="proved  ", nobuild="killed  ", invalid="invalid ",
                       error="ERROR   ")


def sh(cmd, cwd=".", limit_s=1800):
    """The exit code and output of `cmd`; the code is `None` if it did not end in time. The
    command has a process group of its own, and what it started and left running is killed
    with it: a test that fails early may leave the processes it spawned."""
    with tempfile.TemporaryFile(mode="w+") as out:
        proc = subprocess.Popen(cmd, shell=True, cwd=cwd, start_new_session=True,
                                stdout=out, stderr=subprocess.STDOUT)
        code = None
        try:
            code = proc.wait(timeout=limit_s)
        except subprocess.TimeoutExpired:
            pass
        finally:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
        out.seek(0)
        return code, out.read()


def stop_on_signals():
    """A run that is stopped (SIGTERM, SIGHUP, as a cancelled job is) ends as on an exception,
    so the file it mutated is written back and the check it started is killed."""
    def stop(signum, frame):
        raise SystemExit(128 + signum)
    for s in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, stop)


@contextlib.contextmanager
def mutation_cache():
    """Keep the baseline cache, but drop each mutant's unique artifacts (including linked
    executables) when its check ends. Lake also links the current outputs into .lake/build.
    Stay on the checkout's filesystem so Lake can use hard links."""
    previous = os.environ.get("LAKE_CACHE_DIR")
    with tempfile.TemporaryDirectory(dir=pathlib.Path.cwd(), prefix=".lanes-mutant-") as cache:
        try:
            os.environ["LAKE_CACHE_DIR"] = cache
            yield
        finally:
            if previous is None:
                os.environ.pop("LAKE_CACHE_DIR", None)
            else:
                os.environ["LAKE_CACHE_DIR"] = previous


@contextlib.contextmanager
def mutated(file, text):
    """`file` holds `text` inside the block, and its own text again after it, however the
    block ends; a signal that arrives while the text is written back waits for it."""
    source = file.read_text()
    try:
        file.write_text(text)
        with mutation_cache():
            yield
    finally:
        stopping = {signal.SIGTERM, signal.SIGHUP, signal.SIGINT}
        signal.pthread_sigmask(signal.SIG_BLOCK, stopping)
        try:
            file.write_text(source)
        finally:
            signal.pthread_sigmask(signal.SIG_UNBLOCK, stopping)


def verdict(check):
    """How the check ends on the code as it now is, and a word about it."""
    code, out = sh(check["build"], check["cwd"], check.get("build_limit_s", 1800))
    if code is None:
        return "error", f"the build had not ended after {check.get('build_limit_s', 1800)} s"
    if code != 0:
        if code < 0 or code > 128:
            return "error", f"the build was stopped by a signal (code {code})"
        if infra := INFRASTRUCTURE.search(out):
            return "error", f"the build failed on the machine ({infra.group(0)})"
        errors = [line.strip() for line in out.splitlines() if "error:" in line]
        return "nobuild", f"does not build ({errors[0] if errors else 'no error reported'})"
    code, out = sh(check["run"], check["cwd"], check["limit_s"])
    # `FAIL (test) name`, as `Testing.report` prints it, or `FAIL name`.
    failed = [re.sub(r"^\(\w+\) ", "", line[5:]) for line in out.splitlines()
              if line.startswith("FAIL ")]
    hung = [name for name in failed if HUNG_GROUP.search(name)]
    asserted = [name for name in failed if ": threw " not in name and name not in hung]
    if asserted:
        more = f", and {len(failed) - 1} more" if len(failed) > 1 else ""
        hang = f"; the run then hung past {check['limit_s']} s" if code is None else ""
        hang = hang or (f"; {hung[0]}" if hung else "")
        return "failed", f"FAIL {asserted[0]}{more}{hang}"
    if code is None:
        return "hung", f"no test failed and the run had not ended after {check['limit_s']} s"
    if hung:
        return "hung", f"no test failed and a group of tests did not end ({hung[0]})"
    if failed:
        return "crashed", f"no test failed and one threw ({failed[0]})"
    if code != 0:
        return "crashed", f"no test failed and the run ended with code {code}"
    return "passed", "every test passed"


def line(name, check, how, word):
    by = "" if check == "lanesTest" else f" [{check}]"
    return f"{WORDS[how]} {name}{by}: {word}"


def summary(counts, not_run):
    def n(how):
        return counts.get(how, 0)
    missing = f", {n('missing')} missing" if n("missing") else ""
    errors = f", {n('error')} errors of the run" if n("error") else ""
    return (f"{n('failed')} killed by a test that fails, {n('nobuild')} do not build, "
            f"{n('hung')} only hang, {n('crashed')} only crash, {n('passed')} survived, "
            f"{n('stale')} stale{missing}{errors}; {not_run} not run")


def shard(arg):
    """`i/n` as the pair (i, n), with 1 ≤ i ≤ n."""
    i, _, n = arg.partition("/")
    try:
        i, n = int(i), int(n)
    except ValueError:
        sys.exit(f"--shard takes i/n, not {arg}")
    if not 1 <= i <= n:
        sys.exit(f"--shard {arg}: i must be from 1 to n")
    return i, n


def collect(files, entries):
    """Exits as the gate does on the verdicts in `files`, which must hold each mutant once."""
    verdicts, problems = {}, []
    for f in files:
        data = json.loads(pathlib.Path(f).read_text())
        problems += [f"BASELINE {b}" for b in data["baseline"]]
        for v in data["verdicts"]:
            if v["name"] in verdicts:
                problems.append(f"TWICE    {v['name']}: in more than one shard")
            verdicts[v["name"]] = v
    counts = {}
    for name, _, _, _, check in entries:
        v = verdicts.pop(name, None)
        how, word = (v["how"], v["word"]) if v else ("missing", "in the verdicts of no shard")
        counts[how] = counts.get(how, 0) + 1
        print(line(name, check, how, word))
    problems += [f"UNKNOWN  {name}: not a mutant of this list" for name in verdicts]
    for problem in problems:
        print(problem)
    print(summary(counts, 0))
    sys.exit(1 if problems or any(counts.get(how) for how in FAILING) else 0)


def main():
    args = sys.argv[1:]
    if {"--help", "-h"} & set(args):
        print(__doc__.strip())
        return
    entries = [(m[0], m[1], m[2], m[3], m[4] if len(m) > 4 else "lanesTest") for m in MUTANTS]
    if "--collect" in args:
        collect(args[args.index("--collect") + 1:], entries)
    if "--collect-generated" in args:
        collect_generated(args[args.index("--collect-generated") + 1:])
    stop_on_signals()
    value = {}
    for flag in ("--shard", "--json", "--minutes", "--resume"):
        if flag in args:
            k = args.index(flag)
            if k + 1 == len(args):
                sys.exit(f"{flag} needs a value")
            value[flag] = args.pop(k + 1)
    known = ("--all", "--list", "--shard", "--json", "--generated", "--minutes", "--resume")
    unknown = [a for a in args if a.startswith("-") and a not in known]
    if unknown:
        sys.exit(f"unknown option {unknown[0]}: see --help")
    if "--generated" in args:
        return run_generated(args, value)
    if "--resume" in value:
        sys.exit("--resume needs --generated")
    wanted = [a for a in args if not a.startswith("--")]
    if wanted:
        chosen = [m for m in entries if any(w in m[0] for w in wanted)]
    else:
        chosen = [m for m in entries if {"--all", "--list"} & set(args) or m[4] == "lanesTest"]
    if "--shard" in value:
        i, n = shard(value["--shard"])
        chosen = chosen[i - 1::n]
    if not chosen:
        sys.exit("no mutant is chosen")
    if "--list" in args:
        for name, path, _, _, check in chosen:
            print(f"{name}\n    {path}, must fail {check}")
        print(f"{len(chosen)} mutants")
        return
    report = {"shard": value.get("--shard"), "baseline": [], "verdicts": []}

    def save():
        if "--json" in value:
            pathlib.Path(value["--json"]).write_text(json.dumps(report, indent=1) + "\n")

    for check in dict.fromkeys(m[4] for m in chosen):
        how, word = verdict(CHECKS[check])
        print(f"baseline {check}: {word}", flush=True)
        if how != "passed":
            report["baseline"].append(f"{check} on the code as it is: {word}")
            save()
            sys.exit(1)
    counts = {}
    for name, path, old, new, check in chosen:
        file = pathlib.Path(path)
        source = file.read_text()
        if source.count(old) != 1:
            how, word = "stale", f"the text to change is not in {path} exactly once"
        else:
            with mutated(file, source.replace(old, new)):
                how, word = verdict(CHECKS[check])
        counts[how] = counts.get(how, 0) + 1
        report["verdicts"].append(dict(name=name, path=path, check=check, how=how, word=word))
        save()
        print(line(name, check, how, word), flush=True)
    save()
    sh("lake build lanesTest")
    print(summary(counts, len(entries) - len(chosen)))
    sys.exit(1 if any(counts.get(how) for how in FAILING) else 0)


if __name__ == "__main__":
    main()
