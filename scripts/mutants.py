#!/usr/bin/env python3
"""Mutation gate for trusted code.

Each mutant below breaks one duty of a file listed in TRUSTED.md. A check must fail on every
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

This is a list of known ways to break trusted code, each caught. It is not a measure of what
the tests cover: each row of TRUSTED.md says what its tests check and what they do not.

Mutants against theorems (rule 5.10 of AGENTS.md) are not listed: they are made from the text.

    python3 scripts/mutants.py --generated --list
    python3 scripts/mutants.py --generated --shard 1/8 --minutes 150 --json g1.json
    python3 scripts/mutants.py --collect-generated --shards 8 g*.json

A file is mutated when a theorem that docs/CLAIMS.md gives as proved is gated under its module
in Tests/Axioms/, and it is not trusted code. The theorems of `WireSound` rest on `Wire.lean`,
and those of `Db.Sound` on the modules of Lanes that `Db/Sound.lean` imports, outside the proof
layer. In each `def` or `abbrev` of it whose type does not end in `Prop` (a statement, not code),
a line that does the work is changed: a record update is dropped (`{ s with a := b }` becomes
`s`), a `.push`, `.erase` or `.insert` is dropped, or a bound moves by one (`≤` becomes `<`, and
back). Only the first place on a line that an operator fits is changed. The check is `lake
build`, which builds every proof and gate, then `lanesTest`, and for a file of `Lanes/Check/`
also `lanesCheck`. Each mutant ends as one of these:

- proved: `lake build` stopped with a Lean error at a line of a `theorem`, a `lemma`, an
  `example` or a command such as a gate's `#print axioms`.
- killed: a Lean error at a line of another definition only, or a test that failed.
- invalid: a Lean error inside the mutated declaration itself. It is no mutant.
- ERROR: the build did not end in time, was stopped by a signal, failed on the machine (a full
  disk, memory), or failed with no Lean error at a line (a linker error). It is an error of the
  run and is never counted as a kill.
- SURVIVED, HUNG, CRASHED: as above. A survivor is a line no theorem and no test notices; it is
  printed with the claims that rest on its file.

`--minutes` stops a shard when its time is spent, and the report says how many of the mutants
were run. `--collect-generated` fails when the report of one of the `--shards` is missing or
did not finish, on a baseline that did not pass, and on an error; never on a survivor. A run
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
    # The runtime shell. The sites are its duties that TRUSTED.md names and that a change to how a
    # step runs should leave alone (booting, the ledger, release, stop, the timers' thread, the
    # record's lock); a mutant whose text moves is reported STALE, and is refreshed here.
    ("runtime: what booting puts out is not handed over", "Lanes/Runtime/IO/Shell.lean",
     "    handOver rt.config.log onOutput c.outputs\n    rt.ledgerDo fun l => ((), { l with timers",
     "    rt.ledgerDo fun l => ((), { l with timers"),
    ("runtime: tryInput takes an input past the inbox's capacity", "Lanes/Runtime/IO/Shell.lean",
     "(Sched.Ledger.offer rt.capacity rt.highWater)",
     "(Sched.Ledger.offer (rt.capacity + 1) rt.highWater)"),
    ("runtime: an inbox of no capacity takes nothing", "Lanes/Runtime/IO/Shell.lean",
     "  max 1 rt.config.inboxCapacity", "  rt.config.inboxCapacity"),
    ("runtime: stop ends the workers before every input taken has reached its actor",
     "Lanes/Runtime/IO/Shell.lean",
     "if ← rt.stopping.get then return (← rt.ledger.get).inputs == 0",
     "if ← rt.stopping.get then return true"),
    ("runtime: stop tells a caller waiting for idle that the system is idle",
     "Lanes/Runtime/IO/Shell.lean",
     "  for p in idle do p.resolve false\n  rt.stopping.set true",
     "  for p in idle do p.resolve true\n  rt.stopping.set true"),
    ("runtime release: an actor at rest is never released", "Lanes/Runtime/IO/Shell.lean",
     "let rest := !keep && !q", "let rest := false && !q"),
    ("runtime release: an actor is released whatever its state", "Lanes/Runtime/IO/Shell.lean",
     "s.cell.timers.isEmpty\n        && (sys.actor i).fresh s.cell.state", "s.cell.timers.isEmpty"),
    ("runtime release: an actor with a timer pending is released", "Lanes/Runtime/IO/Shell.lean",
     "&& s.cell.up && s.cell.timers.isEmpty\n", "&& s.cell.up\n"),
    ("runtime: the messages a step sends are pushed last first", "Lanes/Runtime/IO/Shell.lean",
     "for e in c.sends do rt.pushTo w e.dst", "for e in c.sends.reverse do rt.pushTo w e.dst"),
    ("runtime: the timers' thread sleeps three seconds past the next timer",
     "Lanes/Runtime/IO/Shell.lean",
     "rt.timer.parkAtMost (first.deadline_ms - now)",
     "rt.timer.parkAtMost (first.deadline_ms - now + 3000)"),
    ("runtime: a timer due before the others does not wake the timers' thread",
     "Lanes/Runtime/IO/Shell.lean",
     "(a.minKey?.all (fun k => compare key k == .lt), a.insert key ⟨i, msg, due⟩)",
     "(a.minKey?.isNone, a.insert key ⟨i, msg, due⟩)"),
    ("runtime: an input is recorded after it is pushed, outside the record's lock",
     "Lanes/Runtime/IO/Shell.lean",
     "      rt.recording.lock\n      rt.record [.input x]\n      rt.pushTo w i (.msg none msg)\n"
     "      rt.recording.unlock",
     "      rt.pushTo w i (.msg none msg)\n      rt.recording.lock\n      rt.record [.input x]\n"
     "      rt.recording.unlock"),
    ("kernel release: an actor is never released", "Lanes/Runtime/Kernel.lean",
     "    { k with cells := k.cells.erase i }\n  else k", "    k\n  else k"),
    ("kernel release: an actor with a timer pending is released", "Lanes/Runtime/Kernel.lean",
     "if (sys.actor i).fresh c.state && c.up && c.timers.isEmpty then",
     "if (sys.actor i).fresh c.state && c.up then"),
    ("kernel release: an actor is released whatever its state", "Lanes/Runtime/Kernel.lean",
     "if (sys.actor i).fresh c.state && c.up && c.timers.isEmpty then",
     "if c.up && c.timers.isEmpty then"),
    ("parker: a timed park sleeps three seconds past its time", "Lanes/Runtime/IO/Park.lean",
     "Parker.parkFor p true (min ms 3600000).toUInt32",
     "Parker.parkFor p true (min (ms + 3000) 3600000).toUInt32"),
    ("parker: a timed park waits three seconds more in C", "native/lanes.c",
     "            t.tv_sec += ms / 1000;\n", "            t.tv_sec += ms / 1000 + 3;\n"),
    ("clock: a time before one given, or before the floor, is handed out",
     "Lanes/Outside/IO/Clock.lean",
     "(max last wall, max last wall)", "(max last wall, wall)"),
    ("file system: a write at an offset is appended", "Lanes/Outside/IO/FileSystem.lean",
     "writeAt (pathOf root p).toString false offset.toUInt64 bytes",
     "writeAt (pathOf root p).toString true 0 bytes"),
    ("file system: a path through a file is read as a directory", "Lanes/Outside/IO/FileSystem.lean",
     "  | .inappropriateType _ 20 _ => .notDir", "  | .inappropriateType _ 20 _ => .isDir"),
    ("http: the runtime is left running when the port is taken", "Lanes/Web/IO/Server.lean",
     "      if let some runtime := runtime then runtime.stop\n      throw e", "      throw e"),
    ("http: a connection's deadline is never acted on", "Lanes/Web/IO/Server.lean",
     "        if t ≤ now then c.tell .alarm", "        if t ≤ now && false then c.tell .alarm"),
    ("http: every answer goes to the first request of its connection", "Lanes/Web/IO/Server.lean",
     "react ctx line loop (.answered seq (match", "react ctx line loop (.answered 0 (match"),
    ("http: no bound on connections", "Lanes/Web/IO/Server.lean",
     "c.count.admit config.connections_max", "c.count.admit (config.connections_max + 1)"),
    ("http: a connection is closed at once, with what the client still sends unread",
     "Lanes/Web/IO/Transport.lean",
     "    try socket.shutdown catch _ => pure ()\n    let drain",
     "    socket.close\n    let drain"),
    ("http: stop does not tell the open connections", "Lanes/Web/IO/Server.lean",
     "  for (_, c) in alive do c.tell (.conn .stop)", "  for (_, _) in alive do pure ()"),
    ("http: what the connection asks for is done last first", "Lanes/Web/IO/Server.lean",
     "  let mut loop := { loop with conn }\n  let mut todo := actions\n",
     "  let mut loop := { loop with conn }\n  let mut todo := actions.reverse\n"),
    ("http stream: the head of a request that streams is not kept, so its pieces are refused",
     "Lanes/Web/IO/Server.lean", "          | some id => (seq, id) :: heads", "          | some _ => heads"),
    ("http stream: a piece is not tagged with its head", "Lanes/Web/IO/Server.lean",
     """(.conn (.took seq index r))
        match loop.heads.lookup seq with
        | some id => discard <| ctx.submitStream (Stream.tag request id) reply""",
     """(.conn (.took seq index r))
        match loop.heads.lookup seq with
        | some _ => discard <| ctx.submitStream request reply"""),
    ("http stream: a piece's answer goes to the piece before", "Lanes/Web/IO/Server.lean",
     "(.conn (.took seq index r))", "(.conn (.took seq (index - 1) r))"),
    ("http stream: a pull's answer goes to the next pull", "Lanes/Web/IO/Server.lean",
     "(.conn (.pulled seq index r))", "(.conn (.pulled seq (index + 1) r))"),
    ("http stream: the connection is never told that what it wrote was sent",
     "Lanes/Web/IO/Server.lean",
     "if loop.switched then reactProto ctx line loop .sent else react ctx line loop .sent",
     "if loop.switched then reactProto ctx line loop .sent else return loop"),
    ("http stream: a time to look again that is no deadline is not acted on",
     "Lanes/Web/IO/Server.lean",
     "(Conn.earlier (conn.wakeAt ctx.conn) (loop.proto.bind up.wakeAt))",
     "(loop.proto.bind up.wakeAt)"),
    ("http stream: a stream to a client that sent Connection: close is not read for its end",
     "Lanes/Web/Http/Conn.lean",
     "  !c.reading && match c.slots with\n    | .stream _ :: _ => true",
     "  false && match c.slots with\n    | .stream _ :: _ => true"),
    ("http stream: a stream that opens after stop goes on until the client leaves",
     "Lanes/Web/Http/Conn.lean",
     "(seq - c.written) (if c.ending then slot.stop c.date else slot) }",
     "(seq - c.written) slot }"),
    ("http stream: the loop reads a connection only while it reads requests",
     "Lanes/Web/IO/Server.lean",
     "  if conn.wantsInput ctx.conn && loop.reading.isNone then",
     "  if conn.wantsInput ctx.conn && conn.reading && loop.reading.isNone then"),
    ("http client: a stream of events is read past its deadline", "Lanes/Web/IO/Client.lean",
     "(Async.within timeout_ms (try read catch _ => pure ()))",
     "(some <$> (try read catch _ => pure ()))"),
    ("http client: no deadline", "Lanes/Web/IO/Client.lean",
     "(← Async.within config.timeout_ms attempt)", "(← some <$> attempt)"),
    ("deadline: the work is given five times its time", "Lanes/Lib/Net/IO/Deadline.lean",
     "Std.Async.sleep (.ofNat timeout_ms)", "Std.Async.sleep (.ofNat (timeout_ms * 5))"),
    ("http client: the socket of a call given up on is left open", "Lanes/Web/IO/Client.lean",
     "  finally socket.close", "  finally pure ()"),
    ("http client: the Host header leaves out a port that is not the scheme's",
     "Lanes/Web/IO/Client.lean",
     "  else call.host ++ \":\" ++ toString call.port", "  else call.host"),
    ("http client: the answer to a HEAD is read as if it had a body", "Lanes/Web/IO/Client.lean",
     "if call.headOnly then Response.readHead", "if false then Response.readHead"),
    ("s3: the answer is taken from another operation", "Lanes/Services/S3/IO/Client.lean",
     "(← Client.exchange call config).map (interpret op)",
     "(← Client.exchange call config).map (interpret .list)"),
    ("s3 handler: a call waits the client's timeout, not its deadline",
     "Lanes/Services/S3/IO/Client.lean",
     "{ config with timeout_ms := min config.timeout_ms call.deadline_ms }", "config"),
    ("s3 handler: a call waits its deadline, not the client's shorter timeout",
     "Lanes/Services/S3/IO/Client.lean", "min config.timeout_ms call.deadline_ms", "call.deadline_ms"),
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
    ("postgres client: verifyFull checks the chain only", "Lanes/Services/Postgres/IO/Client.lean",
     "    | .verifyFull => Tls.Session.start cfg.trust name [\"postgresql\"]",
     "    | .verifyFull => Tls.Session.startChain cfg.trust name [\"postgresql\"]"),
    ("postgres client: after the handshake, bytes are sent in the clear",
     "Lanes/Services/Postgres/IO/Client.lean",
     "  | some t => t.write bytes; s.flush t",
     "  | some _ => some <$> s.socket.native.send #[bytes]"),
    ("postgres client: a request has no deadline", "Lanes/Services/Postgres/IO/Client.lean",
     "  | .go watcher => if watcher then Deadline.watch s.watch (discard s.socket.close.toBaseIO)",
     "  | .go _ => pure ()", "postgres"),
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
     "        converseTls socket address request (← Tls.Session.start config.trust call.host) read",
     "        converse socket address request read"),
    ("https client: the end of the connection is taken for the server's close_notify",
     "Lanes/Web/IO/Client.lean",
     "read received (← session.closed) then",
     "read received ((← session.closed) || arrived.isNone) then"),
    ("tls server: TLS 1.2 suites are not limited to forward-secret AEAD ones", "native/tls.c",
     '"ECDHE-ECDSA-AES128-GCM-SHA256:ECDHE-RSA-AES128-GCM-SHA256:"', '"ALL:"'),
    ("tls server: no ALPN protocol is chosen", "native/tls.c",
     "    SSL_CTX_set_alpn_select_cb(ctx, lanes_tls_select, NULL);\n", ""),
    ("tls server: a client that offers no protocol the server speaks is served", "native/tls.c",
     "        return SSL_TLSEXT_ERR_ALERT_FATAL;", "        return 3;"),
    ("tls server: ServerConfig.tls is ignored", "Lanes/Web/IO/Server.lean",
     "  let identity ← config.tls.mapM fun tls => do",
     "  let identity ← (none : Option TlsConfig).mapM fun tls => do"),
    ("tls server: what is written is sent in the clear", "Lanes/Web/IO/Transport.lean",
     "  | some m => locked m fun s => do\n    s.write bytes\n    flush w.socket s",
     "  | some _ => w.socket.native.send #[bytes]"),
    ("tls server: a connection ends without close_notify", "Lanes/Web/IO/Transport.lean",
     "      s.shutdown\n", ""),
    ("tls server: what the session gave is not sent at the end, so a refused client is not "
     "told why", "Lanes/Web/IO/Transport.lean",
     "      s.shutdown\n      discard <| flush w.socket s", "      s.shutdown"),
    ("tls server: reloadTls reads the files and keeps the identity it had",
     "Lanes/Web/IO/Server.lean",
     "    current.set (← Tls.Identity.load tls.cert tls.key)",
     "    discard <| Tls.Identity.load tls.cert tls.key"),
    ("tls server: SIGHUP reloads nothing", "Lanes/Web/IO/Server.lean",
     "    try server.reloadTls\n", "    try pure ()\n"),
    ("signature: every signature checks", "native/verify.c",
     "        ok = ctx && EVP_DigestVerifyInit(", "        ok = 1 || EVP_DigestVerifyInit("),
    ("signature: an ECDSA signature is handed over as JWS writes it, not as DER",
     "Lanes/Lib/Crypto/PublicKey.lean",
     "    if sig.size == 64 then\n      some ⟨",
     "    if sig.size == 64 then some sig else if false then\n      some ⟨"),
    ("jose: a key checks a signature of the other algorithm", "Lanes/Web/Auth/Jose.lean",
     "    | .es256, .p256 .. => true\n    | _, _ => false", "    | .es256, .p256 .. => true\n    | _, _ => true"),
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
    ("oauth: a ticket is read without its tag", "Lanes/Web/Auth/OAuth.lean",
     "(Auth.verify (.of key) \"sign-in\" (now_ms / 1000) cookie).bind read",
     "((Auth.fields cookie).map (·.2.2)).bind read"),
    ("oauth: a state accepted is not used up", "Lanes/Web/Auth/OAuth.lean",
     "    else (⟨raised, (t.state, t.expires_ms) :: kept⟩, .ok ())",
     "    else (⟨raised, kept⟩, .ok ())"),
    ("oauth: a full set drops states without raising the floor", "Lanes/Web/Auth/OAuth.lean",
     "    let raised := (live.drop (limit - 1)).foldr (fun e m => max e.2 m) floor",
     "    let raised := floor"),
    ("oauth: a sign-in that has expired is accepted", "Lanes/Web/Auth/OAuth.lean",
     "    else if t.expires_ms ≤ now_ms then .error .expired",
     "    else if false then .error .expired"),
    ("oauth: a JWK Set is fetched for every unknown kid", "Lanes/Web/Auth/OAuth.lean",
     "    else if t + settings.minRefresh_ms ≤ now_ms then .fetch", "    else if true then .fetch"),
    ("oauth: the code enters the system", "Lanes/Web/Auth/OAuth.lean",
     "  { r with query := [], headers := r.headers ++", "  { r with headers := r.headers ++"),
    ("sign-in: identity headers a client sends are let in", "Lanes/Web/IO/SignIn.lean",
     "  let r := strip r\n", "  let r := r\n"),
    ("sign-in: the state of a sign-in done is not claimed", "Lanes/Web/IO/SignIn.lean",
     "          let (u, claimed) := u.claim limit later t\n          (claimed, u)",
     "          let (_, claimed) := u.claim limit later t\n          (claimed, u)"),
    ("server: the work a request needs before it enters is not done", "Lanes/Web/IO/Server.lean",
     "        | .ok (.ok request) => discard <| hand request fun _ => answer",
     "        | .ok (.ok _) => discard <| hand request fun _ => answer"),
    ("direct: a call is made for a request the gate refused", "Lanes/Web/IO/Server.lean",
     "      for act in acts do\n        if let .forward x := act then run x receive",
     "      if let .ok x := bridge.decode id request then run x receive"),
    ("direct: a call's result is given to the gate under another call's id",
     "Lanes/Web/IO/Store.lean",
     "Direct.replied bridge { id := c.id, result }",
     "Direct.replied bridge { id := c.id + 1, result }"),
    ("direct: a call that ends on another task is not answered", "Lanes/Web/IO/Store.lean",
     "      | .ofTask task => discard <| BaseIO.mapTask (t := task) (sync := true) finish",
     "      | .ofTask _ => pure ()"),
    ("ops: readiness stays 200 through a drain", "Lanes/Web/IO/Ops.lean",
     "stopping := probe.stopping || (← ops.draining.get) }", "stopping := probe.stopping }"),
    ("ops: a connection refused at the bound is not counted", "Lanes/Web/IO/Ops.lean",
     "  if ops.config.counting then ops.stats.modify (·.refuse)",
     "  if false then ops.stats.modify (·.refuse)"),
    ("ops: the metrics page leaves out what the configuration reads", "Lanes/Web/IO/Ops.lean",
     "gauges ++ (← ops.config.metrics))", "gauges)"),
    ("ops: the metrics page is shown to a peer elsewhere, as to the loopback address",
     "Lanes/Web/IO/Ops.lean",
     "    match route? config peer request with",
     "    match route? config (Ip.parse \"127.0.0.1\") request with"),
    ("ops: an operator's request is also handed on to the system", "Lanes/Web/IO/Ops.lean",
     "      finish (Ops.answer endpoint (← ops.health probe) page)",
     "      submit request fun _ => pure ()\n      finish (Ops.answer endpoint (← ops.health probe) page)"),
    ("ops: a request id of any length is taken from the client", "Lanes/Web/IO/Ops.lean",
     "(RequestId.accept? config.requestIdMax)", "(RequestId.accept? (config.requestIdMax + 1000))"),
    ("ops: the response is not tagged with its request id", "Lanes/Web/IO/Ops.lean",
     "      answer (if config.requestIds then RequestId.tag id response else response)",
     "      answer response"),
    ("ops: every new request id is the same", "Lanes/Web/IO/Ops.lean",
     "  | .ok bytes => return RequestId.ofBytes bytes.data.toList",
     "  | .ok _ => return RequestId.ofBytes (List.replicate 8 0)"),
    ("aws credentials: a fetch waits the client's timeout, not its own deadline",
     "Lanes/Services/Aws/IO/Credentials.lean",
     "Client.exchange call { client with timeout_ms := min client.timeout_ms left }",
     "Client.exchange call client"),
    ("aws credentials: a fetch waits its deadline, not the client's shorter timeout",
     "Lanes/Services/Aws/IO/Credentials.lean", "min client.timeout_ms left", "left"),
    ("aws credentials: a fetch's deadline is not counted from its start",
     "Lanes/Services/Aws/IO/Credentials.lean",
     "    let left := deadline_ms - ((← IO.monoMsNow) - start)", "    let left := deadline_ms"),
    ("aws credentials: read hands out credentials past their expiry",
     "Lanes/Services/Aws/IO/Credentials.lean",
     "  return Refresh.current p.config (← p.state.get) (← nowMs)",
     "  return (← p.state.get).held.map (·.creds)"),
    ("aws credentials: what is signed with gets credentials past their expiry",
     "Lanes/Services/Aws/IO/Credentials.lean",
     "  return (Refresh.currentHeld p.config (← p.state.get) (← nowMs)).map fun h =>",
     "  return (← p.state.get).held.map fun h =>"),
    ("aws credentials: a provider stopped goes on fetching", "Lanes/Services/Aws/IO/Credentials.lean",
     "      if ← p.stopped.get then break", "      if false then break"),
    ("ses: a message is sent with no credentials", "Lanes/Services/Aws/IO/Ses.lean",
     "  let some creds ← creds.read | return none",
     "  let creds := (← creds.read).getD { accessKeyId := \"\", secretAccessKey := ⟨\"\"⟩ }"),
    ("ses: every message is sent twice", "Lanes/Services/Aws/IO/Ses.lean",
     "  return (← Client.exchange (call e creds (← SigV4.now) m) config).map interpret",
     "  discard <| Client.exchange (call e creds (← SigV4.now) m) config\n"
     "  return (← Client.exchange (call e creds (← SigV4.now) m) config).map interpret"),
    ("ses handler: a send waits the client's timeout, not the call's deadline",
     "Lanes/Services/Aws/IO/Ses.lean",
     "{ config with timeout_ms := min config.timeout_ms call.deadline_ms }", "config"),
    ("ses handler: a send waits the call's deadline, not the client's shorter timeout",
     "Lanes/Services/Aws/IO/Ses.lean", "min config.timeout_ms call.deadline_ms", "call.deadline_ms"),
    ("ses handler: an answer goes to the next call", "Lanes/Services/Aws/IO/Ses.lean",
     "rt.tryInput (port.reply call.id (match answer with",
     "rt.tryInput (port.reply (call.id + 1) (match answer with"),
    ("ses outbox: an attempt waits the client's timeout, not its deadline",
     "Lanes/Services/Aws/IO/Ses.lean",
     "exchange e creds (render work) { config with timeout_ms := min config.timeout_ms deadline_ms }",
     "exchange e creds (render work) config"),
    ("ses outbox: an attempt waits its deadline, not the client's shorter timeout",
     "Lanes/Services/Aws/IO/Ses.lean", "min config.timeout_ms deadline_ms", "deadline_ms"),
    ("sign: SHA-256 whatever hash is asked", "native/sign.c",
     "sha256 ? EVP_sha256() : EVP_sha1()", "EVP_sha256()"),
    ("sign: ECDSA takes a random nonce, not RFC 6979's", "native/sign.c",
     "(!rfc6979 || EVP_PKEY_CTX_ctrl_str(pctx, \"nonce-type\", \"1\") > 0)", "1"),
    ("sign: half the message is signed", "native/sign.c",
     "lean_sarray_cptr(msg),\n                           lean_sarray_size(msg)) == 1",
     "lean_sarray_cptr(msg),\n                           lean_sarray_size(msg) / 2) == 1"),
    ("jobs http: the job's id is not sent", "Lanes/Web/IO/Jobs.lean",
     "Http.Client.exchange (call.keyed s!\"{keyPrefix}{id}\" header)",
     "Http.Client.exchange call"),
    ("jobs http: the job's id is sent beside a key the call had", "Lanes/Web/IO/Client.lean",
     "  if (headerValue? call.request.headers header).isSome then call",
     "  if false then call"),
    ("jobs http: an attempt waits the client's timeout, not its deadline", "Lanes/Web/IO/Jobs.lean",
     "{ config with timeout_ms := min config.timeout_ms deadline_ms }", "config"),
    ("jobs http: an attempt waits its deadline, not the client's shorter timeout",
     "Lanes/Web/IO/Jobs.lean", "min config.timeout_ms deadline_ms", "deadline_ms"),
    ("postgres pool: a client whose deadline passed is not told to the policy",
     "Lanes/Services/Postgres/IO/Pool.lean",
     "  if waited.isNone then p.tell (.expire client)", "  if false then p.tell (.expire client)"),
    ("postgres pool: a connection handed back broken is taken as reusable",
     "Lanes/Services/Postgres/IO/Pool.lean",
     "  p.tell (.checkin conn (← s.conn.get).reusable)", "  p.tell (.checkin conn true)", "postgres"),
    ("postgres store: a result goes to another call", "Lanes/Services/Postgres/IO/Db.lean",
     "rt.tryInput (port.reply { id := c.id, result })",
     "rt.tryInput (port.reply { id := c.id + 1, result })", "postgres"),
    ("postgres store: prepare takes tables that differ from those declared",
     "Lanes/Services/Postgres/IO/Db.lean",
     "    let diff ← if errors.isEmpty then checkDeclared s schema sequences else pure []",
     "    let diff ← pure []", "postgres"),
    ("postgres store: BEGIN is sent at another isolation than asked",
     "Lanes/Services/Postgres/IO/Db.lean",
     "s.exec (.beginThen isolation (Sql.statement o))",
     "s.exec (.beginThen .readCommitted (Sql.statement o))", "postgres"),
    ("postgres store: the first statement is sent without its BEGIN",
     "Lanes/Services/Postgres/IO/Db.lean",
     "s.exec (.beginThen isolation (Sql.statement o))",
     "s.exec (.statement (Sql.statement o))", "postgres"),
    ("postgres store: a transaction with no operation does not commit",
     "Lanes/Services/Postgres/Sql.lean",
     "  | .pure a => .done (.committed a)", "  | .pure _ => .done .dropped"),
    ("postgres store ids: the first id of a block is given to two calls",
     "Lanes/Services/Postgres/IO/Db.lean",
     "held.modify (·.refill pool.policy.max first q.block n)",
     "held.modify (·.refill pool.policy.max first q.block 0)", "postgres"),
    ("postgres store ids: calls one after another take ids of one block",
     "Lanes/Services/Postgres/IO/Db.lean",
     "held.modifyGet (·.take pool.policy.max n)", "held.modifyGet (·.take 1 n)", "postgres"),
    ("postgres store ids: a sequence that differs from the one declared is taken",
     "Lanes/Services/Postgres/IO/Db.lean",
     "  | .rows r => return Sql.sequencesDiff sequences r.rows", "  | .rows _ => return []", "postgres"),
    ("postgres store: a query's attempt begins as a transaction's",
     "Lanes/Services/Postgres/IO/Db.lean",
     "Sql.isolation (st.queries q).isSome", "Sql.isolation false", "postgres"),
    ("postgres store: an attempt is not counted", "Lanes/Services/Postgres/IO/Db.lean",
     "    st.count q (·.attempted a)\n", "", "postgres"),
    ("postgres store: a call's end is not counted", "Lanes/Services/Postgres/IO/Db.lean",
     "  st.count q (·.ended result)\n", "", "postgres"),
    ("jobs worker: the clock the worker is told never moves", "Lanes/Web/IO/Jobs.lean",
     "rt.tryInput (.tick (Int64.ofNat (← clock.now)) salt)", "rt.tryInput (.tick 0 salt)", "postgres"),
    ("jobs worker: an answer is handed back under another lease",
     "Lanes/Web/IO/Jobs.lean",
     "rt.tryInput (.ran id lease (match answer with",
     "rt.tryInput (.ran id (lease + 1) (match answer with", "postgres"),
    ("jobs worker: an attempt is given another deadline than its own",
     "Lanes/Web/IO/Jobs.lean",
     "try perform id deadline_ms work catch", "try perform id 30000 work catch", "postgres"),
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
     "&& EVP_CipherFinal_ex(ctx, lean_sarray_cptr(out) + size, &last) == 1;",
     "&& (EVP_CipherFinal_ex(ctx, lean_sarray_cptr(out) + size, &last), 1);"),
    ("aead: chacha20-poly1305 encrypts as aes-256-gcm", "native/aead.c",
     "return lanes_seal(EVP_chacha20_poly1305(),", "return lanes_seal(EVP_aes_256_gcm(),"),
    ("ed25519: every signature checks", "native/curve.c",
     "int ok = key && ctx && EVP_DigestVerifyInit(", "int ok = 1 || EVP_DigestVerifyInit("),
    ("ed25519: half the message is signed", "native/curve.c",
     "lean_sarray_size(msg)) == 1\n             && size == LANES_SIGNATURE;",
     "lean_sarray_size(msg) / 2) == 1\n             && size == LANES_SIGNATURE;"),
    ("x25519, p256: the secret is shared with one's own key, not the peer's", "native/curve.c",
     "EVP_PKEY_derive_set_peer(ctx, peer) == 1", "EVP_PKEY_derive_set_peer(ctx, key) == 1"),
    ("p256: a point off the curve is a public key", "Lanes/Lib/Crypto/P256.lean",
     "x < prime && y < prime && y * y % prime == (x * x * x + (prime - 3) * x + b) % prime",
     "x < prime && y < prime"),
    ("p256: the group's order is a secret key", "Lanes/Lib/Crypto/P256.lean",
     "0 < Bytes.toNat bytes && Bytes.toNat bytes < order", "0 < Bytes.toNat bytes"),
]


# `limit_s` is when a run that has not ended counts as hung: well above how long the check takes
# on the code as it is (`lanesTest` takes about two minutes on a busy machine), since a mutant
# that delays timers makes every run that waits for one slower.
CHECKS = {
    "lanesTest": dict(cwd=".", build="lake build lanesTest",
                      run="./.lake/build/bin/lanesTest", limit_s=360),
    # The same tests beside a PostgreSQL with TLS made for the run, as the nightly services
    # workflow runs them; without PostgreSQL it fails, and the baseline stops the run.
    "postgres": dict(cwd=".", build="lake build lanesTest",
                     run="scripts/with-postgres --tls ./.lake/build/bin/lanesTest", limit_s=420),
}

# Every proof and gate, then the tests: what a mutant against a theorem must fail. A build that
# has not ended after `build_limit_s` is an error of the run, not a kill.
PROOFS = dict(cwd=".", build="lake build && lake build lanesTest",
              run="./.lake/build/bin/lanesTest", limit_s=360, build_limit_s=3600)
# A mutant of the model checker must also fail its larger checks.
PROOFS_AND_CHECKS = dict(PROOFS, build="lake build && lake build lanesTest lanesCheck",
                         run="./.lake/build/bin/lanesTest && ./.lake/build/bin/lanesCheck",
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


def sources(module):
    """The files the theorems of `module` rest on: `X.lean` for `XSound` or `XProofs`, and for
    `X/Sound` or `X/Proofs` the modules of Lanes it imports, outside the proof layer."""
    path = module.replace(".", "/") + ".lean"
    file = pathlib.Path(path)
    if path.endswith(("/Sound.lean", "/Proofs.lean")) and file.exists():
        imports = re.findall(r"^(?:public )?import (Lanes\.[\w.]+)", file.read_text(), re.M)
        return sorted({p for m in imports if not m.startswith(("Lanes.Proof", "Lanes.Semantics"))
                       for p in sources(m)})
    for suffix in ("Sound.lean", "Proofs.lean"):
        base = path[:-len(suffix)] + ".lean"
        if path.endswith(suffix) and pathlib.Path(base).exists():
            return [base]
    return [path]


def claimed_files():
    """The files to mutate, each with the claims that rest on it: those `sources` gives for the
    modules under which Tests/Axioms/ gates a theorem docs/CLAIMS.md gives as proved, without
    trusted code."""
    module_of = {}
    for gate in sorted(pathlib.Path("Tests/Axioms").glob("*.lean")):
        module = None
        for text in gate.read_text().splitlines():
            if m := re.match(r"-- ([A-Z][\w.]*)$", text):
                module = m.group(1)
            elif m := re.match(r"#guard_msgs in #print axioms (\S+)", text):
                module_of[m.group(1)] = module
    trusted = pathlib.Path("TRUSTED.md").read_text()
    files = {}
    for text in pathlib.Path("docs/CLAIMS.md").read_text().splitlines():
        for after in text.split("proved:")[1:]:
            after = re.split(r" (?:tested|checked|trusted|trusts|measured):", after)[0]
            for name in re.findall(r"`([^`]+)`", after):
                module = module_of.get(name)
                if not module or not module.startswith("Lanes."):
                    continue
                for path in sources(module):
                    if "/IO/" in path or f"`{path}`" in trusted or not pathlib.Path(path).exists():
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
    `theorem`, `def`, ..., or `#` for a command such as a gate's `#print axioms`."""
    try:
        lines = pathlib.Path(path).read_text().splitlines()
    except OSError:
        return None
    for text in reversed(lines[:number]):
        if text.startswith("#"):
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

    base = PROOFS_AND_CHECKS if any(check_of(m[1]) is PROOFS_AND_CHECKS for m in mutants) else PROOFS
    how, word = verdict(base)
    print(f"baseline proofs: {word}", flush=True)
    if how != "passed":
        report["baseline"].append(f"proofs on the code as it is: {word}")
        save()
        sys.exit(1)
    end = time.monotonic() + 60 * float(value.get("--minutes", 1e9))
    for name, path, i, changed, span, claims in mutants:
        if time.monotonic() > end:
            break
        file = pathlib.Path(path)
        lines = file.read_text().split("\n")
        with mutated(file, "\n".join(lines[:i] + [changed] + lines[i + 1:])):
            how, word = verdict_generated(path, span, check_of(path))
        report["verdicts"].append(dict(name=name, how=how, word=word, claims=claims))
        save()
        print(f"{GENERATED_WORDS[how]} {name}: {word}", flush=True)
    sh(base["build"])
    report["done"] = True
    save()
    print(f"{len(report['verdicts'])} of {len(mutants)} run")


def collect_generated(args):
    """Prints what the shards found, the mutants nothing noticed with the claims of their
    files. Fails when a shard's report is missing or incomplete, on a baseline that did not
    pass, and on an error of the run; never on a survivor."""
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
    print(f"mutants against theorems: {sum(counts.values())} of {total} run; "
          f"{n('proved')} killed by a proof, {n('nobuild')} by another definition that no "
          f"longer builds, {n('failed')} by a test, {n('passed')} survived, {n('hung')} only "
          f"hang, {n('crashed')} only crash, {n('invalid')} invalid, {n('error')} errors of the run")
    sys.exit(1 if problems else 0)


WORDS = {
    "failed": "killed  ", "nobuild": "killed  ", "crashed": "CRASHED ", "hung": "HUNG    ",
    "passed": "SURVIVED", "stale": "STALE   ", "missing": "MISSING ",
}
FAILING = ("passed", "hung", "stale", "missing")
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
def mutated(file, text):
    """`file` holds `text` inside the block, and its own text again after it, however the
    block ends; a signal that arrives while the text is written back waits for it."""
    source = file.read_text()
    try:
        file.write_text(text)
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
    code, out = sh(check["build"], check["cwd"])
    if code != 0:
        errors = [line.strip() for line in out.splitlines() if "error:" in line]
        return "nobuild", f"does not build ({errors[0] if errors else 'no error reported'})"
    code, out = sh(check["run"], check["cwd"], check["limit_s"])
    # `FAIL (test) name`, as `Testing.report` prints it, or `FAIL name`.
    failed = [re.sub(r"^\(\w+\) ", "", line[5:]) for line in out.splitlines()
              if line.startswith("FAIL ")]
    asserted = [name for name in failed if ": threw " not in name]
    if asserted:
        more = f", and {len(failed) - 1} more" if len(failed) > 1 else ""
        hang = f"; the run then hung past {check['limit_s']} s" if code is None else ""
        return "failed", f"FAIL {asserted[0]}{more}{hang}"
    if code is None:
        return "hung", f"no test failed and the run had not ended after {check['limit_s']} s"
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
    return (f"{n('failed')} killed by a test that fails, {n('nobuild')} do not build, "
            f"{n('hung')} only hang, {n('crashed')} only crash, {n('passed')} survived, "
            f"{n('stale')} stale{missing}; {not_run} not run")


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
    for flag in ("--shard", "--json", "--minutes"):
        if flag in args:
            k = args.index(flag)
            if k + 1 == len(args):
                sys.exit(f"{flag} needs a value")
            value[flag] = args.pop(k + 1)
    known = ("--all", "--list", "--shard", "--json", "--generated", "--minutes")
    unknown = [a for a in args if a.startswith("-") and a not in known]
    if unknown:
        sys.exit(f"unknown option {unknown[0]}: see --help")
    if "--generated" in args:
        return run_generated(args, value)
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
