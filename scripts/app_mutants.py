#!/usr/bin/env python3
"""Mutation gate for the example applications' theorems.

`lanesReach --app` checks that each command and each row-changing migration of an application
has a gated theorem, not that the theorem says anything. Each mutant below breaks one duty of an
application's production code: a write dropped or changed, an answer that is not what was
stored, a guard weakened, a migration's default. The application's proofs must stop building on
it. Run from the repository root with the applications built; the whole list takes about five
minutes, so it is run by hand and nightly (`.github/workflows/mutants.yml`), not on every push.

    python3 scripts/app_mutants.py              # every mutant, one application after another
    python3 scripts/app_mutants.py --jobs 3     # three applications at a time
    python3 scripts/app_mutants.py payments     # those of examples/payments
    python3 scripts/app_mutants.py "say "       # those whose name contains "say "
    python3 scripts/app_mutants.py --list       # print every mutant and run nothing
    python3 scripts/app_mutants.py --help       # print this and run nothing

A mutant is the text of `scripts/mutants.py`'s: (name, file, old text, new text). Its name
starts with its application's, a directory of `examples/`. For each, in that directory, with
the file changed and written back however the run ends:

1. `lake build +Proofs.Axioms`, the axiom gate and every proof it imports. A Lean error at a
   line of `Proofs/`, or in a theorem the application keeps beside its code (the proof a
   served memory carries, `Mem.keep m h`, is in a module its server imports, which imports no
   proofs), is `proved`: the report names the declarations that stopped building. A proof may
   stop building because its steps no longer fit the code, not because its statement became
   false: the report says which proof to read, not that the statement is strong. A Lean error
   elsewhere is `INVALID`: the mutant does not compile as production code, and is to be
   rewritten.
2. If the proofs still build, `lake test`. A test that fails, or a file of `Tests/` that no
   longer builds, is `tested`; a run in which every test passes is `SURVIVED`.

The gate fails on a mutant that survives, and on one that is `tested` unless `TESTED` lists it
with the reason no theorem is asked of it: that list is the inventory of what the applications'
tests check and their proofs do not. It also fails on an entry of `TESTED` that a proof now
kills or that names no mutant, on a mutant whose text is not in its file exactly once, on one
that is invalid, only hangs or only crashes, and on an error of the run (a timeout, a signal, a
full disk), which is never a kill. Every run first builds the proofs and runs the tests of each
application as it is, and stops if they do not pass.

`--only examples/<name>` keeps the mutants of one application: CI runs a job for each. `--jobs
n` runs n applications at once, each in a process of its own started with `--only` and `--json
file`, which writes that application's verdicts to a file and prints no report. The verdicts
are printed as they are found on the standard error, and the report on the standard output in
the order of the list, whichever application ends first.
"""
import concurrent.futures
import json
import pathlib
import re
import subprocess
import sys
import tempfile

import mutants
from mutants import INFRASTRUCTURE, LEAN_ERROR, mutated, sh

MUTANTS = [
    # examples/chat: the command `say`, the room's edge, and the migration that adds `channel`.
    ("chat say: the line stored has another text", "examples/chat/Chat/Domain.lean",
     "  let row : ChatLine := { id, body := line.val }",
     "  let row : ChatLine := { id, body := \"\" }"),
    ("chat say: nothing is stored", "examples/chat/Chat/Domain.lean",
     "  ChatDb.linesRef.upsert_ row\n", ""),
    ("chat say: the answer is not the line stored", "examples/chat/Chat/Domain.lean",
     "  ChatDb.linesRef.upsert_ row\n  return row",
     "  ChatDb.linesRef.upsert_ row\n  return { row with body := line.val ++ \"!\" }"),
    ("chat say: the id is picked after the oldest line, not the latest", "examples/chat/Chat/Domain.lean",
     "ChatDb.linesRef.scanWhere .true_ lines.col.id.desc 1",
     "ChatDb.linesRef.scanWhere .true_ lines.col.id.asc 1"),
    ("chat say: a full room keeps one line more", "examples/chat/Chat/Domain.lean",
     "  discard <| ChatDb.linesRef.deleteWhereCount (lines.col.id.le cutoff)",
     "  discard <| ChatDb.linesRef.deleteWhereCount (lines.col.id.lt cutoff)"),
    ("chat say: a room with no id left wraps around to the first id", "examples/chat/Chat/Domain.lean",
     "    else none", "    else some ⟨1, by decide⟩"),
    ("chat say: a full room does not delete its oldest line", "examples/chat/Chat/Domain.lean",
     "  discard <| ChatDb.linesRef.deleteWhereCount (lines.col.id.le cutoff)\n", ""),
    ("chat say: the delete takes the newest line, not the oldest", "examples/chat/Chat/Domain.lean",
     "  discard <| ChatDb.linesRef.deleteWhereCount (lines.col.id.le cutoff)",
     "  discard <| ChatDb.linesRef.deleteWhereCount (lines.col.id.ge cutoff)"),
    ("chat line: an empty line is a line", "examples/chat/Chat/Schema.lean",
     'def ValidText (s : String) : Prop :=\n  s ≠ "" ∧ s.utf8ByteSize ≤ line_max ∧ s.contains \'\\n\' = false ∧ s.contains \'\\x00\' = false\n  deriving Decidable\n\n/-- A line\'s text, valid by its type: what the form\'s field parses to and the command says. -/\nabbrev Line := { s : String // ValidText s }\n\n/-- Why a text is not a line. -/\ninductive LineError where\n  | empty\n  | tooLong\n  | twoLines\n  | nul\n  deriving DecidableEq, Repr\n\n/-- The text as a line, or the first reason it is not one. -/\ndef Line.parse (text : String) : Except LineError Line :=\n  if hempty : text = "" then .error .empty\n  else if hlen : text.utf8ByteSize ≤ line_max then\n    if hnl : text.contains \'\\n\' = false then\n      if hnul : text.contains \'\\x00\' = false then .ok ⟨text, hempty, hlen, hnl, hnul⟩\n      else .error .nul\n    else .error .twoLines\n  else .error .tooLong',
     "def ValidText (s : String) : Prop :=\n  s.utf8ByteSize ≤ line_max ∧ s.contains '\\n' = false ∧ s.contains '\\x00' = false\n  deriving Decidable\n\n/-- A line's text, valid by its type: what the form's field parses to and the command says. -/\nabbrev Line := { s : String // ValidText s }\n\n/-- Why a text is not a line. -/\ninductive LineError where\n  | empty\n  | tooLong\n  | twoLines\n  | nul\n  deriving DecidableEq, Repr\n\n/-- The text as a line, or the first reason it is not one. -/\ndef Line.parse (text : String) : Except LineError Line :=\n  if hlen : text.utf8ByteSize ≤ line_max then\n    if hnl : text.contains '\\n' = false then\n      if hnul : text.contains '\\x00' = false then .ok ⟨text, hlen, hnl, hnul⟩\n      else .error .nul\n    else .error .twoLines\n  else .error .tooLong"),
    ("chat web: two routes answer one request", "examples/chat/Chat/Web.lean",
     "    .static \"assets\" [stylesheet, Hx.script]",
     "    .static \"assets\" [stylesheet, Hx.script],\n    .read \"again\" Routes.home .anon fun r => home r.request"),
    ("chat web: a post from another origin is not refused", "examples/chat/Chat/Web.lean",
     "  auth := { origin := some origin }",
     "  auth := { origin := some origin, customCheckCsrf := some fun _ _ => true }"),
    ("chat web: a wrong method is answered 404", "examples/chat/Chat/Web.lean",
     "  Http.Router.of [(subRouter origin).mount]",
     "  { Http.Router.of [(subRouter origin).mount] with\n"
     "    onMethodNotAllowed := fun _ _ => Http.Response.text \"\" 404 }"),
    ("chat web: the page shows no lines", "examples/chat/Chat/Web.lean",
     "{LinesView ns}</Live> SayForm", "{LinesView []}</Live> SayForm"),
    ("chat web: a line said to htmx reloads the page", "examples/chat/Chat/Web.lean",
     "    return if request.isHtmx then Response.view request alone SayForm",
     "    return if false then Response.view request alone SayForm"),
    ("chat web: a room with no id left is answered as a server fault", "examples/chat/Chat/Web.lean",
     "  | .error e => refuse request (SayForm ((Form.Data.ofRequest request).addError \"line\" e.message)) 422",
     "  | .error e => refuse request (SayForm ((Form.Data.ofRequest request).addError \"line\" e.message)) 500"),
    ("chat web: a room with no id left is answered without why", "examples/chat/Chat/Web.lean",
     "  | .error e => refuse request (SayForm ((Form.Data.ofRequest request).addError \"line\" e.message)) 422",
     "  | .error _ => refuse request (SayForm (.ofRequest request)) 422"),
    ("chat web: a refused line is answered as said", "examples/chat/Chat/Web.lean",
     "  | .error data => refuse request (SayForm data) 422",
     "  | .error data => refuse request (SayForm data) 200"),
    ("chat migration 0002: lines already stored get another channel",
     "examples/chat/Chat/Migrations.lean",
     "{ name := \"channel\", ty := .text } (.text \"general\")",
     "{ name := \"channel\", ty := .text } (.text \"\")"),

    # examples/counter: the command `increment`, and the router and page of `Counter/Web.lean`.
    ("counter increment: the count is stored under another name",
     "examples/counter/Counter/Domain.lean",
     "    let next := { c with value := c.value + 1 }",
     "    let next := { c with name := \"other\", value := c.value + 1 }"),
    ("counter increment: the count goes up by two", "examples/counter/Counter/Domain.lean",
     "    let next := { c with value := c.value + 1 }",
     "    let next := { c with value := c.value + 2 }"),
    ("counter increment: nothing is stored", "examples/counter/Counter/Domain.lean",
     "    CounterDb.countsRef.upsert_ next\n", ""),
    ("counter increment: the answer is the count before", "examples/counter/Counter/Domain.lean",
     "    CounterDb.countsRef.upsert_ next\n    return next",
     "    CounterDb.countsRef.upsert_ next\n    return c"),
    ("counter increment: a count at the limit goes up", "examples/counter/Counter/Domain.lean",
     "  if c.value < limit then",
     "  if c.value ≤ limit then"),
    ("counter increment: at the limit it commits instead of aborting",
     "examples/counter/Counter/Domain.lean",
     "    DbM.abort (.atLimit c.value limit)", "    return c"),
    ("counter increment: a count not stored is read as one",
     "examples/counter/Counter/Domain.lean",
     "  let value := ((← CounterDb.countsRef.get mainKey).map (·.value)).getD 0",
     "  let value := ((← CounterDb.countsRef.get mainKey).map (·.value)).getD 1"),
    ("counter increment: the page answered at the limit has no element the form's htmx targets",
     "examples/counter/Counter/Web.lean",
     "  regionPage (view : Html) : Html := Page <div id={countId}>{view}</div>",
     "  regionPage (view : Html) : Html := Page view"),
    ("counter increment: the page answered at the limit to a browser without htmx is not a page",
     "examples/counter/Counter/Web.lean",
     "  regionPage (view : Html) : Html := Page <div id={countId}>{view}</div>",
     "  regionPage (view : Html) : Html := <div id={countId}>{view}</div>"),
    ("counter router: a post from another origin is let through", "examples/counter/Counter/Web.lean",
     "  auth := { origin := some origin }",
     "  auth := { origin := some origin, customCheckCsrf := some fun _ _ => true }"),
    ("counter router: a wrong method is answered 404", "examples/counter/Counter/Web.lean",
     "  Http.Router.of [(subRouter origin).mount]",
     "  { Http.Router.of [(subRouter origin).mount] with\n"
     "    onMethodNotAllowed := fun _ _ => Http.Response.text \"\" 404 }"),
    ("counter router: two routes answer one request", "examples/counter/Counter/Web.lean",
     "    .static \"assets\" [stylesheet, Hx.script]",
     "    .static \"assets\" [stylesheet, Hx.script],\n    .read \"again\" Routes.home .anon fun r => home r.request"),
    ("counter page: the page shows another count than the one stored",
     "examples/counter/Counter/Web.lean",
     "    return .html (Page <Live of={live} id={countId}>{CounterView c.value}</Live>).document",
     "    return .html (Page <Live of={live} id={countId}>{CounterView (c.value + 1)}</Live>).document"),
    # examples/shelf: the commands `begin`, `seen`, `delete` and `claimOAuthState`, the query
    # `listed`, the routes' members, the session, the CSRF check, the page and the routes.
    ("shelf begin: a full shelf takes another upload", "examples/shelf/Shelf/Domain.lean",
     "  if maxFiles ≤ (← count) then return .full\n", ""),
    ("shelf begin: a member past pendingMax begins another upload", "examples/shelf/Shelf/Domain.lean",
     "  if pendingMax ≤ (← pendingCount who) then return .tooManyPending\n", ""),
    ("shelf begin: the upload is stored under another member", "examples/shelf/Shelf/Domain.lean",
     "  ShelfDb.uploadsRef.upsert_ { owner := who, id, state := .pending, begun_ms := ← DbM.nowMs }",
     "  ShelfDb.uploadsRef.upsert_ { owner := ⟨\"\", \"\"⟩, id, state := .pending, begun_ms := ← DbM.nowMs }"),
    ("shelf begin: an upload begun is listed before the store holds it",
     "examples/shelf/Shelf/Domain.lean",
     "  ShelfDb.uploadsRef.upsert_ { owner := who, id, state := .pending, begun_ms := ← DbM.nowMs }",
     "  ShelfDb.uploadsRef.upsert_ { owner := who, id, state := .stored 0, begun_ms := ← DbM.nowMs }"),
    ("shelf begin: an upload is stored as begun at another time", "examples/shelf/Shelf/Domain.lean",
     "state := .pending, begun_ms := ← DbM.nowMs }", "state := .pending, begun_ms := 0 }"),
    ("shelf prune: stored files are taken off too", "examples/shelf/Shelf/Domain.lean",
     "deleteWhereCount (pending.and (uploads.col.begun_ms.lt cutoff_ms))",
     "deleteWhereCount (uploads.col.begun_ms.lt cutoff_ms)"),
    ("shelf prune: an upload begun at the cutoff is taken off", "examples/shelf/Shelf/Domain.lean",
     "deleteWhereCount (pending.and (uploads.col.begun_ms.lt cutoff_ms))",
     "deleteWhereCount (pending.and (uploads.col.begun_ms.le cutoff_ms))"),
    ("shelf begin: the form is for another upload than the one stored",
     "examples/shelf/Shelf/Domain.lean",
     "  return .form id", "  return .form ⟨id.val + 1⟩"),
    ("shelf begin: an id another member's upload holds is drawn again, naming its file",
     "examples/shelf/Shelf/Domain.lean",
     "  if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq id) then DbM.abort .idTaken\n", ""),
    ("shelf seen: the size stored is not the one the store gave",
     "examples/shelf/Shelf/Domain.lean",
     "          ShelfDb.uploadsRef.upsert_ { u with state := .stored bytes }",
     "          ShelfDb.uploadsRef.upsert_ { u with state := .stored 0 }"),
    ("shelf seen: an upload never begun is listed", "examples/shelf/Shelf/Domain.lean",
     "    | none => return .notSeen",
     "    | none => do ShelfDb.uploadsRef.upsert_ { owner := who, id := file, state := .stored bytes, begun_ms := 0 }; return .listed"),
    ("shelf seen: an upload already stored is overwritten", "examples/shelf/Shelf/Domain.lean",
     "      | .stored _ => return .notSeen",
     "      | .stored _ => do ShelfDb.uploadsRef.upsert_ { u with state := .stored bytes }; return .listed"),
    ("shelf seen: an upload that is not the member's is answered listed",
     "examples/shelf/Shelf/Domain.lean",
     "    | none => return .notSeen\n", "    | none => return .listed\n"),
    ("shelf seen: a file the store does not hold is answered listed",
     "examples/shelf/Shelf/Domain.lean",
     "  | .missing => return .notSeen", "  | .missing => return .listed"),
    ("shelf delete: a member takes another's upload off", "examples/shelf/Shelf/Domain.lean",
     "  match ← ShelfDb.uploadsRef.deleteReturning (who, file) with\n  | some u =>",
     "  let n ← ShelfDb.uploadsRef.deleteWhereCount (uploads.col.id.eq file)\n"
     "  let removed : Option Upload := if n > 0 then\n"
     "    some { owner := who, id := file, state := .pending, begun_ms := 0 } else none\n"
     "  match removed with\n  | some u =>"),
    ("shelf delete: the upload stays on the shelf", "examples/shelf/Shelf/Domain.lean",
     "  match ← ShelfDb.uploadsRef.deleteReturning (who, file) with",
     "  match ← ShelfDb.uploadsRef.get (who, file) with"),
    ("shelf delete: deleting a file does not enqueue its S3 delete job",
     "examples/shelf/Shelf/Domain.lean",
     "    let now_ms ← DbM.nowMs\n"
     "    let _ ← ShelfDb.deletesQueue.enqueueWithId\n"
     "      { id := file.val, key := deleteKey file, work := { file }\n"
     "        due_ms := deleteDueMs config u.begun_ms now_ms, created_at_ms := now_ms }\n"
     "      deleteJobError\n",
     ""),
    ("shelf delete: deleting a file enqueues the wrong object key",
     "examples/shelf/Shelf/Domain.lean",
     "      { id := file.val, key := deleteKey file, work := { file }",
     "      { id := file.val, key := \"\", work := { file }"),
    ("shelf delete: deleting a file schedules S3 delete immediately before form expiry",
     "examples/shelf/Shelf/Domain.lean",
     "        due_ms := deleteDueMs config u.begun_ms now_ms, created_at_ms := now_ms }",
     "        due_ms := now_ms, created_at_ms := now_ms }"),
    ("shelf delete: an upload that is not the member's is answered deleted",
     "examples/shelf/Shelf/Domain.lean",
     "  | none => return .refused", "  | none => return .deleted"),
    ("shelf members: an address the provider did not verify is a member", "examples/shelf/Shelf/Domain.lean",
     "  who.emailVerified && match who.email with", "  true && match who.email with"),
    ("shelf members: no entry admits everyone", "examples/shelf/Shelf/Domain.lean",
     "    | some email => members.any (·.admits who email)", "    | some email => members.all (·.admits who email)"),
    ("shelf members: a domain entry trusts any verified address at it", "examples/shelf/Shelf/Domain.lean",
     "  | .domain listed => atDomain email listed && who.hostedDomain.map (·.toLower) == some listed",
     "  | .domain listed => atDomain email listed"),
    ("shelf members: a domain admits its subdomains' addresses", "examples/shelf/Shelf/Domain.lean",
     "  | [_, host] => host == domain", "  | [_, host] => host.endsWith domain"),
    ("shelf list: another member's pending uploads are listed", "examples/shelf/Shelf/Domain.lean",
     "(u.state matches .stored _) || u.owner == who", "(u.state matches .stored _) || true"),
    ("shelf writes: pending uploads whose form has expired are never pruned",
     "examples/shelf/Shelf/Domain.lean",
     "  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef,\n"
     "    { name := \"prune.uploads\", retention_ms := pendingRetention_ms config, run := prunePending },\n"
     "    config.sessionTable.pruneTask]",
     "  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef,\n"
     "    config.sessionTable.pruneTask]"),
    ("shelf writes: cleanup discards sessions before the configured lifetime",
     "examples/shelf/Shelf/Domain.lean",
     "    config.sessionTable.pruneTask]",
     "    { config.sessionTable.pruneTask with retention_ms := 0 }]"),
    ("shelf writes: expired sessions are never pruned",
     "examples/shelf/Shelf/Domain.lean",
     "    { name := \"prune.uploads\", retention_ms := pendingRetention_ms config, run := prunePending },\n"
     "    config.sessionTable.pruneTask]",
     "    { name := \"prune.uploads\", retention_ms := pendingRetention_ms config, run := prunePending }]"),
    ("shelf writes: a pending upload is pruned as soon as it is begun",
     "examples/shelf/Shelf/Domain.lean",
     "retention_ms := pendingRetention_ms config, run := prunePending },",
     "retention_ms := 0, run := prunePending },"),
    ("shelf writes: a pending upload is pruned when its form expires, with no grace",
     "examples/shelf/Shelf/Domain.lean",
     "  (config.upload_s.val + config.prune_grace_s.val) * 1000",
     "  config.upload_s.val * 1000"),
    ("shelf claimOAuthState: a state is accepted and not used up",
     "examples/shelf/Shelf/Domain.lean",
     "      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms",
     "      Pure.pure true"),
    ("shelf session: closeSession leaves the session row in the database",
     "examples/shelf/Shelf/Domain.lean",
     "  Auth.Rows.Sessions.close ShelfDb.sessionsRef sid.val",
     "  return ()"),
    ("shelf route begin: an upload is begun as another member", "examples/shelf/Shelf/Web.lean",
     "Http.HandlerM.cmd (.begin r.me.user.member)", "Http.HandlerM.cmd (.begin ⟨\"\", \"\"⟩)"),
    ("shelf route uploaded: an upload is listed as another member", "examples/shelf/Shelf/Web.lean",
     "Http.HandlerM.cmd (.seen r.me.user.member r.captures head)",
     "Http.HandlerM.cmd (.seen ⟨\"\", \"\"⟩ r.captures head)"),
    ("shelf route delete: a file is deleted as another member", "examples/shelf/Shelf/Web.lean",
     "Http.HandlerM.cmd (.delete r.me.user.member r.captures)",
     "Http.HandlerM.cmd (.delete ⟨\"\", \"\"⟩ r.captures)"),
    ("shelf route uploaded: a store that gave no answer is said not to hold the file",
     "examples/shelf/Shelf/Web.lean",
     "          | Http.HandlerM.fail .unknown",
     "          | return (Said.seen .notSeen).response r.request"),
    ("shelf routes: the shelf's writes check no CSRF token or origin", "examples/shelf/Shelf/Web.lean",
     "    formatError := faultPage\n    endpoints := [",
     "    formatError := faultPage\n    defaultPolicy := some { csrf := false }\n    endpoints := ["),
    ("shelf session: a request without a session is someone's", "examples/shelf/Shelf/Web.lean",
     "  Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "    (fun now_s c => { user := { member := c.member, session := c.session }, at_s := Int64.ofNat now_s })\n"
     "    (.db fun c _ => sessionUserQuery config c)\n"
     "    (onUnauthenticated := fun _ => (Http.Response.redirect (Routes.home.link ())).setCookie s.session.clear)\n"
     "    (onForbidden := fun _ => page (Message \"Refused\" \"This form is stale or from another site: reload the shelf.\") 403)",
     "  { (Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "      (fun now_s c => { user := { member := c.member, session := c.session }, at_s := Int64.ofNat now_s })\n"
     "      (.db fun c _ => sessionUserQuery config c)\n"
     "      (onUnauthenticated := fun _ => (Http.Response.redirect (Routes.home.link ())).setCookie s.session.clear)\n"
     "      (onForbidden := fun _ => page (Message \"Refused\" \"This form is stale or from another site: reload the shelf.\") 403) :\n"
     "      AuthScheme ShelfDb SessionUser ShelfError SessionCred)\n"
     "    with verify := fun now_s _ => some { cred := { user := { member := ⟨\"\", \"\"⟩, session := ⟨0⟩ }, at_s := Int64.ofNat now_s }, source := .cookie \"\" } }"),
    ("shelf session: a form token is checked against no key", "examples/shelf/Shelf/Web.lean",
     "  Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "    (fun now_s c => { user := { member := c.member, session := c.session }, at_s := Int64.ofNat now_s })\n"
     "    (.db fun c _ => sessionUserQuery config c)\n"
     "    (onUnauthenticated := fun _ => (Http.Response.redirect (Routes.home.link ())).setCookie s.session.clear)\n"
     "    (onForbidden := fun _ => page (Message \"Refused\" \"This form is stale or from another site: reload the shelf.\") 403)",
     "  { (Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "      (fun now_s c => { user := { member := c.member, session := c.session }, at_s := Int64.ofNat now_s })\n"
     "      (.db fun c _ => sessionUserQuery config c)\n"
     "      (onUnauthenticated := fun _ => (Http.Response.redirect (Routes.home.link ())).setCookie s.session.clear)\n"
     "      (onForbidden := fun _ => page (Message \"Refused\" \"This form is stale or from another site: reload the shelf.\") 403) :\n"
     "      AuthScheme ShelfDb SessionUser ShelfError SessionCred)\n"
     "    with keys := none }"),
    ("shelf session: a revoked session cookie is still accepted", "examples/shelf/Shelf/Web.lean",
     "    (.db fun c _ => sessionUserQuery config c)",
     "    (.pure fun c => some c.user)"),
    ("shelf session: sign-out does not close the session in the database", "examples/shelf/Shelf/Web.lean",
     "  let _ ← Http.HandlerM.cmd (.closeSession me.user.session)\n", ""),
    ("shelf session: signing out keeps the session's cookie", "examples/shelf/Shelf/Web.lean",
     "  return (Http.Response.redirectFor req Routes.home ()).setCookie s.session.clear",
     "  return Http.Response.redirectFor req Routes.home ()"),
    ("shelf member: two providers' members of one subject are one", "examples/shelf/Shelf/Web.lean",
     "def memberOf (who : OAuth.Identity) : Member := ⟨who.issuer, who.subject⟩",
     "def memberOf (who : OAuth.Identity) : Member := ⟨\"\", who.subject⟩"),
    ("shelf sign-in: an identity that is no member gets a session", "examples/shelf/Shelf/Web.lean",
     "  if admits config.members who then", "  if true then"),
    ("shelf route uploaded: a missing HEAD is recorded as a stored file",
     "examples/shelf/Shelf/Web.lean",
     "(.seen r.me.user.member r.captures head)",
     "(.seen r.me.user.member r.captures (match head with | .missing => .stored 0 | h => h))"),
    ("shelf route uploaded: the store is asked about an id the member has no upload under",
     "examples/shelf/Shelf/Web.lean",
     "        let some { state := .pending, .. } ← Http.HandlerM.total (ShelfDb.uploadsRef.get (r.me.user.member, r.captures))\n"
     "          | return (Said.seen .notSeen).response r.request\n", ""),
    ("shelf route upload: an expired form is shown", "examples/shelf/Shelf/Web.lean",
     "    if begun_s + config.upload_s.val ≤ at_s then", "    if false then"),
    ("shelf route upload: a stored upload's form is shown again", "examples/shelf/Shelf/Web.lean",
     "  | some { state := .pending, begun_ms, .. } =>", "  | some { begun_ms, .. } =>"),
    ("shelf page: a member's page lists others' uploads the store does not hold", "examples/shelf/Shelf/Web.lean",
     "(← Http.HandlerM.total (listed who.user.member))", "(← Http.HandlerM.total onShelf)"),
    ("shelf routes: delete is served where the listing is", "examples/shelf/Shelf/Web.lean",
     "def delete : Route FileId := .post (\"files\" /> file </ \"delete\")",
     "def delete : Route FileId := .post (\"files\" /> file </ \"uploaded\")"),

    # examples/mirror has no store and no command: its route reads a file through the instance's
    # cache and breaker (`Mem`), and the call that reads it from S3.
    ("mirror cache: a file in the cache is not served from it", "examples/mirror/Mirror/Web.lean",
     "  if let some body ← Http.HandlerM.mem (.cache (.get now_ms name)) then",
     "  if let some body ← (pure none : Http.HandlerM.Of Unit Empty Db.NoCmd MirrorCall MirrorReply "
     "MemOp (Option ByteArray)) then"),
    ("mirror cache: a file whose time has passed is served", "examples/mirror/Mirror/Web.lean",
     "  if let some body ← Http.HandlerM.mem (.cache (.get now_ms name)) then",
     "  if let some body ← Http.HandlerM.mem (.cache (.get 0 name)) then"),
    ("mirror cache: a file from the cache is said to come from the bucket",
     "examples/mirror/Mirror/Web.lean",
     "    return served body \"hit\"",
     "    return served body \"miss\""),
    ("mirror cache: a file the bucket answers with is not kept", "examples/mirror/Mirror/Web.lean",
     "    if body.size ≤ cacheable_bytes then Http.HandlerM.mem (.cache (.put now_ms name body))",
     "    if body.size ≤ cacheable_bytes then pure ()"),
    ("mirror cache: a file larger than cacheable_bytes is kept", "examples/mirror/Mirror/Web.lean",
     "    if body.size ≤ cacheable_bytes then Http.HandlerM.mem",
     "    if body.size ≤ cacheable_bytes + 1 then Http.HandlerM.mem"),
    ("mirror breaker: a call goes while the breaker is open", "examples/mirror/Mirror/Web.lean",
     "  let some ticket ← Http.HandlerM.mem (.breaker (.allow now_ms)) | return shut",
     "  let some ticket ← (pure (some ⟨0⟩) : Http.HandlerM.Of Unit Empty Db.NoCmd MirrorCall "
     "MirrorReply MemOp (Option Mem.Breaker.Ticket)) | return shut"),
    ("mirror breaker: a call the bucket does not answer is reported answered",
     "examples/mirror/Mirror/Web.lean",
     "  let outcome : Mem.Breaker.Outcome := match reply with | .answer _ => .answered | .unknown => .unanswered",
     "  let outcome : Mem.Breaker.Outcome := .answered"),
    ("mirror breaker: no call is reported", "examples/mirror/Mirror/Web.lean",
     "  Http.HandlerM.mem (.breaker (.report ticket (now_ms + get_ms) outcome))",
     "  pure ()"),
    ("mirror breaker: a call is reported as ended when its request arrived",
     "examples/mirror/Mirror/Web.lean",
     "  Http.HandlerM.mem (.breaker (.report ticket (now_ms + get_ms) outcome))",
     "  Http.HandlerM.mem (.breaker (.report ticket now_ms outcome))"),
    ("mirror breaker: a call is reported with another round's ticket",
     "examples/mirror/Mirror/Web.lean",
     "  Http.HandlerM.mem (.breaker (.report ticket (now_ms + get_ms) outcome))",
     "  Http.HandlerM.mem (.breaker (.report ⟨0⟩ (now_ms + get_ms) outcome))"),
    ("mirror memory: a step of the cache closes the breaker", "examples/mirror/Mirror/Web.lean",
     "    | .cache op => let (r, c) := (Mem.cache String ByteArray cfg.cache).step s.cache op; "
     "(r, { s with cache := c })",
     "    | .cache op => let (r, c) := (Mem.cache String ByteArray cfg.cache).step s.cache op; "
     "(r, { breaker := (Mem.breaker cfg.breaker).init, cache := c })"),
    ("mirror memory: the breaker is stepped under the cache's config", "examples/mirror/Mirror/Config.lean",
     "        failures := (← get \"MIRROR_BREAKER_FAILURES\" memConfig.breaker.failures",
     "        failures := (← get \"MIRROR_CACHE_FILES\" memConfig.breaker.failures"),
    ("mirror key: a name that is no key is refused as if the breaker were open",
     "examples/mirror/Mirror/Web.lean",
     "  let some key := S3.Key.of? name | return noFile",
     "  let some key := S3.Key.of? name | return shut"),
    ("mirror refused: the bucket's refusal is said to be no file", "examples/mirror/Mirror/Web.lean",
     "  | .answer .refused => return refused",
     "  | .answer .refused => return noFile"),
    ("mirror router: two routes answer one request", "examples/mirror/Mirror/Web.lean",
     "    .read \"file\" Routes.file .anon fun r => file r.captures.text r.arrived_ms ]",
     "    .read \"file\" Routes.file .anon fun r => file r.captures.text r.arrived_ms,\n"
     "    .read \"again\" Routes.file .anon fun _ => return shut ]"),
    ("mirror serve: an object the bucket does not hold is said not answered",
     "examples/mirror/Mirror/Serve.lean",
     "  | some .missing => return .answer .missing",
     "  | some .missing => return .unknown"),
    ("mirror serve: an object larger than file_max_bytes is served",
     "examples/mirror/Mirror/Serve.lean",
     "    return .answer (if body.size ≤ file_max_bytes then .object body else .refused)",
     "    return .answer (.object body)"),

    # examples/payments: the commands `place` and `webhook`, what the charge worker records,
    # whether an attempt is sent (`Shop.Config.send`), and the webhook's signature at the router.
    ("payments place: the order is stored as paid", "examples/payments/Shop/Domain.lean",
     "{ id := order, amount, status := .placed }", "{ id := order, amount, status := .paid }"),
    ("payments place: the order is stored with another amount",
     "examples/payments/Shop/Domain.lean",
     "{ id := order, amount, status := .placed }",
     "{ id := order, amount := ⟨1, by decide⟩, status := .placed }"),
    ("payments place: the charge is of another amount than the order",
     "examples/payments/Shop/Domain.lean",
     "work := { order, amount, placed_ms := now_ms }",
     "work := { order, amount := ⟨1, by decide⟩, placed_ms := now_ms }"),
    ("payments place: the charge is under another order's key",
     "examples/payments/Shop/Domain.lean",
     "{ id := order.val, key := chargeKey order\n",
     "{ id := order.val, key := chargeKey ⟨0, by decide⟩\n"),
    ("payments place: the charge is due a day late", "examples/payments/Shop/Domain.lean",
     "          due_ms := now_ms, created_at_ms := now_ms } (chargeError order) with",
     "          due_ms := now_ms + 86400000, created_at_ms := now_ms } (chargeError order) with"),
    ("payments place: an order whose charge is taken is placed without one",
     "examples/payments/Shop/Domain.lean",
     "    | .already _ => DbM.abort (.chargeTaken order)", "    | .already _ => pure .placed"),
    ("payments place: an order already there is answered as placed",
     "examples/payments/Shop/Domain.lean", "  else pure .refused\n", "  else pure .placed\n"),
    ("payments place: an order placed is answered refused",
     "examples/payments/Shop/Domain.lean",
     "    | .added _ => pure .placed", "    | .added _ => pure .refused"),
    ("payments place: a key used again for another amount is answered as before",
     "examples/payments/Shop/Domain.lean",
     "  s!\"{order.val.toInt}:{amount.val.toInt}\"", "  s!\"{order.val.toInt}:{(amount.val - amount.val).toInt}\""),
    ("payments place: the key is not recorded", "examples/payments/Shop/Domain.lean",
     "  ShopDb.placedKeys.once key.val (placeHash order amount)\n"
     "    (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)\n"
     "    (.keyPayloadMismatch key)",
     "  (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)"),
    ("payments webhook: a payment of another amount settles the order",
     "examples/payments/Shop/Domain.lean",
     "  if o.amount = amount then\n    match status with", "  if o.amount = amount || true then\n    match status with"),
    ("payments webhook: a paid order is declined", "examples/payments/Shop/Domain.lean",
     "      if o.status = .placed then some { o with status := .declined, stripeChargeId := some intent } else none",
     "      some { o with status := .declined, stripeChargeId := some intent }"),
    ("payments webhook: a payment that succeeded declines the order",
     "examples/payments/Shop/Domain.lean",
     "some { o with status := .paid, stripeChargeId := some intent }",
     "some { o with status := .declined, stripeChargeId := some intent }"),
    ("payments webhook: the order settled is not stored", "examples/payments/Shop/Domain.lean",
     "    | some o' => do ShopDb.ordersRef.replace_ o'; return .entered o'.status",
     "    | some o' => return .entered o'.status"),
    ("payments webhook: the payment's id is not stored", "examples/payments/Shop/Domain.lean",
     "some { o with status := .paid, stripeChargeId := some intent }", "some { o with status := .paid }"),
    ("payments charge answered: Stripe's id is not saved on the order",
     "examples/payments/Shop/Jobs.lean",
     "    | some o => ShopDb.ordersRef.replace_ { o with stripeChargeId := some intent }",
     "    | some _ => pure ()"),
    ("payments charge answered: a payment made marks the order paid",
     "examples/payments/Shop/Jobs.lean",
     "{ o with stripeChargeId := some intent }", "{ o with stripeChargeId := some intent, status := .paid }"),
    ("payments classify: a 429 fails the charge", "examples/payments/Shop/Jobs.lean",
     "    if status = 429 then .retry (Stripe.note status code) else .fatal (Stripe.note status code)",
     "    if status = 429 then .fatal (Stripe.note status code) else .fatal (Stripe.note status code)"),
    ("payments classify: a rejection no attempt will mend is tried again",
     "examples/payments/Shop/Jobs.lean",
     "    if status = 429 then .retry (Stripe.note status code) else .fatal (Stripe.note status code)",
     "    if status = 429 then .retry (Stripe.note status code) else .retry (Stripe.note status code)"),
    ("payments send: a charge is sent after Stripe may have forgotten its key",
     "examples/payments/Shop/Jobs.lean",
     "  if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg now_ms then",
     "  if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg now_ms || true then"),
    ("payments send: the time is counted from the attempt, not from the order",
     "examples/payments/Shop/Jobs.lean",
     "  if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg now_ms then",
     "  if Stripe.sendable config.key_ms (min now_ms call.work.placed_ms.toNatClampNeg + now_ms - call.work.placed_ms.toNatClampNeg) now_ms then"),
    ("payments send: every order's charge is sent under one key",
     "examples/payments/Shop/Jobs.lean",
     "    .send (call.run.key config.name.toKeyName) (config.create call.work)",
     "    .send (Run.key { call.run with job := 0 } config.name.toKeyName) (config.create call.work)"),
    ("payments send: the payment asked is of another amount", "examples/payments/Shop/Jobs.lean",
     "  { amount := c.amount.toNat, currency", "  { amount := c.amount.toNat + 1, currency"),
    ("payments send: an attempt given up is tried again", "examples/payments/Shop/Jobs.lean",
     "def expired : Stripe.Answer := .rejected 400 (some \"idempotency_key_expired\")",
     "def expired : Stripe.Answer := .rejected 429 (some \"idempotency_key_expired\")"),
    ("payments hook: another shop's payment is taken for this shop's",
     "examples/payments/Shop/Jobs.lean",
     "  if e.metadata.lookup \"shop\" = some config.name.val then",
     "  if e.metadata.lookup \"shop\" = some config.name.val || true then"),
    ("payments webhook route: an unsigned webhook is acted on", "examples/payments/Shop/Web.lean",
     "        request.body then\n", "        request.body || true then\n"),
    ("payments verified: a header that does not parse is taken as signed",
     "examples/payments/Shop/Services/Stripe.lean",
     "      && signatures.any fun s => Bytes.same (signature secret t body).toUTF8 s.toUTF8\n"
     "  | none => false",
     "      && signatures.any fun s => Bytes.same (signature secret t body).toUTF8 s.toUTF8\n"
     "  | none => true"),
    ("payments verified: a signature in time is enough, whatever it signs",
     "examples/payments/Shop/Services/Stripe.lean",
     "    decide (now_s ≤ t + tolerance_s ∧ t ≤ now_s + tolerance_s)\n      && signatures.any",
     "    decide (now_s ≤ t + tolerance_s ∧ t ≤ now_s + tolerance_s)\n      || signatures.any"),
    ("payments verified: a signature older than the tolerance is taken",
     "examples/payments/Shop/Services/Stripe.lean",
     "    decide (now_s ≤ t + tolerance_s ∧", "    decide (now_s ≤ t + tolerance_s + 1 ∧"),
    ("payments verified: a signature newer than the tolerance is refused",
     "examples/payments/Shop/Services/Stripe.lean",
     "∧ t ≤ now_s + tolerance_s)", "∧ t < now_s + tolerance_s)"),
    ("payments router: the webhook's route is the orders' route", "examples/payments/Shop/Web.lean",
     "def stripeWebhook : Route Unit Unit := .post (\"stripe\" /> .seg \"webhook\")",
     "def stripeWebhook : Route Unit Unit := .post (.seg \"orders\")"),
    ("payments answers: an order placed under another key is answered placed",
     "examples/payments/Shop/Web.lean",
     "  | .refused => .refused 409 \"this order was placed under another key\"",
     "  | .refused => .placed order"),
    ("payments answers: an order that is not stored is answered placed",
     "examples/payments/Shop/Web.lean",
     "  | none => .refused 404 \"no such order\"", "  | none => .read .placed"),
    ("payments router: the status route reads another order than its capture",
     "examples/payments/Shop/Web.lean",
     "fun r => orderStatus r.captures", "fun _ => orderStatus ⟨0, by decide⟩"),
    ("payments router: the no-CSRF group accepts a cookie credential",
     "examples/payments/Shop/Web.lean",
     "  defaultPolicy := some (RoutePolicy.api none)",
     '  auth := { verify := fun _ _ => some ⟨(), .cookie "session"⟩ }\n'
     "  defaultPolicy := some (RoutePolicy.api none)"),
    ("payments router: an endpoint in the no-CSRF group requests authentication",
     "examples/payments/Shop/Web.lean",
     '    .write "placeOrder" Routes.placeOrder .anon fun r => do',
     '    .write "placeOrder" Routes.placeOrder .required fun r => do'),
    ("payments answers: an order's status read is not the one stored",
     "examples/payments/Shop/Domain.lean",
     "  return (← ShopDb.ordersRef.get order).map (·.status)",
     "  return (← ShopDb.ordersRef.get order).map fun _ => .placed"),
    ("payments answers: a webhook that settles its order says it changed nothing",
     "examples/payments/Shop/Web.lean",
     "  | .entered status => .entered status\n  | .unchanged => .unchanged",
     "  | .entered _ => .unchanged\n  | .unchanged => .unchanged"),

    # examples/rookery: the commands `signUp`, `logIn`, `logOut`, `newToken`, `web` and `api`,
    # with the session and the token that say whose a request is.
    ("rookery signUp: a name taken is signed up again", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if existing?.isSome then return .nameTaken\n", ""),
    ("rookery signUp: an account past maxAccounts is made", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if config.maxAccounts ≤ count then return .full",
     "  if config.maxAccounts < count then return .full"),
    ("rookery signUp: a new account has a token the API takes", "examples/rookery/Rookery/Domain/Txns.lean",
     "{ name := n, hash, kind, token := none, lastSeq := ⟨0, by decide⟩ }",
     "{ name := n, hash, kind, token := some .first, lastSeq := ⟨0, by decide⟩ }"),
    ("rookery logIn: a password checked against a hash since replaced logs in", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if found.map (·.hash) = stored then return found else DbM.abort (.retry .staleHash)",
     "  if found.map (·.hash) = stored || true then return found else DbM.abort (.retry .staleHash)"),
    ("rookery logIn: a locked-out visitor logs in", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if FailedLogIns.locked config at_s row then return .refused .locked",
     "  if (fun _ => false) (FailedLogIns.locked config at_s row) then return .refused .locked"),
    ("rookery logIn: the lock is read from the account's row, not the visitor's",
     "examples/rookery/Rookery/Domain/Txns.lean",
     "    (DbM.both (RookeryDb.failuresRef.get visitor.key) (RookeryDb.failuresRef.countWhere .true_))",
     "    (DbM.both (RookeryDb.failuresRef.get (\"@\" ++ n.val)) (RookeryDb.failuresRef.countWhere .true_))"),
    ("rookery logIn: a wrong password is counted against the account, not the visitor",
     "examples/rookery/Rookery/Domain/Txns.lean",
     "    RookeryDb.failuresRef.upsert_ (FailedLogIns.step config visitor.key at_s row)",
     "    RookeryDb.failuresRef.upsert_ (FailedLogIns.step config (\"@\" ++ n.val) at_s row)"),
    ("rookery logIn: a wrong password is not counted", "examples/rookery/Rookery/Domain/Txns.lean",
     "    RookeryDb.failuresRef.upsert_ (FailedLogIns.step config visitor.key at_s row)\n", ""),
    ("rookery logIn: a right password clears the visitor's failures", "examples/rookery/Rookery/Domain/Txns.lean",
     "    let sid ← openSessionTxn config at_s n\n",
     "    RookeryDb.failuresRef.delete_ visitor.key\n    let sid ← openSessionTxn config at_s n\n"),
    ("rookery logIn: a visitor past maxVisitors is counted", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if row.isNone && config.maxVisitors ≤ rows then return .refused .busy",
     "  if false && config.maxVisitors ≤ rows then return .refused .busy"),
    ("rookery logIn: a visitor the full table holds is refused", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if row.isNone && config.maxVisitors ≤ rows then return .refused .busy",
     "  if config.maxVisitors ≤ rows then return .refused .busy"),
    ("rookery logIn: a failed log-in is counted twice", "examples/rookery/Rookery/Domain/Types.lean",
     "count := Int64.ofNat (w.counted + 1) }", "count := Int64.ofNat (w.counted + 2) }"),
    ("rookery prune: windows still running are pruned", "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.failuresRef.deleteWhereCount (failures.col.start_s.lt (cutoff_ms / 1000))",
     "  RookeryDb.failuresRef.deleteWhereCount (failures.col.start_s.lt cutoff_ms)"),
    ("rookery writes: ended sessions are never pruned", "examples/rookery/Rookery/Domain/Commands.lean",
     "  prunes := [{ name := \"prune.failures\", retention_ms := config.lockout_s * 1000, run := pruneFailures },\n"
     "    config.sessionTable.pruneTask]",
     "  prunes := [{ name := \"prune.failures\", retention_ms := config.lockout_s * 1000, run := pruneFailures }]"),
    ("rookery visitor: an IPv4-mapped address is another visitor than its IPv4 address",
     "examples/rookery/Rookery/Domain/Types.lean",
     "⟨addr.clientKeyText⟩", "⟨Ip.print addr⟩"),
    ("rookery visitor: with no address, every visitor is one", "examples/rookery/Rookery/Web/Router.lean",
     "  | none => .name name", "  | none => .name ⟨\"x\", rfl⟩"),
    ("rookery logIn: a wrong password opens a session", "examples/rookery/Rookery/Domain/Txns.lean",
     "    return .refused .wrong",
     "    return .loggedIn { session := ← openSessionTxn config at_s n, at_s, kind := .person }"),
    ("rookery logIn: the answer names another session than the one opened", "examples/rookery/Rookery/Domain/Txns.lean",
     "    return .loggedIn { session := sid, at_s, kind := m.kind }",
     "    return .loggedIn { session := ⟨sid.val + 1⟩, at_s, kind := m.kind }"),
    ("rookery logIn: the new hash is not stored", "examples/rookery/Rookery/Domain/Txns.lean",
     "      RookeryDb.membersRef.replace_ { m with hash }", "      Pure.pure ()"),
    ("rookery logIn: the session is opened for another account", "examples/rookery/Rookery/Domain/Txns.lean",
     "Auth.Rows.Sessions.createFresh RookeryDb.sessionsRef n.val at_s",
     "Auth.Rows.Sessions.createFresh RookeryDb.sessionsRef \"root\" at_s"),
    ("rookery logIn: sessions past maxSessions stay open", "examples/rookery/Rookery/Domain/Txns.lean",
     "(oldest.take (open_.length - config.maxSessions))", "(oldest.take 0)"),
    ("rookery logIn: the newest session is closed, not the oldest", "examples/rookery/Rookery/Domain/Txns.lean",
     "  let oldest := open_.mergeSort older", "  let oldest := open_.mergeSort fun a b => older b a"),
    ("rookery session: another account's session is taken", "examples/rookery/Rookery/Domain/Txns.lean",
     "    if r.user = n.val then\n", "    if r.user = n.val || true then\n"),
    ("rookery session: a command is made without an open session", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if ← sessionTxn config at_s n sid then return .open (← k)",
     "  if (fun _ => true) (← sessionTxn config at_s n sid) then return .open (← k)"),
    ("rookery logOut: the session stays open", "examples/rookery/Rookery/Domain/Txns.lean",
     "  withSession config at_s n sid (Auth.Rows.Sessions.close RookeryDb.sessionsRef sid.val)",
     "  withSession config at_s n sid (Pure.pure ())"),
    ("rookery newToken: the token is not stored", "examples/rookery/Rookery/Domain/Txns.lean",
     "        RookeryDb.membersRef.replace_ { m with token := some next }\n", ""),
    ("rookery newToken: the answer is the token before", "examples/rookery/Rookery/Domain/Txns.lean",
     "        return .made next", "        return .made (m.token.getD .first)"),
    ("rookery newToken: a person's account is given a token", "examples/rookery/Rookery/Domain/Txns.lean",
     "      match m.kind with", "      match Kind.bot with"),
    ("rookery post: a post past the window's limit is taken",
     "examples/rookery/Rookery/Domain/Types.lean",
     "  if config.maxPerWindow.toInt.toNat ≤ c.counted then none",
     "  if config.maxPerWindow.toInt.toNat < c.counted then none"),
    ("rookery post: a post is not counted in its window",
     "examples/rookery/Rookery/Domain/Types.lean",
     "count := Int64.ofNat (c.counted + 1) }", "count := Int64.ofNat c.counted }"),
    ("rookery post: the post is stored under another author", "examples/rookery/Rookery/Domain/Txns.lean",
     "{ author := n, id, body, posted_s := at_s }", "{ author := ⟨\"root\", rfl⟩, id, body, posted_s := at_s }"),
    ("rookery post: the post stored has another text", "examples/rookery/Rookery/Domain/Txns.lean",
     "{ author := n, id, body, posted_s := at_s }", "{ author := n, id, body := ⟨\"x\", rfl⟩, posted_s := at_s }"),
    ("rookery post: the answer names another post", "examples/rookery/Rookery/Domain/Txns.lean",
     "    return .posted id", "    return .posted (id + 1)"),
    ("rookery post: an account that is not there posts", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if member?.isNone then return .noSuchAccount\n", ""),
    ("rookery delete: an account deletes another's post", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if ← RookeryDb.postsRef.delete (n, postId.val) then return .deleted",
     "  if (← RookeryDb.postsRef.deleteWhereCount (posts.col.id.eq postId.val)) > 0 then return .deleted"),
    ("rookery delete: the post stays", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if ← RookeryDb.postsRef.delete (n, postId.val) then return .deleted",
     "  if ← RookeryDb.postsRef.contains (n, postId.val) then return .deleted"),
    ("rookery delete: a post that is not the account's is answered deleted", "examples/rookery/Rookery/Domain/Txns.lean",
     "  else return .notYours", "  else return .deleted"),
    ("rookery follow: an account follows itself", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if whom = n then return .ownAccount\n", ""),
    ("rookery follow: an account that is not there is followed", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if me?.isNone || target?.isNone then return .noSuchAccount\n", ""),
    ("rookery follow: a follow past the limit is taken", "examples/rookery/Rookery/Domain/Txns.lean",
     "  if current ≥ maxFollowed then return .followLimit",
     "  if current > maxFollowed then return .followLimit"),
    ("rookery follow: the follow is stored the other way round", "examples/rookery/Rookery/Domain/Txns.lean",
     "{ follower := n, followee := whom }", "{ follower := whom, followee := n }"),
    ("rookery follow: nothing is stored", "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.followsRef.insert_ { follower := n, followee := whom }\n", ""),
    ("rookery unfollow: another account's follow is removed", "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.followsRef.delete_ (n, whom)", "  RookeryDb.followsRef.delete_ (whom, n)"),
    ("rookery unfollow: nothing is removed", "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.followsRef.delete_ (n, whom)\n", ""),
    ("rookery api: an account with no token is reached with token zero",
     "examples/rookery/Rookery/Domain/Queries.lean",
     ".filter (·.token == some token)", ".filter (·.token.getD ⟨0⟩ == token)"),
    ("rookery api: any token is taken", "examples/rookery/Rookery/Domain/Queries.lean",
     ".filter (·.token == some token)", ".filter fun _ => true"),
    ("rookery api: a change numbered below the last is taken", "examples/rookery/Rookery/Domain/Txns.lean",
     "    if seq.val < m.lastSeq.val then return .staleSeq",
     "    if seq.val < m.lastSeq.val && false then return .staleSeq"),
    ("rookery api: the number of the last change is not stored", "examples/rookery/Rookery/Domain/Txns.lean",
     "      RookeryDb.membersRef.replace_ { m with lastSeq := seq }\n", ""),
    ("rookery api: another action under a number used is answered as the first", "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.apiKeysKeys.once (keyOf n seq) op.text (do", "  RookeryDb.apiKeysKeys.once (keyOf n seq) \"\" (do"),
    ("rookery browser: no session cookie lets anyone in", "examples/rookery/Rookery/Web/Auth.lean",
     "  Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "    (fun now_s c =>\n"
     "      let user : BrowserUser := { name := c.name, session := c.session, kind := c.kind }\n"
     "      { user, at_s := Int64.ofNat now_s })\n"
     "    (.db fun c _ => sessionUserQuery s.config c)\n"
     "    (flash := some s.flash)\n"
     "    (onUnauthenticated := fun req => sessionGone req s)",
     "  { (Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "      (fun now_s c =>\n"
     "        let user : BrowserUser := { name := c.name, session := c.session, kind := c.kind }\n"
     "        { user, at_s := Int64.ofNat now_s })\n"
     "      (.db fun c _ => sessionUserQuery s.config c)\n"
     "      (flash := some s.flash)\n"
     "      (onUnauthenticated := fun req => sessionGone req s) :\n"
     "      AuthScheme RookeryDb BrowserUser RookeryError SessionCred)\n"
     "    with verify := fun _ _ => none }"),
    ("rookery browser: a session logged out still lets its cookie in",
     "examples/rookery/Rookery/Web/Auth.lean",
     "  (fun holder => if holder == some c.user.name.val then some c.user else none) <$>",
     "  (fun _ => some c.user) <$>"),
    ("rookery browser: a cookie is let in without its session's row",
     "examples/rookery/Rookery/Web/Auth.lean",
     "    (.db fun c _ => sessionUserQuery s.config c)",
     "    (.db fun c _ => pure (some c.user))"),
    ("rookery browser: a session is read at another time than the request's",
     "examples/rookery/Rookery/Web/Auth.lean",
     "at_s := Int64.ofNat now_s }", "at_s := 0 }"),
    ("rookery profile: the page depends on the member's password hash",
     "examples/rookery/Rookery/Web/Router.lean",
     "      (followsQuery (r.me.map (·.user.name)) r.captures)) with",
     "      (RookeryDb.membersRef.get r.captures >>= fun m => followsQuery\n"
     "        (m.map fun m => if m.hash.val.length > 100 then r.captures else ⟨\"root\", rfl⟩) r.captures)) with"),
    ("rookery api profile: the answer depends on the member's token",
     "examples/rookery/Rookery/Web/Router.lean",
     "  match ← HandlerM.total (profileQuery r.env.config r.captures r.params) with",
     "  match ← HandlerM.total (RookeryDb.membersRef.get r.captures >>= fun m =>\n"
     "      profileQuery r.env.config (if (m.bind (·.token)) == none then r.captures else ⟨\"root\", rfl⟩) r.params) with"),
    ("rookery profile: a profile reads the member's row, not only that it is there",
     "examples/rookery/Rookery/Domain/Queries.lean",
     "  DbM.both (RookeryDb.membersRef.contains n) (postsOf config n cursor?)",
     "  DbM.both ((·.any (·.token.isSome)) <$> RookeryDb.membersRef.get n) (postsOf config n cursor?)"),
    ("rookery api: a change is recorded under another account's key",
     "examples/rookery/Rookery/Domain/Txns.lean",
     "  RookeryDb.apiKeysKeys.once (keyOf n seq) op.text (do", "  RookeryDb.apiKeysKeys.once (keyOf ⟨\"root\", rfl⟩ seq) op.text (do"),

    ("rookery csrf: the browser's forms are let through whatever their origin and token",
     "examples/rookery/Rookery/Web/Auth.lean",
     "  Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "    (fun now_s c =>\n"
     "      let user : BrowserUser := { name := c.name, session := c.session, kind := c.kind }\n"
     "      { user, at_s := Int64.ofNat now_s })\n"
     "    (.db fun c _ => sessionUserQuery s.config c)\n"
     "    (flash := some s.flash)\n"
     "    (onUnauthenticated := fun req => sessionGone req s)",
     "  { (Auth.cookieScheme s.session s.keys s.origin SessionClaim.key\n"
     "      (fun now_s c =>\n"
     "        let user : BrowserUser := { name := c.name, session := c.session, kind := c.kind }\n"
     "        { user, at_s := Int64.ofNat now_s })\n"
     "      (.db fun c _ => sessionUserQuery s.config c)\n"
     "      (flash := some s.flash)\n"
     "      (onUnauthenticated := fun req => sessionGone req s) :\n"
     "      AuthScheme RookeryDb BrowserUser RookeryError SessionCred)\n"
     "    with customCheckCsrf := some fun _ _ => true }"),
    ("rookery csrf: the browser's forms are not checked", "examples/rookery/Rookery/Web/Router.lean",
     "    defaultPolicy := some { body_max := some s.config.maxBody_bytes, cache := some .noStore }",
     "    defaultPolicy := some { body_max := some s.config.maxBody_bytes, cache := some .noStore, csrf := false }"),
    ("rookery api: a change is made as another account than the bot's",
     "examples/rookery/Rookery/Web/Router.lean",
     "HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq act⟩",
     "HandlerM.cmd ⟨⟨\"root\", rfl⟩, .api r.now_s r.me.user.generation seq act⟩"),
    ("rookery api: the bot let in is the one the row read names, which only a keyed store makes the token's",
     "examples/rookery/Rookery/Web/Auth.lean",
     "  (·.map fun _ => { name := c.name, generation := c.generation }) <$>",
     "  (·.map fun m => { name := m.name, generation := c.generation }) <$>"),
    ("rookery api: the router mounts the API behind a scheme that lets in another member",
     "examples/rookery/Rookery/Web/Router.lean",
     "  Http.Router.of [(browserSubRouter s).mount, (apiSubRouter s).mount]",
     "  Http.Router.of [(browserSubRouter s).mount, (SubRouter.mount { apiSubRouter s with auth := { apiAuth s with resolve := .db (fun c _ => pure (some ({ name := ⟨\"root\", rfl⟩, generation := c.generation } : BotUser))) } })]"),
    ("rookery api: a change carries another token generation than the bot's",
     "examples/rookery/Rookery/Web/Router.lean",
     "HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq act⟩",
     "HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation.next seq act⟩"),
    ("rookery api: a token is let in without the member's row",
     "examples/rookery/Rookery/Web/Auth.lean",
     "  (·.map fun _ => { name := c.name, generation := c.generation }) <$>\n    bearerQuery c.name c.generation",
     "  pure (some { name := c.name, generation := c.generation })"),
    ("rookery signUp: the hash stored is of no password", "examples/rookery/Rookery/Web/Router.lean",
     "      (r.env.password.hash salt.val salt.property password).map PasswordHash.ofPhc",
     "      (r.env.password.hash salt.val salt.property \"\").map PasswordHash.ofPhc"),
    ("rookery logIn: a hash stored again is of no password", "examples/rookery/Rookery/Web/Auth.lean",
     "    | .rehash => .right hash ((s.password.hash salt h password).map PasswordHash.ofPhc)",
     "    | .rehash => .right hash ((s.password.hash salt h \"\").map PasswordHash.ofPhc)"),
    ("rookery signUp: the form passes on another password than the one sent",
     "examples/rookery/Rookery/Web/Router.lean",
     "  return (name, password, if bot then .bot else .person)",
     "  return (name, password.toUpper, if bot then .bot else .person)"),
    ("rookery logIn: the check is not against the hash read", "examples/rookery/Rookery/Web/Router.lean",
     "    check r.env salt.val salt.property password stored",
     "    check r.env salt.val salt.property password none"),
    ("rookery timeline: a timeline shows every account's posts",
     "examples/rookery/Rookery/Domain/Queries.lean",
     "  RookeryDb.postsRef.scanKeysetFilter\n    ((QueryFilter.ofWhere (posts.col.author.eq n)).or\n      (QueryFilter.inSubquery posts.col.author RookeryDb.followsRef follows.col.followee\n        (follows.col.follower.eq n)))",
     "  RookeryDb.postsRef.scanKeysetFilter (QueryFilter.ofWhere .true_)"),
    ("rookery api timeline: a bot reads another account's timeline",
     "examples/rookery/Rookery/Web/Router.lean",
     "    (← HandlerM.total (timelineQuery r.env.config r.me.user.name r.params))",
     "    (← HandlerM.total (timelineQuery r.env.config ⟨\"ann\", rfl⟩ r.params))"),
    ("rookery logIn: the form checks the rule for new passwords", "examples/rookery/Rookery/Web/Router.lean",
     "  let password ← Form.present Field.password.key \"A password is required.\"\n",
     "  let password ← Form.present Field.password.key \"A password is required.\"\n"
     "  Form.check Field.password.key (16 ≤ password.length) \"too short\"\n"),
    ("rookery home: the timeline shown is not the one read", "examples/rookery/Rookery/Web/Router.lean",
     "        return page (HomePage (viewer r.csrf me) posts (some live) r.flash older)",
     "        return page (HomePage (viewer r.csrf me) [] (some live) r.flash older)"),
    ("rookery home: the timeline shown is not live", "examples/rookery/Rookery/Web/Router.lean",
     "        return page (HomePage (viewer r.csrf me) posts (some live) r.flash older)",
     "        return page (HomePage (viewer r.csrf me) posts none r.flash older)"),
    ("rookery home: the live timeline is read whether or not its session is open",
     "examples/rookery/Rookery/Domain/Queries.lean",
     "  if (← config.sessionTable.holder sid.val at_s) == some n.val then",
     "  if (fun _ => true) (← config.sessionTable.holder sid.val at_s) then"),
    ("rookery home: a member reads another account's timeline",
     "examples/rookery/Rookery/Web/Router.lean",
     "      (watchTimelineQuery r.env.config r.now_s me.user.name me.user.session r.params) fun",
     "      (watchTimelineQuery r.env.config r.now_s ⟨\"ann\", rfl⟩ me.user.session r.params) fun"),

    # examples/site has no store and no command; its one write is the theme's cookie.
    ("site theme: the theme is not switched", "examples/site/Site/Web.lean",
     "  let next : SessionPrefs := { theme := (readPrefs s now_s request).theme.toggle }",
     "  let next : SessionPrefs := { theme := (readPrefs s now_s request).theme }"),
    ("site theme: the cookie is not written", "examples/site/Site/Web.lean",
     "  | some cookie => back.setCookie cookie",
     "  | some _ => back"),
    ("site theme: the preferences are never sealed", "examples/site/Site/Web.lean",
     "  match s.prefs.make s.keys now_s prefsTtl_s next with",
     "  match (none : Option Http.Cookie) with"),
    ("site home: the home page is not in the reader's theme", "examples/site/Site/Web.lean",
     "  | .home => .html (HomePage prefs host).document",
     "  | .home => .html (HomePage {} host).document"),
    ("site home: the server reads no reader's preferences", "examples/site/Site/Web.lean",
     "  endpoints := pages .server (readPrefs s) ++ [",
     "  endpoints := pages .server (fun _ _ => {}) ++ ["),
    ("site home: the preference cookie is not read", "examples/site/Site/Web.lean",
     "  (s.prefs.read s.keys now_s req).getD {}",
     "  ((none : Option SessionPrefs)).getD {}"),
    ("site router: a post from another origin is let through", "examples/site/Site/Web.lean",
     "  auth := { origin := some s.origin }",
     "  auth := { origin := some s.origin, customCheckCsrf := some fun _ _ => true }"),
    ("site router: a wrong method is answered 404", "examples/site/Site/Web.lean",
     "  Http.Router.of [(subRouter s).mount]",
     "  { Http.Router.of [(subRouter s).mount] with\n"
     "    onMethodNotAllowed := fun _ _ => Http.Response.text \"\" 404 }"),
    ("site router: two routes answer one request", "examples/site/Site/Web.lean",
     "    .static \"assets\" [stylesheet]\n  ]",
     "    .static \"assets\" [stylesheet],\n    .read \"again\" Routes.about .anon fun _ => return .text \"\"\n  ]"),
    ("site export: two routes answer one request", "examples/site/Site/Web.lean",
     "pages .files (fun _ _ => {}) ++ [.static \"assets\" [stylesheet]] } :",
     "pages .files (fun _ _ => {}) ++ [.static \"assets\" [stylesheet], .static \"again\" [stylesheet]] } :"),
]

# Mutants the proofs do not kill and the tests do, each with the reason no theorem is asked.
TESTED = {
    "chat web: a line said to htmx reloads the page":
        "which answer a said line gets is a view's markup and a header, which no theorem states: "
        "the Loopback test asks the answer to htmx for the empty form and no `HX-Redirect`",
    "chat web: a room with no id left is answered as a server fault":
        "a response's status has no theorem but the router's own (`405`, CSRF): the Loopback test "
        "says a line in a room whose latest id is `Int64.maxValue` and asks for `422` and why",
    "chat web: a room with no id left is answered without why":
        "which error a form shows is a view's markup, which no theorem states: the Loopback test "
        "asks the answer to a full room for why beside the field",
    "chat web: a refused line is answered as said":
        "a response's status has no theorem but the router's own (`405`, CSRF): the Loopback tests and "
        "the model check of refusals ask for `422`, and `Line` keeps a refused text out of the store",
    "payments answers: an order placed under another key is answered placed":
        "`Web.Said` is the answers' table, data the Loopback tests read through the router; a "
        "theorem of it would restate the table",
    "payments answers: a webhook that settles its order says it changed nothing":
        "as the mutant before: an arm of the answers' table, read by the tests through the router",
    "shelf route uploaded: a store that gave no answer is said not to hold the file":
        "what a route answers each outcome with is a page and a status, checked by the Loopback "
        "tests; the theorems are of what the commands store and whom they are made as",
    "shelf route upload: a stored upload's form is shown again":
        "which page a read shows is markup, which no theorem states: the Loopback test asks for "
        "`404` on a stored upload's page",
    "shelf members: a domain admits its subdomains' addresses":
        "`domain_needs_attestation` states a domain entry through `atDomain`, whose text matching "
        "no theorem restates: the setup tests ask that an address at a subdomain is not admitted",
    "shelf route upload: an expired form is shown":
        "which page a read shows is markup, which no theorem states: the Loopback test asks for "
        "`410` at the form's expiry",
    "payments place: a key used again for another amount is answered as before":
        "`placeOrder_payload_mismatch` assumes the two fingerprints differ: that `placeHash` "
        "tells two payloads apart is that two decimal numbers around a colon can be split, a "
        "proof about text longer than any the shop has",
    "rookery logIn: the form checks the rule for new passwords":
        "what a form reads is not stated by a theorem: the test logs a member in after the rule "
        "for new passwords is raised past their password",
    "rookery visitor: an IPv4-mapped address is another visitor than its IPv4 address":
        "which address a visitor is, is text the key prints; no theorem is about `Ip.print`, so "
        "the test compares the keys of a mapped address and its IPv4 address",
    "rookery visitor: with no address, every visitor is one":
        "whom the router counts a request against is a fact of the request's address, which no "
        "theorem of the router states: the test locks out one name with no address and logs "
        "another in",
    "rookery logIn: the newest session is closed, not the oldest":
        "`logIn_commits` leaves open which sessions a log-in at the limit closes: "
        "the order is a merge sort of a scan, with no lemma about either",
    "mirror serve: an object the bucket does not hold is said not answered":
        "`performCall` is the IO adapter, which no theorem states (the theorems are of the route "
        "given the bucket's answer): the served test asks the fake S3 for a name it holds nothing "
        "under, and for `404`",
    "mirror serve: an object larger than file_max_bytes is served":
        "as the mutant before: `performCall` is the IO adapter, so the served test puts an object "
        "one byte larger than `file_max_bytes` in the fake S3, and asks for `502`",
    "mirror memory: the breaker is stepped under the cache's config":
        "which variable a setting is read from is the environment's reader, which no theorem "
        "states (the theorems hold under every config): the config tests read each variable at "
        "and one past its bounds",
    "counter increment: the page answered at the limit has no element the form's htmx targets":
        "a view's markup has no theorem: that each `hx-target` id is on the page it is rendered "
        "on is `Page.missingTargets`, which the test asks of the page answered at the limit",
    "counter increment: the page answered at the limit to a browser without htmx is not a page":
        "as the mutant before: which page a refusal is answered on is markup, which the test "
        "reads as a whole page with one `html` element",
}

LIMIT_S = dict(build=1800, test=600)


def app_of(path):
    """The application's directory: `examples/<name>`."""
    return "/".join(path.split("/")[:2])


def declaration(lines, number):
    """The declaration or command that holds line `number` (from 1) of `lines`: `theorem
    say_visible`, or `gate Chat.say_visible` for a `lanes_gate` of the axiom gate."""
    cur = lines[number - 1] if 1 <= number <= len(lines) else ""
    for text in reversed(lines[:number]):
        if m := re.search(r"\blanes_gate\s*\[(.*)", text):
            # If the error is on a theorem line inside a multi-line `lanes_gate [...]`, name it.
            if text != cur:
                if item := re.match(r"\s*([^\s,\[\]]+)", cur.split("--", 1)[0]):
                    return f"gate {item.group(1)}"
            body = m.group(1).split("]", 1)[0]
            first = next((p.strip() for p in body.split(",") if p.strip()), "")
            return f"gate {first}" if first else "gate"
        if m := mutants.DECLARATION.match(text):
            name = re.match(r"\s*([^\s:({\[]+)", text[m.end():])
            return f"{m.group(1)} {name.group(1)}" if name else m.group(1)
    return "no declaration"


def build_verdict(code, out, limit_s, read=lambda path: []):
    """How a build of a mutant ended: `passed`; `proved` at a Lean error in `Proofs/` or in a
    theorem of the application's own code, with the first place and each declaration that
    stopped building (`read` gives a file's lines); `tested` at one in `Tests/` only; `invalid`
    at one in the application's own code outside a theorem; and `error` when the build fails
    with no Lean error at a line or for a reason of the machine, which is no kill."""
    if code is None:
        return "error", f"the build had not ended after {limit_s} s"
    if code == 0:
        return "passed", "builds"
    if code < 0 or code > 128:
        return "error", f"the build was stopped by a signal (code {code})"
    if infra := INFRASTRUCTURE.search(out):
        return "error", f"the build failed on the machine ({infra.group(0)})"
    places = sorted({(p, int(n)) for p, n in LEAN_ERROR.findall(out)})
    if not places:
        errors = [t.strip() for t in out.splitlines() if "error" in t]
        return "error", ("the build failed with no Lean error at a line"
                         f" ({errors[0] if errors else 'nothing reported'})")
    def proof(q, k):
        return q.startswith("Proofs/") or (
            not q.startswith("Tests/")
            and declaration(read(q), k).split(" ", 1)[0] in ("theorem", "lemma"))
    for p, n in places:
        if not p.startswith("Tests/") and not proof(p, n):
            match = next(m for m in LEAN_ERROR.finditer(out)
                         if m[1] == p and int(m[2]) == n)
            detail = out[match.end():].split("\nerror:", 1)[0]
            return "invalid", f"{p}:{n} does not build: {' '.join(detail.split())[:400]}"
    proofs = [(q, k) for q, k in places if proof(q, k)]
    if not proofs:
        p, n = places[0]
        return "tested", f"{p}:{n} does not build"
    p, n = proofs[0]
    stopped = list(dict.fromkeys(declaration(read(q), k) for q, k in proofs))
    more = f", and {len(stopped) - 1} more ({', '.join(stopped[1:])})" if stopped[1:] else ""
    return "proved", f"{p}:{n}, {stopped[0]}{more}"


def test_verdict(how, word):
    """The verdict of `mutants.verdict` on the tests, as this gate names it."""
    return {"failed": "tested", "passed": "survived"}.get(how, how), word


def verdict(app):
    """How the application in `app` ends as its code now is: its proofs, then its tests."""
    def read(path):
        try:
            return pathlib.Path(app, path).read_text().splitlines()
        except OSError:
            return []
    for target in ("+Proofs.Axioms", "check"):
        code, out = sh(f"lake build {target}", app, LIMIT_S["build"])
        how, word = build_verdict(code, out, LIMIT_S["build"], read)
        if how != "passed":
            return how, word
    return test_verdict(*mutants.verdict(dict(cwd=app, build="true", run="lake test",
                                              limit_s=LIMIT_S["test"])))


WORDS = {
    "proved": "proved  ", "tested": "tested  ", "unlisted": "UNLISTED", "listed": "LISTED  ",
    "survived": "SURVIVED", "invalid": "INVALID ", "stale": "STALE   ", "hung": "HUNG    ",
    "crashed": "CRASHED ", "error": "ERROR   ", "missing": "MISSING ",
}


def gate(entries, verdicts, tested, names=None):
    """The lines of the report, the count of each verdict for each application, and whether the
    gate fails. `verdicts` gives a mutant's name its (how, word); a `tested` mutant that `tested`
    does not list is `unlisted`, and one it lists that a proof kills is `listed`: both fail, as
    does every verdict but `proved` and `tested`, and a name `tested` lists that is not among
    `names`, every mutant's (those of `entries` unless given)."""
    lines, counts, failed = [], {}, False
    for name, path, *_ in entries:
        how, word = verdicts.get(name, ("missing", "no verdict"))
        if how == "tested" and name not in tested:
            how, word = "unlisted", f"{word}; no proof fails, and TESTED does not list it"
        elif how == "tested":
            word = f"{word}; listed: {tested[name]}"
        elif how == "proved" and name in tested:
            how, word = "listed", f"{word}; a proof fails, so it is not for TESTED"
        row = counts.setdefault(app_of(path), {})
        row[how] = row.get(how, 0) + 1
        failed = failed or how not in ("proved", "tested")
        lines.append(f"{WORDS[how]} {name}: {word}")
    for name in tested:
        if name not in (names or {name for name, *_ in entries}):
            failed = True
            lines.append(f"UNKNOWN  {name}: TESTED lists it, and it is no mutant")
    return lines, counts, failed


def table(counts):
    """The report's table: for each application its mutants, those a proof kills, those only a
    test kills, and those nothing kills; anything else is a problem of the run."""
    columns = ("mutants", "killed by proofs", "killed by tests (listed)", "survive all", "other")
    total = {}
    for row in counts.values():
        for how, n in row.items():
            total[how] = total.get(how, 0) + n
    rows = []
    for app, row in [*counts.items(), ("total", total)]:
        n = sum(row.values())
        kept = (row.get("proved", 0), row.get("tested", 0), row.get("survived", 0))
        rows.append((app.removeprefix("examples/"), n, *kept, n - sum(kept)))
    width = max(len(r[0]) for r in rows)
    return [" " * width + "".join(f"  {c}" for c in columns)] + [
        f"{r[0]:<{width}}" + "".join(f"  {v:>{len(c)}}" for v, c in zip(r[1:], columns))
        for r in rows]


def report(entries, verdicts):
    """Prints the verdicts and the table, and exits as the gate does."""
    lines, counts, failed = gate(entries, verdicts, TESTED, {name for name, *_ in MUTANTS})
    print("\n".join(lines + table(counts)))
    sys.exit(1 if failed else 0)


def run(app, entries, save):
    """The verdicts of the mutants of one application, after its baseline; `save` is given
    the report so far."""
    found = {"baseline": [], "verdicts": {}}
    how, word = verdict(app)
    print(f"baseline {app}: {word}", file=sys.stderr, flush=True)
    if how != "survived":
        found["baseline"].append(f"{app} as it is: {word}")
        save(found)
        return found
    for name, path, old, new in entries:
        file = pathlib.Path(path)
        source = file.read_text()
        if source.count(old) != 1:
            how, word = "stale", f"the text to change is not in {path} exactly once"
        else:
            with mutated(file, source.replace(old, new)):
                how, word = verdict(app)
        found["verdicts"][name] = (how, word)
        save(found)
        print(f"{WORDS[how]} {name}: {word}", file=sys.stderr, flush=True)
    sh("lake build +Proofs.Axioms check", app, LIMIT_S["build"])
    return found


def run_apart(apps, wanted, jobs):
    """The same, `jobs` applications at once, each in a process of its own. A run that is
    stopped stops them, and each writes back the file it mutated."""
    children, stopping = [], []
    with tempfile.TemporaryDirectory() as tmp:
        def one(app):
            file = pathlib.Path(tmp, app.replace("/", "-") + ".json")
            if not stopping:
                children.append(subprocess.Popen(
                    [sys.executable, __file__, *wanted, "--only", app, "--json", str(file)]))
                children[-1].wait()
            if not file.exists():
                return {"baseline": [f"{app}: its run ended with no report"], "verdicts": {}}
            return json.loads(file.read_text())
        pool = concurrent.futures.ThreadPoolExecutor(jobs)
        try:
            return list(pool.map(one, apps))
        finally:
            stopping.append(True)
            pool.shutdown(wait=False, cancel_futures=True)
            for child in children:
                if child.poll() is None:
                    child.terminate()
            for child in children:
                child.wait()


def main():
    args = sys.argv[1:]
    if {"--help", "-h"} & set(args):
        print(__doc__.strip())
        return
    mutants.stop_on_signals()
    value = {}
    for flag in ("--jobs", "--json", "--only"):
        if flag in args:
            k = args.index(flag)
            if k + 1 == len(args):
                sys.exit(f"{flag} needs a value")
            value[flag] = args.pop(k + 1)
            args.pop(k)
    unknown = [a for a in args if a.startswith("-") and a != "--list"]
    if unknown:
        sys.exit(f"unknown option {unknown[0]}: see --help")
    wanted = [a for a in args if not a.startswith("--")]
    chosen = [m for m in MUTANTS if not wanted or any(w in m[0] for w in wanted)]
    chosen = [m for m in chosen if value.get("--only", app_of(m[1])) == app_of(m[1])]
    if not chosen:
        sys.exit("no mutant is chosen")
    if "--list" in args:
        for name, path, *_ in chosen:
            print(f"{name}\n    {path}")
        print(f"{len(chosen)} mutants")
        return
    apps = list(dict.fromkeys(app_of(m[1]) for m in chosen))

    def save(found):
        if "--json" in value:
            pathlib.Path(value["--json"]).write_text(json.dumps(found, indent=1) + "\n")

    jobs = int(value.get("--jobs", 1))
    if jobs > 1 and len(apps) > 1:
        reports = run_apart(apps, wanted, jobs)
    else:
        reports = [run(app, [m for m in chosen if app_of(m[1]) == app], save) for app in apps]
    if "--json" in value:
        return
    baseline = [b for r in reports for b in r["baseline"]]
    if baseline:
        sys.exit("\n".join(f"BASELINE {b}" for b in baseline))
    report(chosen, {name: tuple(v) for r in reports for name, v in r["verdicts"].items()})


if __name__ == "__main__":
    main()
