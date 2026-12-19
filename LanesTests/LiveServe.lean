/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.HttpPieces

/-! Live routes served over HTTP on `Router` + `Site.serve` using stateless POST +
`?sub=<handle>` subscriptions (`Lanes/Web/IO/Live.lean`): live tokens, version and `lanes-rewatch`
headers, push-on-notify invalidations, in-place upsert/remove/close, DB-backed `checkAuth`
revocation, token/session expiry, 2-instance stateless `__lanes_live` cookie hydration, bounds,
and `live.js` serving. -/

namespace LanesTests.LiveServe

open Lanes Lanes.Db Lanes.Http Std.Async

lanes_data structure LiveNoteRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table lanes_live_notes key id

lanes_data schema LiveNotesDb where
  notes : lanes_live_notes

def notes : TableCodec Int64 (Int64 × String) where
  table := lanes_live_notes.table
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl
  toRow_of_ofRow {r v} h := by split at h <;> cases h; rfl
  encodeKey i := [.int i]
  decodeKey | [.int i] => some i | _ => none
  keyOf p := p.1
  decodeKey_encodeKey _ := rfl
  encodeKey_decodeKey {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encodeKey_keyOf _ := rfl

def readQ (id : Int64) : QueryM LiveNotesDb String (Option LiveNoteRow) :=
  LiveNotesDb.notesRef.get id

def spanQ : Nat → QueryM LiveNotesDb String (Option LiveNoteRow)
  | 0 => pure none
  | n + 1 => do discard <| readQ (Int64.ofNat n); spanQ n

def writeTxn (id : Int64) (body : String) : TxnM LiveNotesDb String Unit :=
  discard <| LiveNotesDb.notesRef.upsert { id, body }

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

def router : Router LiveNotesDb String (TxnM LiveNotesDb String) :=
  Router.of [SubRouter.mount ({ name := "main", endpoints := [
        Endpoint.read "note" (Route.get ("notes" /> .slug)) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun r =>
            match r.captures.text.toInt? with
            | some i =>
              HandlerM.live r.request (readQ (Int64.ofInt i)) fun
                | .ok (a, _) => return Response.text s!"{a.map (·.body)}"
                | .error e => return Response.text e 500
            | none => return Response.text "not found\n" 404),
        Endpoint.read "span" (Route.get ("span" /> .slug)) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun r =>
            match r.captures.text.toNat? with
            | some k =>
              HandlerM.live r.request (spanQ k) fun
                | .ok (a, _) => return Response.text s!"{a.map (·.body)}"
                | .error e => return Response.text e 500
            | none => return Response.text "not found\n" 404),
        Endpoint.writeGet "write" (Route.get ("write" /> .slug </> .slug)) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun r => do
            let (n, body) := r.captures
            match n.text.toInt? with
            | some i =>
              match ← HandlerM.cmd (writeTxn (Int64.ofInt i) body.text) with
              | .ok () => return Response.text "ok"
              | .error e => return Response.text e 500
            | none => return Response.text "not found\n" 404)] } :
      SubRouter LiveNotesDb String (TxnM LiveNotesDb String) Unit)]

def key : ByteArray := "a key of the tests, thirty-two bytes".toUTF8

def get (port : UInt16) (path : List String) (headers : List (String × String) := []) : IO Response :=
  Client.fetch port { method := .get, path, headers }

def subStream (port : UInt16) (handle : String) (enough : List Sse.Event → Bool)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) (timeout_ms : Nat := 5000)
    (headers : List (String × String) := []) : IO (List Sse.Event) :=
  Client.events port { method := .get, path := Live.streamPath, query := [("sub", handle)], headers } enough
    (timeout_ms := timeout_ms) (onEvent := onEvent)

/-- The origin the tests' pages are served from. -/
def origin : String := "http://127.0.0.1"

/-- `POST /_lanes/live` of `req` with no `Origin`: a request `Testing.Live.post`, which always
sends the page's origin, does not make, for the test that the server refuses it. -/
def postWithoutOrigin (port : UInt16) (req : Live.SubRequest) : IO Response :=
  Client.fetch port
    { method := .post, path := Live.streamPath, headers := [("content-type", "application/json")]
      body := req.toJson.compress.toUTF8 }

/-- The `Cookie` header of `cookies`, none when there are none. -/
def cookieHdr (cookies : List (String × String)) : List (String × String) :=
  if cookies.isEmpty then [] else [("cookie", cookieHeader cookies)]

def named (name : String) (es : List Sse.Event) : List String :=
  (es.filter (·.event == some name)).map (·.data)

/-- Create a subscription via `POST /_lanes/live` for `tokens`, then stream via `GET /_lanes/live?sub=`. -/
def subWatch (port : UInt16) (tokens : List String) (enough : List Sse.Event → Bool)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) (timeout_ms : Nat := 5000) :
    IO (List Sse.Event) := do
  match ← Testing.Live.subscribe port origin tokens with
  | some sub => sub.events port enough timeout_ms onEvent
  | none => return []

/-- The tests on any store + `Announcements` (Memory, PostgreSQL, or SQLite). -/
def serving (label : String)
    (store : Db.Store LiveNotesDb String)
    (ann : Announcements) (settle_ms : Nat) : IO (List (String × Bool)) := do
  let running ← Http.serve
    (Site.serve router store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000 }
                 announcements := some ann }))
    { port := 0, poll_ms := 20 }
  let port := running.port
  IO.sleep settle_ms.toUInt32
  discard <| get port ["write", "1", "a"]
  let first ← get port ["notes", "1"]
  let token := (first.header? Live.tokenHeader).getD ""
  let again ← get port ["notes", "1"] [(Live.watchingHeader, token)]
  let other ← get port ["notes", "2"] [(Live.watchingHeader, token)]
  let wrote ← IO.mkRef false
  let told ← subWatch port [token] (fun es => !(named "changed" es).isEmpty) fun e => do
    let already ← wrote.get
    if e.event == some "watching" && !already then
      wrote.set true
      discard <| get port ["write", "1", "b"]
  -- `told` may have been told of write "a", heard after its watch; `token` did not see "b", so a watch under it is told once "b" is heard.
  let heard ← subWatch port [token] (fun es => !(named "changed" es).isEmpty)
  let fresh := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let nine := ((← get port ["notes", "9"]).header? Live.tokenHeader).getD ""
  let wroteNine ← IO.mkRef false
  let apart ← subWatch port [fresh, nine] (fun es => !(named "changed" es).isEmpty) fun e => do
    let already ← wroteNine.get
    if e.event == some "watching" && !already then
      wroteNine.set true
      discard <| get port ["write", "9", "z"]
  -- POST subscription handle API: create, attach via ?sub=<handle>, in-place upsert without SSE teardown, remove, close.
  let subTok1 := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let subTok2 := ((← get port ["notes", "2"]).header? Live.tokenHeader).getD ""
  let subCreateRes ← Testing.Live.post port origin (.create [{ id := 0, token := subTok1 }])
  let subHandle := match Testing.Live.answer? subCreateRes with | some (.subscribed h _ _ _) => h | _ => ""
  let subCookies := Testing.Live.liveCookies [] subCreateRes
  let subUpserted ← IO.mkRef false
  let subUpsertOk ← IO.mkRef false
  let subRem ← IO.mkRef ({ status := 0 } : Response)
  let subClose ← IO.mkRef ({ status := 0 } : Response)
  -- A handle lives while its stream is open: what the client sends on it, it sends meanwhile.
  let subEvents ← if subHandle.isEmpty then pure [] else
    subStream port subHandle (fun es => !(named "changed" es).isEmpty) fun e => do
      let already ← subUpserted.get
      let removed ← subRem.get
      if e.event == some "watching" && !already then
        subUpserted.set true
        let upRes ← Testing.Live.post port origin (.upsert subHandle [{ id := 1, token := subTok2 }])
        subUpsertOk.set (upRes.status == 200)
        IO.sleep 50
        discard <| get port ["write", "2", "post_upsert"]
      else if e.event == some "changed" && removed.status == 0 then
        subRem.set (← Testing.Live.post port origin (.remove subHandle [0]) subCookies)
        subClose.set (← Testing.Live.post port origin (.close subHandle) subCookies)
  let subRemRes ← subRem.get
  let subCloseRes ← subClose.get
  let subAfterClose ← if subHandle.isEmpty then pure ({ status := 0 } : Response) else Testing.Live.post port origin (.upsert subHandle [{ id := 2, token := subTok1 }])
  let subUpsertWasOk ← subUpsertOk.get
  let forgedPost ← Testing.Live.post port origin (.create [{ id := 0, token := "x" ++ token }])
  let manyPost ← Testing.Live.post port origin (.create ((List.range (Live.subWatches_max + 1)).map fun i => { id := i, token }))
  let script ← get port Live.scriptPath
  let small ← get port ["span", "2"]
  let large ← get port ["span", "40"] [(Live.watchingHeader, (small.header? Live.tokenHeader).getD "")]
  let oversized ← Client.fetch port
    { method := .get, path := ["span", "2"]
      query := [("pad", String.ofList (List.replicate (Live.token_max + 20) 'a'))]
      headers := [(Live.watchingHeader, (small.header? Live.tokenHeader).getD "")] }
  running.stop.block
  let rechecking ← Http.serve
    (Site.serve router store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 200 }
                 announcements := some ann }))
    { port := 0, poll_ms := 20 }
  let port := rechecking.port
  IO.sleep settle_ms.toUInt32
  let quiet := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let rechecked ← subWatch port [quiet] (fun es => !(named "changed" es).isEmpty)
  rechecking.stop.block
  let capped ← Http.serve
    (Site.serve router store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], cfg := { conns_max := 1 }, recheck_ms := 600000 }
                 announcements := some ann }))
    { port := 0, poll_ms := 20 }
  let capPort := capped.port
  IO.sleep settle_ms.toUInt32
  let capTok := ((← get capPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let capCreate ← Testing.Live.post capPort origin (.create [{ id := 0, token := capTok }])
  let capHandle := match Testing.Live.answer? capCreate with | some (.subscribed h _ _ _) => h | _ => ""
  let capCookies := Testing.Live.liveCookies [] capCreate
  let capFull ← IO.mkRef ([] : List String)
  let capDone ← IO.mkRef false
  discard <| subStream capPort capHandle (fun _ => false) (timeout_ms := 600) fun e => do
    let already ← capDone.get
    if e.event == some "watching" && !already then
      capDone.set true
      let postFull ← Testing.Live.post capPort origin (.create [{ id := 0, token := capTok }])
      let second ← Client.events capPort
        { method := .get, path := Live.streamPath, headers := cookieHdr capCookies }
        (fun es => !(named "full" es).isEmpty) (timeout_ms := 1000)
      if postFull.status == 503 && Testing.Live.answer? postFull == some (.err "full" "conns_max") then
        capFull.set (named "full" second)
  let capGot ← capFull.get
  capped.stop.block
  -- SSE token expiry re-check on subsequent pulls: token valid for 2 s stops stream once expired.
  let expSrv ← Http.serve
    (Site.serve router store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], token_s := 2, recheck_ms := 600000 }
                 announcements := some ann }))
    { port := 0, poll_ms := 50 }
  let expPort := expSrv.port
  IO.sleep settle_ms.toUInt32
  let expTok := ((← get expPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let expEvents ← subWatch expPort [expTok] (fun es => !(named "denied" es).isEmpty) (timeout_ms := 4500)
  expSrv.stop.block
  -- SSE session re-check on subsequent pulls: a session that ends mid-stream triggers denied.
  let sessEnd := (← Clock.wallMs) / 1000 + (settle_ms + 999) / 1000 + 2
  let sessSrv ← Http.serve
    (Site.serve router store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000
                           sessionOf := fun req => if req.arrived_ms / 1000 < sessEnd then some "sess-1" else none }
                 announcements := some ann }))
    { port := 0, poll_ms := 50 }
  let sessPort := sessSrv.port
  IO.sleep settle_ms.toUInt32
  let sessTok := ((← get sessPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let sessEvents ← subWatch sessPort [sessTok] (fun es => !(named "denied" es).isEmpty) (timeout_ms := 4500)
  sessSrv.stop.block
  -- Pure QueryM DB-backed session revocation (Router.liveCheckSession): writing a revocation row in
  -- the store emits `expired` on open SSE and rejects subsequent POST subscriptions with 401.
  let revRouter : Router LiveNotesDb String (TxnM LiveNotesDb String) :=
    { router with
      liveCheckSession := some fun sess => do
        return ((← readQ (-99)).map (·.body) != some sess) }
  discard <| (store.txn "clear-rev" (← Moment.read) (LiveNotesDb.notesRef.delete_ (-99))).block
  let revSrv ← Http.serve
    (Site.serve revRouter store id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000, revocationCheck_ms := 80
                           sessionOf := fun _ => some "sess-rev" }
                 announcements := some ann }))
    { port := 0, poll_ms := 30 }
  let revPort := revSrv.port
  IO.sleep settle_ms.toUInt32
  let revTok := ((← get revPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let revCreate ← Testing.Live.post revPort origin (.create [{ id := 0, token := revTok }])
  let revHandle := match Testing.Live.answer? revCreate with | some (.subscribed h _ _ _) => h | _ => ""
  let revFlipped ← IO.mkRef false
  let revEvents ← if revHandle.isEmpty then pure [] else
    subStream revPort revHandle (fun es => !(named "expired" es).isEmpty) (timeout_ms := 3000) fun e => do
      let already ← revFlipped.get
      if e.event == some "watching" && !already then
        revFlipped.set true
        discard <| (store.txn "revoke" (← Moment.read) (writeTxn (-99) "sess-rev")).block
  let revPostAfter ← Testing.Live.post revPort origin (.create [{ id := 0, token := revTok }])
  revSrv.stop.block
  -- Shell.start cleans up background threads cleanly when announcements.listen throws.
  let failedStart ← (Live.Shell.start { keys := [⟨0, Hmac.Key.of key⟩], tick_ms := 20, jitter_ms := 5 }
    { current := ⟨0, Hmac.Key.of key⟩ }
    { listen := fun _ => throw (.userError "boom") }).toBaseIO
  return [
    (s!"{label}: a live route answers with its version, its token, and lanes-rewatch 1 when unwatched",
      first.status == 200 && ((first.header? "lanes-version").bind Live.version?).isSome
        && !token.isEmpty && first.header? Live.rewatchHeader == some "1"),
    (s!"{label}: fetched again under a token that covers what it read, lanes-rewatch is 0",
      again.header? Live.rewatchHeader == some "0"),
    (s!"{label}: a route the token does not name is watched again",
      other.header? Live.rewatchHeader == some "1"),
    (s!"{label}: the stream opens, and a write to what a route read is told as its index",
      named "watching" told == ["1"] && named "changed" told == ["0"]),
    (s!"{label}: a write to a row a route did not read is not told",
      named "changed" heard == ["0"] && named "watching" apart == ["2"] && named "changed" apart == ["1"]),
    (s!"{label}: POST subscription handle supports create, ?sub= SSE, in-place upsert without teardown, remove, and close",
      subCreateRes.status == 200 && !subHandle.isEmpty && subUpsertWasOk
        && named "watching" subEvents == ["1"] && named "changed" subEvents == ["1"]
        && subRemRes.status == 200 && subCloseRes.status == 200 && subAfterClose.status == 404),
    (s!"{label}: DB-backed checkAuth revocation emits expired on SSE and rejects POST with 401",
      revCreate.status == 200 && !revHandle.isEmpty
        && named "watching" revEvents == ["1"] && !(named "expired" revEvents).isEmpty
        && revPostAfter.status == 401),
    (s!"{label}: a watch nothing wrote to is told by a re-check, within recheck_ms",
      named "changed" rechecked == ["0"]),
    (s!"{label}: a stream past conns_max receives full",
      capGot == ["conns_max"]),
    (s!"{label}: a stream whose watch token expires stops with denied on subsequent pulls",
      named "watching" expEvents == ["1"] && !(named "denied" expEvents).isEmpty),
    (s!"{label}: a stream whose session expires mid-stream stops with denied on subsequent pulls",
      named "watching" sessEvents == ["1"] && !(named "denied" sessEvents).isEmpty),
    (s!"{label}: Shell.start cleans up background threads when announcements.listen throws",
      match failedStart with | .error e => toString e == "boom" | .ok _ => false),
    (s!"{label}: a forged token is rejected on POST /_lanes/live",
      forgedPost.status == 400 || forgedPost.status == 403),
    (s!"{label}: POST /_lanes/live naming more than subWatches_max routes is refused",
      manyPost.status == 400),
    (s!"{label}: a live route reading many keys of one table coarsens its token and asks for rewatch",
      (small.header? Live.tokenHeader).isSome && large.status == 200 && (large.header? Live.tokenHeader).isSome
        && large.header? Live.rewatchHeader == some "1"),
    (s!"{label}: a live route whose token would pass token_max is answered with its version, no token and no lanes-rewatch",
      oversized.status == 200 && (oversized.header? "lanes-version").isSome
        && oversized.header? Live.tokenHeader == none && oversized.header? Live.rewatchHeader == none),
    (s!"{label}: the client's script is served with static headers and ETag",
      script.status == 200 && script.header? "content-type" == some "text/javascript; charset=utf-8"
        && script.header? "x-content-type-options" == some "nosniff"
        && (script.header? "etag").isSome && (script.header? "cache-control").isSome
        && ((String.fromUTF8? script.body).getD "").startsWith "// The client of live routes")]

def cells : List (Option Sql.Value) :=
  [none, some .null, some (.int (-5)), some (.int 9223372036854775807), some (.bytes ⟨#[0, 124, 255]⟩),
   some (.text "a|b;c~d:e é"), some (.text ""), some (.bool true), some (.bool false)]

def spans : List Span :=
  [.key "notes" [.int 1, .text "x|y"], .range "notes" [(0, .ge (.int 3)), (1, .lt (.text "m"))], .range "t" []]

def watch : Http.Live.Watch :=
  { route := "/users/~alice/notes?a=b~c", version := { xmin := 10, xmax := 15, xip := [11, 13] }, spans }

def signing : Auth.Keys := { current := ⟨0, Hmac.Key.of key⟩, previous := [⟨1, Hmac.Key.of "an older key, thirty-two bytes or more of it".toUTF8⟩] }

def other : Auth.Keys := { current := ⟨0, Hmac.Key.of "another key, thirty-two bytes or more of it".toUTF8⟩ }

def tests : List (String × Bool) :=
  [("live wire: a cell, a span and a version read back as written, whatever their text",
      cells.all (fun c => Live.cell? (Live.cell c) == some c) && spans.all (fun sp => Live.span? (Live.span sp) == some sp)
        && Live.version? (Live.version watch.version) == some watch.version
        && Live.version? (Live.version (Version.ofCount 0)) == some (Version.ofCount 0)),
    ("live wire: a version with an id outside xmin and xmax, or xmax below xmin, is refused",
      Live.version? "10:15:16" == none && Live.version? "15:10:" == none && Live.version? "10:15" == none),
    ("live wire: Watch.encodeText carries a v1 version prefix and rejects unversioned or unknown versions",
      let enc := watch.encodeText
      enc.startsWith (Live.watchVersion ++ "~")
        && Http.Live.Watch.decodeText? enc == some watch
        && Http.Live.Watch.decodeText? ("v2" ++ (enc.drop 2).toString) == none
        && Http.Live.Watch.decodeText? (enc.drop 3).toString == none),
    ("live wire: a watch's token is encrypted, session-bound (none vs some \"\"), rotatable, and expires (#653)",
      let t := (watch.token signing 1000 (some "sess-a")).getD ""
      let before := (watch.token { current := ⟨1, Hmac.Key.of "an older key, thirty-two bytes or more of it".toUTF8⟩ } 1000 (some "sess-a")).getD ""
      let anonTok := (watch.token signing 1000 none).getD ""
      let emptySessTok := (watch.token signing 1000 (some "")).getD ""
      t.startsWith "v2." && !t.contains "notes" && !t.contains "alice"
        && Http.Live.Watch.ofToken? signing 999 t (some "sess-a") == some watch
        && Http.Live.Watch.ofToken? signing 999 before (some "sess-a") == some watch
        && Http.Live.Watch.ofToken? signing 999 t (some "sess-b") == none
        && Http.Live.Watch.ofToken? signing 999 t (some "") == none
        && Http.Live.Watch.ofToken? signing 999 t none == none
        && Http.Live.Watch.ofToken? signing 999 anonTok none == some watch
        && Http.Live.Watch.ofToken? signing 999 anonTok (some "") == none
        && Http.Live.Watch.ofToken? signing 999 emptySessTok (some "") == some watch
        && Http.Live.Watch.ofToken? signing 999 emptySessTok none == none
        && Http.Live.Watch.ofToken? other 999 t (some "sess-a") == none
        && Http.Live.Watch.ofToken? signing 1001 t (some "sess-a") == none
        && Http.Live.Watch.ofToken? signing 999 ("x" ++ t) (some "sess-a") == none),
    ("live wire: live.js serves only GET and answers 304 on matching ETag",
      let ok := Live.scriptResponse? { method := .get, path := Live.scriptPath }
      let notMod := Live.scriptResponse? {
        method := .get, path := Live.scriptPath
        headers := [("if-none-match", Live.scriptAsset.etag)] }
      let post := Live.scriptResponse? { method := .post, path := Live.scriptPath }
      ok.any (·.status == 200) && notMod.any (fun r => r.status == 304 && r.body.isEmpty) && post.isNone),
    ("live wire: many spans on one table coarsen to a table range; too many distinct tables get none",
      let manySame := (List.range 40).map fun i => Span.key "notes" [.int (Int64.ofNat i)]
      let manyTables := (List.range 40).map fun i => Span.key s!"table_{i}" []
      let coarseTok := ({ watch with spans := manySame } : Http.Live.Watch).token signing 1000
      let decoded := coarseTok.bind (Http.Live.Watch.ofToken? signing 999)
      decoded == some { watch with spans := [.range "notes" []] }
        && decoded.any (fun d => Live.covered d.spans manySame)
        && ({ watch with spans := manyTables } : Http.Live.Watch).token signing 1000 == none),
    ("live wire: spans cover a key a range admits, and a range with every condition of another, of the same table only",
      Live.covered [.range "notes" [(0, .ge (.int 3))]]
          [.key "notes" [.int 4], .range "notes" [(0, .ge (.int 3)), (1, .lt (.text "m"))]]
        && !Live.covered [.range "notes" [(0, .gt (.int 5))]] [.range "notes" [(0, .ge (.int 3))]]
        && !Live.covered [.range "notes" [(0, .ge (.int 3)), (1, .lt (.int 9))]] [.range "notes" [(0, .ge (.int 3))]]
        && !Live.covered [.range "notes" [(0, .ge (.int 3))]] [.key "notes" [.int 2]]
        && !Live.covered [.key "notes" [.int 1]] [.key "other" [.int 1]]
        && !Live.covered [.key "notes" [.int 1]] [.range "notes" [(0, .eq (.int 1))]]),
    ("live wire: eventId round-trips and Live.event emits Stream.Part.event",
      Live.eventId? (Live.eventId 4096 7) == some (4096, 7)
        && Live.event 4096 7 "changed" "0" == .event { data := "0", event := some "changed", id := some (Live.eventId 4096 7) }
        && Live.event 0 0 "denied" "no" == .event { data := "no", event := some "denied", id := none }),
    ("live wire: undoing a failed upsert takes back only what it wrote on its handle (#937)",
      let w2 : Http.Live.Watch := { watch with route := "/other" }
      let ws (l : List (Nat × Http.Live.Watch × Nat)) : Std.HashMap Nat (Http.Live.Watch × Nat) :=
        Live.Shell.watchExpiryMap l
      let st0 := ((({} : Live.StreamTable).createSub { conns_max := 4 } 1 "h1" (some "s") (.session "s") 0 100
        (ws [(0, watch, 100)])).2.createSub { conns_max := 4 } 2 "h2" (some "s") (.session "s") 0 100
        (ws [(0, watch, 100)])).2
      let ((_, snap?), st1) := st0.upsertSub 8 60 1 10 "h1" (some "s") [(0, w2, 90), (5, w2, 90)]
      -- Meanwhile another request upserts on h2 and the machine queues an event for h1.
      let st2 := ((st1.upsertSub 8 60 1 10 "h2" (some "s") [(7, w2, 80)]).2.takeOut (.resync 1)).2
      let watchesOf (st : Live.StreamTable) (c id : Nat) := (st.active.get? c).bind (·.watches.get? id)
      match snap? with
      | some (_, _, undo) =>
        let back := st2.undoUpsert undo []
        let sent := st2.undoUpsert undo [0]
        watchesOf back 1 0 == some (watch, 100) && watchesOf back 1 5 == none
          && watchesOf back 2 7 == some (w2, 80) && watchesOf back 2 0 == some (watch, 100)
          && (back.active.get? 1).any (·.pending == { resync := true })
          && (back.active.get? 1).any (·.expires_s == 100)
          && watchesOf sent 1 0 == none && watchesOf sent 1 5 == none
          && back.handles.size == 2
      | none => false),
    ("live wire: a live route is its request's target, path segments and query values percent-encoded",
      Request.target { method := .get, path := ["a/b", "c d"], query := [("k&1", "v=2#3")] }
        == "/a%2Fb/c%20d?k%261=v%3D2%233"),
    ("live wire: outputs wait for a pull once each, and a pull tells one kind, leaving the rest for the next",
      let p := ([.changed 1 [0, 2], .changed 1 [2], .refused 1 2, .refused 1 3] : List Live.Out).foldl Live.Pending.add {}
      p == { refused := [2, 3], changed := [0, 2] }
        && p.next == some (("refused", "2 3"), { changed := [0] })
        && ({ changed := [0] } : Live.Pending).next == some (("changed", "0"), {})
        && ({ resync := true, refused := [3], changed := [0] } : Live.Pending).next == some (("resync", "all"), { refused := [3] })
        && ({ full := some .conns_max, changed := [0] } : Live.Pending).next == some (("full", "conns_max"), {})
        && (([.changed 1 [0], .full 1 .conns_per_peer_max] : List Live.Out).foldl Live.Pending.add {}).next
          == some (("full", "conns_per_peer_max"), {})
        && ({} : Live.Pending).next == none),
    ("live wire: Span.wholeTable roundtrips and covers every key/range span on its table",
      Live.span? (Live.span (.wholeTable "notes")) == some (.wholeTable "notes")
        && Live.covered [.wholeTable "notes"] [.key "notes" [.int 1], .range "notes" [(0, .ge (.int 3))]]
        && !Live.covered [.wholeTable "notes"] [.key "other" [.int 1]]),
    ("live wire: POST SubRequest/SubResponse JSON roundtrip, handle validation, and Options.token_max bounds",
      let reqs : List Live.SubRequest :=
        [.create [{ id := 0, token := "tok_a" }, { id := 7, token := "tok_b" }],
         .upsert "sub-1_abc" [{ id := 2, token := "tok_c" }],
         .remove "sub-1_abc" [0, 7],
         .close "sub-1_abc"]
      let resps : List Live.SubResponse :=
        [.subscribed "sub-1_abc" 2 [7] (some "stateless-tok"),
         .removed "sub-1_abc" 1 (some "stateless-tok-2"),
         .closed "sub-1_abc",
         .err "expired" "session revoked"]
      let goodH := String.ofList (List.replicate Live.subHandle_max 'a')
      let badH := String.ofList (List.replicate (Live.subHandle_max + 1) 'a')
      let opts : Live.Options := { token_max := Live.subToken_max }
      let ssub : Live.StatelessSub := {
        handle := "sub-1"
        watches := [{ id := 0, watch := watch, expires_s := 1000 }] }
      let sTok := ssub.token signing 1000 (some "sess-a")
      let sDec := sTok.bind (Live.StatelessSub.ofToken? signing 999 · (some "sess-a"))
      let sWrongSess := sTok.bind (Live.StatelessSub.ofToken? signing 999 · (some "sess-b"))
      let sAnonSess := sTok.bind (Live.StatelessSub.ofToken? signing 999 · none)
      let sCookie := Live.subCookie "tok123" (some 600) false
      reqs.all (fun r => (Live.SubRequest.ofJson? r.toJson).toOption == some r)
        && resps.all (fun r => (Live.SubResponse.ofJson? r.toJson).toOption == some r)
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", goodH)] } == some goodH
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", badH)] } == none
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", "bad/handle")] } == none
        && Live.subWatches_max == 64 && Live.subBody_max == 262144
        && opts.token_max == Live.subToken_max && ({} : Live.Options).token_max == Live.token_max
        && sDec == some ssub && sWrongSess == none && sAnonSess == none
        && sCookie.path == "/_lanes/live" && sCookie.httpOnly && sCookie.sameSite == .lax),
    ("live wire: a pull that names another stream's connection, as Last-Event-ID lets any client, \
      reads none of its events, does not take it over and does not evict it, whatever its session",
      let ws := Live.Shell.watchExpiryMap [(0, watch, 100)]
      let (_, st0) := ({} : Live.StreamTable).createSub { conns_max := 4 } 1 "h-victim" (some "sess")
        (.session "sess") 10 100 ws
      let (_, st1) := st0.attachSub "h-victim" (some "sess") 12 20 (some 500)
      let (_, st2) := st1.takeOut (.resync 1)
      let same (st : Live.StreamTable) :=
        st.byHead.get? 500 == some 1 && st.handles.get? "h-victim" == some 1 && st.gone.isEmpty
          && (st.active.get? 1).any fun slot => slot.headId == some 500 && slot.pending.next.isSome
      let (anon, stAnon) := st2.pull 1 13 (some 20) none (some 501)
      let (peer, stPeer) := st2.pull 1 13 (some 20) (some "sess") (some 501)
      let (own, stOwn) := st2.pull 1 13 (some 20) (some "sess") (some 500)
      same st2 && (anon matches .finished) && same stAnon && (peer matches .finished) && same stPeer
        && (own matches .emit ..) && (stOwn.active.get? 1).any (·.pending.next.isNone)),
    ("live wire: StreamTable.disconnect lets go of a POST-subscribed stream at once, handle and all: an upsert \
      on it is answered missing, and its client's share is free once `.gone` is sent; a connection let go is \
      not let go again, so `.gone` waits once; each step keeps the table accounted; a stateless cookie stream \
      is evicted too, and activeSessions skips anonymous slots",
      let ws := Live.Shell.watchExpiryMap [(0, watch, 100)]
      let one : Db.Live.Config := { conns_max := 3, conns_per_session_max := 1 }
      let me : Live.Client := .session "sess"
      let (created, st0) := ({} : Live.StreamTable).createSub one 1 "h-post" (some "sess") me 10 100 ws
      let (_, stMix) := st0.createSub one 2 "h-anon" none .unknown 10 100 ws
      let (att1, st1) := st0.attachSub "h-post" (some "sess") 12 20 (some 500)
      let (sharedOut, _) := st1.createSub one 3 "h-again" (some "sess") me 12 100 ws
      let (released, st2) := st1.disconnect 500
      let ((upLookup, _), _) := st2.upsertSub 8 60 15 25 "h-post" (some "sess") [(1, watch, 120)]
      -- Gone and not yet sent: the machine may still hold it, so the share is still taken.
      let (beforeTold, _) := st2.createSub one 3 "h-again" (some "sess") me 14 100 ws
      let st2Told := st2.told 1
      let (again, st3) := st2Told.createSub one 3 "h-again" (some "sess") me 16 100 ws
      let postOk := created == .ok && stMix.activeSessions == ["sess"]
        && (att1 matches .ok 1 1 1) && st1.byHead.get? 500 == some 1
        && sharedOut == .over .conns_per_session_max
        && released == some 1 && st2.byHead.get? 500 == none && st2.gone.contains 1
        && !st2.active.contains 1 && st2.handles.get? "h-post" == none && (upLookup matches .missing)
        && beforeTold == .over .conns_per_session_max && again == .ok && st2Told.clientConns me == 0
        && (st2.evict 1).gone.size == st2.gone.size && st2.gone.size == 1
        && [st0, st1, st2, st2Told, st3].all (·.accounted)
      let ssub : Live.StatelessSub := {
        handle := "h-cookie"
        watches := [{ id := 0, watch := watch, expires_s := 100 }] }
      let cap : Db.Live.Config := { conns_max := 1 }
      let (hyd1, stc1) := ({} : Live.StreamTable).hydrateStateless cap 10 ssub (some "sess") me
        0 10 60 (some 700) (registerHandle := false)
      let (blockedOpen, _) := stc1.hydrateStateless cap 11 ssub (some "sess") me 1 10 60 (some 701)
        (registerHandle := false)
      let (evictedCookie, stc2) := stc1.disconnect 700
      let stc2Cleared := stc2.told 10
      let (hyd2, _) := stc2Cleared.hydrateStateless cap 11 ssub (some "sess") me 2 10 60 (some 701)
        (registerHandle := false)
      postOk && hyd1 == .ok && blockedOpen == .over .conns_max && evictedCookie == some 10
        && !stc2.active.contains 10 && !stc2.byHead.contains 700 && stc2.gone.contains 10 && hyd2 == .ok
        && stc2Cleared.accounted),
    ("live wire: a session is let in up to conns_per_session_max streams and an address up to \
      conns_per_peer_max, each refused one past it with its limit, while another client is let in; an unknown \
      client is counted only against conns_max; an IPv6 client is counted by its /64, an IPv4-mapped one by its \
      IPv4 address, and a session before its address; a peer the router does not list is counted by its own \
      address whatever it says it passed on, the host's own too unless listed; a listed proxy's forwarded \
      address is the client's, the first from the right not listed, so hops a client forges before its own \
      are never read; Ip.Prefix.loopback lists 127.0.0.0/8, ::1 and IPv4-mapped loopback and no more; \
      Ip.Addr.isPrivate holds of private, shared and link-local networks and not one address past them",
      let ws := Live.Shell.watchExpiryMap [(0, watch, 100)]
      let cfg : Db.Live.Config := { conns_max := 16, conns_per_session_max := 1, conns_per_peer_max := 2 }
      let addr (t : String) : Ip.Addr := (Ip.parse t).getD Ip.Addr.localhost
      let s : Live.Client := .session "s"
      let a : Live.Client := .peer (addr "203.0.113.1")
      let b : Live.Client := .peer (addr "203.0.113.2")
      let add (st : Live.StreamTable) (c : Nat) (k : Live.Client) := st.createSub cfg c s!"h{c}" none k 0 100 ws
      let (s1, st1) := add {} 1 s
      let (s2, st2) := add st1 2 s
      let (r1, st3) := add st2 3 a
      let (r2, st4) := add st3 4 a
      let (r3, st5) := add st4 5 a
      let (r4, st6) := add st5 6 b
      let (u1, st7) := add st6 7 .unknown
      let (u2, st8) := add st7 8 .unknown
      let (u3, _) := add st8 9 .unknown
      let v6 (t : String) : Live.Client := .peer (Live.peerKey (addr t))
      let opts : Live.Options := { sessionOf := fun r => r.header? "x-session" }
      let from_ (peer : String) (h : List (String × String)) : Request :=
        { method := .post, path := Live.streamPath, headers := h, peerAddr := Ip.parse peer }
      let listed : TrustedProxyConfig := { trustedCidrs := [⟨Ip.Addr.localhost, 32, by decide⟩] }
      let loop : TrustedProxyConfig := { trustedCidrs := Ip.Prefix.loopback }
      let xff := [("x-forwarded-for", "198.51.100.7")]
      s1 == .ok && s2 == .over .conns_per_session_max && st2.clientConns s == 1
        && r1 == .ok && r2 == .ok && r3 == .over .conns_per_peer_max && st5.clientConns a == 2 && r4 == .ok
        && u1 == .ok && u2 == .ok && u3 == .ok
        && v6 "2001:db8::1" == v6 "2001:db8::ffff" && v6 "2001:db8::1" != v6 "2001:db8:0:1::1"
        && v6 "::ffff:203.0.113.1" == a && v6 "::ffff:203.0.113.1" != v6 "::ffff:203.0.113.2"
        && Live.clientOf opts {} (from_ "203.0.113.1" [("x-session", "s1")]) == .session "s1"
        && Live.clientOf opts {} (from_ "203.0.113.1" []) == a
        && Live.clientOf opts {} { method := .get, path := Live.streamPath } == .unknown
        && Live.clientOf opts {} (from_ "203.0.113.1" xff) == a
        && Live.clientOf opts {} (from_ "203.0.113.1" [("via", "x")]) == a
        && Live.clientOf opts {} (from_ "127.0.0.1" xff) == .peer Ip.Addr.localhost
        && Live.clientOf opts loop (from_ "127.0.0.1" xff) == .peer (addr "198.51.100.7")
        && Live.clientOf opts loop (from_ "::1" xff) == .peer (addr "198.51.100.7")
        && Live.clientOf opts loop (from_ "::ffff:127.0.0.1" xff) == .peer (addr "198.51.100.7")
        && Live.clientOf opts loop (from_ "127.0.0.1" []) == .peer Ip.Addr.localhost
        && Live.clientOf opts loop (from_ "128.0.0.1" xff) == .peer (addr "128.0.0.1")
        && Live.clientOf opts loop (from_ "::2" xff) == .peer (Live.peerKey (addr "::2"))
        -- A client that sends its own X-Forwarded-For through a proxy that appends its address
        -- (`$proxy_add_x_forwarded_for`): the walk from the right stops at the first hop not
        -- listed, the client's real address, never the hops it forged before it.
        && Live.clientOf opts loop (from_ "127.0.0.1" [("x-forwarded-for", "10.9.9.9, 127.0.0.1, 198.51.100.7")])
          == .peer (addr "198.51.100.7")
        && Live.clientOf opts loop (from_ "127.0.0.1"
            [("x-forwarded-for", "10.9.9.9"), ("x-forwarded-for", "198.51.100.7")]) == .peer (addr "198.51.100.7")
        && Live.clientOf opts loop (from_ "127.0.0.1" [("x-forwarded-for", "10.9.9.9, 198.51.100.7, 127.0.0.2")])
          == .peer (addr "198.51.100.7")
        && ["10.0.0.1", "172.16.0.1", "172.31.255.255", "192.168.1.1", "100.64.0.1", "100.127.255.255",
            "169.254.1.1", "fd00::1", "fc00::1", "fe80::1", "::ffff:10.1.2.3"].all (fun a => (addr a).isPrivate)
        && !["9.255.255.255", "11.0.0.1", "172.15.255.255", "172.32.0.1", "192.169.0.1", "100.63.255.255",
            "100.128.0.1", "203.0.113.1", "fe00::1", "fec0::1", "2001:db8::1", "::ffff:203.0.113.1",
            "127.0.0.1"].any (fun a => (addr a).isPrivate)
        && Live.clientOf opts listed (from_ "127.0.0.1" xff) == .peer (addr "198.51.100.7")
        && Live.clientOf opts listed (from_ "203.0.113.1" xff) == a
        && Live.unlistedProxy {} (from_ "203.0.113.1" xff) && Live.unlistedProxy {} (from_ "203.0.113.1" [("via", "x")])
        && !Live.unlistedProxy listed (from_ "127.0.0.1" xff) && !Live.unlistedProxy {} (from_ "203.0.113.1" [])
        && Live.unlistedProxy {} (from_ "127.0.0.1" xff) && !Live.unlistedProxy loop (from_ "127.0.0.1" xff))]

def holding (cfg : Db.Live.Config) (n : Nat) : Live.State :=
  let s := (Db.Live.step cfg Live.footprint {} (.lost (Version.ofCount 0))).1
  (List.range n).foldl (fun s i =>
    let c := i / cfg.watches_per_conn_max
    let s := (Db.Live.step cfg Live.footprint s (.opened c (.session (toString c)))).1
    (Db.Live.step cfg Live.footprint s (.watch c i [.key notes.table.name [.int (Int64.ofNat i)]] (Version.ofCount 0))).1)
    (Db.Live.step cfg Live.footprint s .tick).1

def turn (cfg : Db.Live.Config) (s : Live.State) : Bool :=
  let (s, _) := Db.Live.step cfg Live.footprint s (.commit (Version.ofCount 1) [Change.ofKey notes.table [.int 0]])
  let (s, told) := Db.Live.step cfg Live.footprint s .tick
  let (s, _) := Db.Live.step cfg Live.footprint s .recheck
  let (_, rechecked) := Db.Live.step cfg Live.footprint s .tick
  told.length == 1 && !rechecked.isEmpty

def tickCost : IO (List (String × Bool)) := do
  let cfg : Db.Live.Config := {}
  let opts : Live.Options := {}
  let full := holding cfg cfg.watches_max
  let quarter := holding cfg (cfg.watches_max / 4)
  let held := (full.watches.length, quarter.watches.length)
  IO.eprintln s!"live: holding {held.1} and {held.2} watches"
  let atFull ← LanesTests.HttpPieces.fastest fun _ => turn cfg full
  let atQuarter ← LanesTests.HttpPieces.fastest fun _ => turn cfg quarter
  IO.eprintln s!"live: a commit, two ticks and a re-check at {cfg.watches_max} watches: {LanesTests.HttpPieces.ms atFull}; at a quarter: {LanesTests.HttpPieces.ms atQuarter}"
  return [(s!"live: a commit, two ticks and a re-check at watches_max ({cfg.watches_max}) take under tick_ms "
      ++ s!"({opts.tick_ms} ms), with inbox_max ({opts.inbox_max}) inputs waiting at most, and at most 8 times a quarter of them",
    held.1 == cfg.watches_max && opts.inbox_max > 0
      && LanesTests.HttpPieces.atMost atFull (some (opts.tick_ms * 1000000))
      && LanesTests.HttpPieces.atMost atFull ((8 * ·) <$> atQuarter))]

/-- Push-on-notify SSE delivery (#647) wakes the core loop immediately on DB commit (sub-50ms even
with 5s poll/tick timers); disconnecting a `?sub=` SSE socket or a stateless cookie-only one frees
`conns_max = 1` immediately without waiting for `lease_ms`. -/
def pushNotifyAndDisconnect : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← mem.declareSchema LiveNotesDb.schema
    | return [("live push: declares schema", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    cfg := { conns_max := 1 }
    tick_ms := 5000, jitter_ms := 0, recheck_ms := 60000, lease_ms := 30000 }
  let server ← Http.serve
    (Site.serve router (mem.store LiveNotesDb String [lanes_live_notes.table.name]) id
      (opts := { live := liveOpts, announcements := some mem.announcements }))
    { port := 0, cores := 1, tick_ms := 2000 }
  let port := server.port
  try
    let first ← get port ["notes", "1"]
    let tok := (first.header? Live.tokenHeader).getD ""
    let createRes ← Testing.Live.post port origin (.create [{ id := 0, token := tok }])
    let handle := match Testing.Live.answer? createRes with | some (.subscribed h _ _ _) => h | _ => ""
    let cookies := Testing.Live.liveCookies [] createRes
    let wroteAt ← IO.mkRef 0
    let gotAt ← IO.mkRef 0
    let wrote ← IO.mkRef false
    let events ← subStream port handle (fun es => es.any (·.event == some "changed")) fun e => do
      let already ← wrote.get
      if e.event == some "watching" && !already then
        wrote.set true
        let t0 ← IO.monoMsNow
        wroteAt.set t0
        discard <| get port ["write", "1", "pushed"]
      else if e.event == some "changed" then
        gotAt.set (← IO.monoMsNow)
    let elapsed_ms := (← gotAt.get) - (← wroteAt.get)
    IO.sleep 25
    -- The stream is let go with its handle: an upsert on it is answered 404, on which live.js
    -- subscribes again, and conns_max = 1 is free at once.
    let upAfterDisc ← Testing.Live.post port origin (.upsert handle [{ id := 0, token := tok }])
    let again ← Testing.Live.post port origin (.create [{ id := 0, token := tok }])
    let handle2 := match Testing.Live.answer? again with | some (.subscribed h _ _ _) => h | _ => ""
    let closeRes ← Testing.Live.post port origin (.close handle2)
    IO.sleep 25
    let cookieStream1 ← Client.events port
      { method := .get, path := Live.streamPath, headers := cookieHdr cookies }
      (fun es => es.any (·.event == some "watching")) (timeout_ms := 1500)
    IO.sleep 25
    let cookieStream2 ← Client.events port
      { method := .get, path := Live.streamPath, headers := cookieHdr cookies }
      (fun es => es.any (·.event == some "watching")) (timeout_ms := 1500)
    server.stop.block
    let gotAtMs ← gotAt.get
    return [
      (s!"live push: DB commit delivers SSE changed event in < 50ms with 5s tick_ms (#647, actual={elapsed_ms}ms)",
        events.any (·.event == some "changed") && gotAtMs > 0 && elapsed_ms < 50),
      ("live push: an SSE disconnect lets go of its POST handle (an upsert on it is answered 404) and frees the conns_max=1 slot at once, as it does a stateless cookie-only stream's",
        upAfterDisc.status == 404 && again.status == 200 && handle2 != ""
          && closeRes.status == 200
          && cookieStream1.any (·.event == some "watching")
          && cookieStream2.any (·.event == some "watching")) ]
  catch e =>
    server.stop.block
    throw e

/-- Each client's share of live streams, served: behind a trusted proxy, a client by its forwarded
address is let in at `conns_per_peer_max` and refused one past it with `429`, and another client is
let in while the first is at its share; one past `conns_max` is `503`. Behind a proxy the router
does not list, every client is counted by the proxy's address, so they share its share. -/
def clientShare : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← mem.declareSchema LiveNotesDb.schema
    | return [("live share: declares schema", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    cfg := { conns_max := 3, conns_per_peer_max := 2 }
    recheck_ms := 600000 }
  let proxied := { router with proxy := { trustedCidrs := [⟨Ip.Addr.localhost, 32, by decide⟩] } }
  let serveWith (r : Router LiveNotesDb String (TxnM LiveNotesDb String)) := Http.serve
    (Site.serve r (mem.store LiveNotesDb String [lanes_live_notes.table.name]) id
      (opts := { live := liveOpts, announcements := some mem.announcements }))
    { port := 0, cores := 1, poll_ms := 20 }
  -- A subscription request a proxy passed on, saying it came from `ip`.
  let postFrom (port : UInt16) (ip : String) (req : Live.SubRequest) : IO Response :=
    let r := Testing.Live.request origin req
    Client.fetch port { r with headers := r.headers ++ [("x-forwarded-for", ip)] }
  let server ← serveWith proxied
  let (tok, a1, a2, a3, b1, c1, aStream) ← try
      let port := server.port
      let first ← get port ["notes", "1"]
      let tok := (first.header? Live.tokenHeader).getD ""
      let create (ip : String) := postFrom port ip (.create [{ id := 0, token := tok }])
      let a1 ← create "203.0.113.1"
      let a2 ← create "203.0.113.1"
      let a3 ← create "203.0.113.1"
      let b1 ← create "203.0.113.2"
      let c1 ← create "203.0.113.3"
      -- A stream of the client at its share, attached: it is answered as any other.
      let aHandle := match Testing.Live.answer? a1 with | some (.subscribed h _ _ _) => h | _ => ""
      let aStream ← subStream port aHandle (fun es => es.any (·.event == some "watching")) (timeout_ms := 1500)
        (headers := [("x-forwarded-for", "203.0.113.1")])
      pure (tok, a1, a2, a3, b1, c1, aStream)
    finally
      server.stop.block
  let aBody := match Testing.Live.answer? a3 with | some (.err code msg) => (code, msg) | _ => ("", "")
  -- The same server with no proxy listed: what a peer says it passed on is not believed, so its
  -- clients are counted by its own address, failing closed.
  let unlisted ← serveWith router
  let (u1, u2, u3, u4) ← try
      let createU := postFrom unlisted.port "203.0.113.1" (.create [{ id := 0, token := tok }])
      pure (← createU, ← createU, ← createU, ← createU)
    finally
      unlisted.stop.block
  return [
    ("live share: a client is let in at conns_per_peer_max and answered 429 limit one past it, another \
      client is let in while it is at its share, and one past conns_max is answered 503",
      a1.status == 200 && a2.status == 200 && a3.status == 429
        && aBody == ("limit", "conns_per_peer_max") && b1.status == 200 && c1.status == 503
        && aStream.any (·.event == some "watching")),
    ("live share: behind a proxy the router does not list, what it says it passed on is not believed: its \
      clients share the proxy's address's share, and one past it is answered 429",
      u1.status == 200 && u2.status == 200 && u3.status == 429 && u4.status == 429) ]

/-- `Live.Options.origin` enforces `Request.sameOrigin` on `POST /_lanes/live`. -/
def liveOriginEnforcement : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← mem.declareSchema LiveNotesDb.schema
    | return [("live origin: declares schema", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    origin := some "http://127.0.0.1"
    recheck_ms := 600000 }
  let server ← Http.serve
    (Site.serve router (mem.store LiveNotesDb String [lanes_live_notes.table.name]) id
      (opts := { live := liveOpts, announcements := some mem.announcements }))
    { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  try
    let first ← get port ["notes", "1"]
    let tok := (first.header? Live.tokenHeader).getD ""
    let crossOrigin ← Testing.Live.post port "https://evil.example" (.create [{ id := 0, token := tok }])
    let missingOrigin ← postWithoutOrigin port (.create [{ id := 0, token := tok }])
    let sameOriginOk ← Testing.Live.post port origin (.create [{ id := 0, token := tok }])
    server.stop.block
    return [
      ("live origin: Options.origin rejects cross-origin or headerless POST /_lanes/live with 403 and accepts same-origin",
        crossOrigin.status == 403 && missingOrigin.status == 403 && sameOriginOk.status == 200) ]
  catch e =>
    server.stop.block
    throw e

/-- The session cookie of `sessionRouter`. -/
def sessionCookie : SealedCookie String :=
  { box := ⟨{ name := "live-session" }⟩, name := "session", secure := false, lifetime := .maxAge 3600 }

/-- `note` under a cookie session scheme, so the router reads a request's session from its cookie
(`Router.sessionOf`). -/
def sessionRouter (keys : Auth.Keys) : Router LiveNotesDb String (TxnM LiveNotesDb String) :=
  let sub : SubRouter LiveNotesDb String (TxnM LiveNotesDb String) String Unit Empty Empty String :=
    { name := "main"
      auth := Auth.cookieScheme sessionCookie keys origin id (fun _ u => u) (.pure some)
      endpoints := [
        Endpoint.read "note" (Route.get ("notes" /> .slug)) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun r =>
            match r.captures.text.toInt? with
            | some i =>
              HandlerM.live r.request (readQ (Int64.ofInt i)) fun
                | .ok (a, _) => return Response.text s!"{a.map (·.body)}"
                | .error e => return Response.text e 500
            | none => return Response.text "not found\n" 404)] }
  Router.of [sub.mount]

/-- With no `Live.Options.sessionOf` of the app's own, the server binds a watch token minted for a
page fetched under a session cookie its router's scheme verifies to that session
(`Router.liveOptions`): the token subscribes under that session, and is refused without it or under
another. -/
def sessionBinding : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← mem.declareSchema LiveNotesDb.schema
    | return [("live session: declares schema", false)]
  let keys : Auth.Keys := { current := ⟨0, Hmac.Key.of key⟩ }
  let server ← Http.serve
    (Site.serve (sessionRouter keys) (mem.store LiveNotesDb String [lanes_live_notes.table.name]) id
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000 }
                 announcements := some mem.announcements }))
    { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  try
    let now_s := (← Clock.wallMs) / 1000
    let session (claim : String) : List (String × String) :=
      ((sessionCookie.make keys now_s 3600 claim).map fun c => (c.name, c.value)).toList
    let page ← get port ["notes", "1"] [("cookie", cookieHeader (session "ada"))]
    let tok := (page.header? Live.tokenHeader).getD ""
    let same ← Testing.Live.post port origin (.create [{ id := 0, token := tok }]) (session "ada")
    let none ← Testing.Live.post port origin (.create [{ id := 0, token := tok }])
    let other ← Testing.Live.post port origin (.create [{ id := 0, token := tok }]) (session "bob")
    server.stop.block
    return [
      ("live session: with no sessionOf of the app's own, a token minted for a page fetched under a session cookie the router's scheme verifies subscribes under that session, and is refused with 403 without one or under another",
        !(session "ada").isEmpty && !tok.isEmpty
          && same.status == 200 && none.status == 403 && other.status == 403) ]
  catch e =>
    server.stop.block
    throw e

/-- 2-instance stateless Live test: Instance A mints an authenticated `__lanes_live` cookie scoped
strictly to `Path=/_lanes/live` on `POST /_lanes/live`. On Instance B (zero shared RAM, sharing
only `Auth.Keys` and the DB), `POST /_lanes/live` (`upsert` and `remove`) returns `404` when the
handle is not in Instance B's `StreamTable` even when the `__lanes_live` cookie is attached (so
`live.js` resets its `EventSource` instead of leaking a headless slot), while
`GET /_lanes/live?sub=<handle>` DOES hydrate cleanly from the `__lanes_live` cookie and delivers
live `changed` events on commit. -/
def statelessMultiInstance : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← mem.declareSchema LiveNotesDb.schema
    | return [("live stateless: declares schema", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    recheck_ms := 600000 }
  let store := mem.store LiveNotesDb String [lanes_live_notes.table.name]
  let srvA ← Http.serve (Site.serve router store id (opts := { live := liveOpts, announcements := some mem.announcements }))
    { port := 0, cores := 1, poll_ms := 20 }
  let srvB ← Http.serve (Site.serve router store id (opts := { live := liveOpts, announcements := some mem.announcements }))
    { port := 0, cores := 1, poll_ms := 20 }
  let portA := srvA.port
  let portB := srvB.port
  try
    IO.sleep 150
    discard <| get portA ["write", "1", "init"]
    let rNote ← get portA ["notes", "1"]
    let watchTok := (rNote.header? Live.tokenHeader).getD ""
    let rNote2 ← get portA ["notes", "2"]
    let watchTok2 := (rNote2.header? Live.tokenHeader).getD ""
    let createRes ← Testing.Live.post portA origin (.create [{ id := 0, token := watchTok }])
    let setCookie := (createRes.header? "set-cookie").getD ""
    let cookieScoped := setCookie.contains s!"{Live.subCookieName}="
      && setCookie.contains "Path=/_lanes/live"
      && setCookie.contains "HttpOnly"
      && setCookie.contains "SameSite=Lax"
      && !(setCookie.contains "Path=/;")
    let cookies := Testing.Live.liveCookies [] createRes
    let subHandle := match Testing.Live.answer? createRes with | some (.subscribed h _ _ _) => h | _ => ""
    let hasJsonToken := match Testing.Live.answer? createRes with | some (.subscribed _ _ _ (some t)) => !t.isEmpty | _ => false
    -- Before GET /_lanes/live?sub=<subHandle> hydrates srvB's StreamTable, POST upsert/remove on srvB
    -- must return 404 even when the __lanes_live cookie is present!
    let upsertMissB ← Testing.Live.post portB origin (.upsert subHandle [{ id := 1, token := watchTok2 }]) cookies
    let removeMissB ← Testing.Live.post portB origin (.remove subHandle [0]) cookies
    let wrote ← IO.mkRef false
    let created := Testing.Live.Sub.answered [] createRes
    let upserted ← IO.mkRef (none : Option Testing.Live.Sub)
    -- Instance B holds the handle while its stream is open: the upsert is sent meanwhile.
    let eventsB ← Client.events portB
      { method := .get, path := Live.streamPath
        query := [("sub", subHandle)]
        headers := cookieHdr cookies }
      (fun es => !(named "changed" es).isEmpty)
      (timeout_ms := 4000) (onEvent := fun e => do
        let already ← wrote.get
        if e.event == some "watching" && !already then
          wrote.set true
          if let some sub := created then
            upserted.set (← sub.upsert portB origin [{ id := 1, token := watchTok2 }])
          discard <| get portA ["write", "1", "from-instance-a"])
    let upsertB ← upserted.get
    -- The answer to an upsert carries the cookie of the new set of watches, which replaces the old.
    let upsertScoped := upsertB.any fun sub =>
      (sub.response.header? "set-cookie").any (fun c =>
        c.contains s!"{Live.subCookieName}=" && c.contains "Path=/_lanes/live")
        && sub.cookies.length == 1
        && created.any (fun was => was.cookies.length == 1 && was.cookies != sub.cookies)
    -- Direct Shell.opened / Shell.pulled / Shell.pull Stream.Part check
    let shell ← Live.Shell.start liveOpts signing mem.announcements
    let partMiss ← shell.pull { method := .get, path := ["other"] } 1 0 none
    let partDenied ← shell.opened { method := .get, path := Live.streamPath } (some 1)
    let partDone ← shell.pulled { method := .get, path := Live.streamPath } none (some 1)
    -- The warning of an unlisted proxy is kept for the first request one passed on, not spent on
    -- the first request of any kind.
    let peer := Ip.parse "203.0.113.9"
    discard <| shell.clientOfReq { method := .get, path := Live.streamPath, peerAddr := peer }
    let warnedPlain ← shell.warned.get
    discard <| shell.clientOfReq
      { method := .get, path := Live.streamPath, peerAddr := peer, headers := [("x-forwarded-for", "198.51.100.7")] }
    let warnedForwarded ← shell.warned.get
    -- A share refused to a public address is not warned of; one refused to the host's own is.
    let pub := (Ip.parse "203.0.113.9").getD Ip.Addr.localhost
    shell.warnShare (some pub) (.peer pub) .conns_per_peer_max
    let sharePublic ← shell.warnedShare.get
    shell.warnShare (some Ip.Addr.localhost) (.session "s") .conns_per_session_max
    let shareSession ← shell.warnedShare.get
    -- A proxy that forwards the client's address: the client is at its share, not the proxy.
    shell.warnShare (some Ip.Addr.localhost) (.peer pub) .conns_per_peer_max
    let shareForwarded ← shell.warnedShare.get
    shell.warnShare (some Ip.Addr.localhost) (.peer Ip.Addr.localhost) .conns_max
    let shareFull ← shell.warnedShare.get
    shell.warnShare (some Ip.Addr.localhost) (.peer Ip.Addr.localhost) .conns_per_peer_max
    let shareLoopback ← shell.warnedShare.get
    shell.stop
    let directPartsOk := partMiss == none
      && (partDenied matches .event { event := some "denied", .. })
      && partDone == .finish && !warnedPlain && warnedForwarded
      && !sharePublic && !shareSession && !shareForwarded && !shareFull && shareLoopback
    srvA.stop.block
    srvB.stop.block
    return [
      ("live stateless: POST /_lanes/live sets __lanes_live cookie strictly scoped to Path=/_lanes/live (never Path=/)",
        createRes.status == 200 && cookieScoped && hasJsonToken),
      ("live stateless: POST /_lanes/live upsert and remove return 404 on unhydrated Instance B even with __lanes_live cookie, while GET /_lanes/live?sub= hydrates cleanly and delivers invalidations; the unlisted-proxy warning waits for a request a proxy passed on",
        upsertMissB.status == 404 && removeMissB.status == 404
          && eventsB.any (·.event == some "watching")
          && eventsB.any (·.event == some "changed")
          && upsertScoped
          && directPartsOk) ]
  catch e =>
    srvA.stop.block
    srvB.stop.block
    throw e

def live : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  discard <| mem.declareSchema LiveNotesDb.schema
  let base ← serving "live serve" (mem.store LiveNotesDb String [lanes_live_notes.table.name]) mem.announcements 300
  return base ++ (← pushNotifyAndDisconnect) ++ (← clientShare) ++ (← liveOriginEnforcement)
    ++ (← sessionBinding) ++ (← statelessMultiInstance)

end LanesTests.LiveServe
