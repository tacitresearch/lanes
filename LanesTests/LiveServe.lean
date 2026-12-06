/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.HttpPieces

/-! Live routes served over HTTP on the store in memory: a live route's token, version and `lanes-rewatch`, the stream that tells a write to what a route read, the stream refused past its bounds or with a token not signed, the client's script, and a program with live routes refused without a key. -/

namespace LanesTests.LiveServe

open Lanes Lanes.Db Lanes.Http Std.Async

def notes : TableOf (Int64 × String) where
  table := { name := "lanes_live_notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

inductive Req where
  | write (id : Int64) (body : String)
  | read (id : Int64)
  | span (n : Nat)
  deriving DecidableEq

def readQ (id : Int64) : Query (Option (Int64 × String)) := notes.query.get [.int id]

/-- Reads rows `0` to `n - 1`, one key each. -/
def spanQ : Nat → Query (Option (Int64 × String))
  | 0 => pure none
  | n + 1 => do discard <| readQ (Int64.ofNat n); spanQ n

def handler : Handler Req (Option (Int64 × String)) where
  txn
    | .write id body => do discard <| notes.upsert (id, body); return none
    | .read id => (readQ id).txn
    | .span n => (spanQ n).txn

def program : Program Req (Option (Int64 × String)) :=
  { schema := [notes.table], handler
    queries := fun | .read id => some ⟨readQ id, fun _ => rfl⟩ | .span n => some ⟨spanQ n, fun _ => rfl⟩ | .write .. => none
    live := fun | .read _ | .span _ => true | .write .. => false
    liveTables := ["lanes_live_notes"] }

def router : Router Unit Req (Option (Int64 × String)) :=
  { endpoints := [
      Endpoint.liveQuery (.get ("notes" /> .slug)) (fun n _ =>
        match n.text.toInt? with
        | some i => .ok (.read (Int64.ofInt i), fun a _ => .text s!"{a.map (·.2)}")
        | none => .error (.text "not found\n" 404))
        (policy := { csrf := false, securityHeaders := false }),
      Endpoint.liveQuery (.get ("span" /> .slug)) (fun n _ =>
        match n.text.toNat? with
        | some k => .ok (.span k, fun a _ => .text s!"{a.map (·.2)}")
        | none => .error (.text "not found\n" 404))
        (policy := { csrf := false, securityHeaders := false }),
      Endpoint.txn (.get ("write" /> (.append .slug .slug))) (fun (n, body) _ =>
        match n.text.toInt? with
        | some i => .ok (.write (Int64.ofInt i) body.text, fun a => .text s!"{a.map (·.2)}")
        | none => .error (.text "not found\n" 404))
        (policy := { csrf := false, securityHeaders := false })] }

def key : ByteArray := "a key of the tests, thirty-two bytes".toUTF8

def get (port : UInt16) (path : List String) (headers : List (String × String) := []) : IO Response :=
  Client.fetch port { method := .get, path, headers }

def stream (port : UInt16) (tokens : List String) (enough : List Sse.Event → Bool)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) (timeout_ms : Nat := 5000) : IO (List Sse.Event) :=
  Client.events port { method := .get, path := Live.streamPath, query := tokens.map ("w", ·) } enough
    (timeout_ms := timeout_ms) (onEvent := onEvent)

def subStream (port : UInt16) (handle : String) (enough : List Sse.Event → Bool)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) (timeout_ms : Nat := 5000) : IO (List Sse.Event) :=
  Client.events port { method := .get, path := Live.streamPath, query := [("sub", handle)] } enough
    (timeout_ms := timeout_ms) (onEvent := onEvent)

def postSub (port : UInt16) (req : Live.SubRequest) : IO Response :=
  Client.fetch port {
    method := .post
    path := Live.streamPath
    headers := [("content-type", "application/json")]
    body := req.toJson.compress.toUTF8
  }

def parseSubResp (r : Response) : Option Live.SubResponse :=
  (String.fromUTF8? r.body).bind fun s =>
    match Json.parse s with
    | .ok j => (Live.SubResponse.ofJson? j).toOption
    | .error _ => none

def named (name : String) (es : List Sse.Event) : List String :=
  (es.filter (·.event == some name)).map (·.data)

/-- The tests on `store`, named after `label`, once `settle_ms` has let the first tick come. -/
def serving {S : Type} [WebStore S] (label : String) (store : S) (settle_ms : Nat) : IO (List (String × Bool)) := do
  let .ok started ← (Http.start store program).block | return [(s!"{label}: the program starts", false)]
  let noKey ← (Http.serve (.router started router) { port := 0 }).toBaseIO
  let unwatching := { started with
    loops := .ok { backend := Http.Cores.offloaded started.calls.call } }
  let noWatch ← (Http.serve (.router unwatching router (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩] } })) { port := 0 }).toBaseIO
  if let .ok r := noWatch then r.stop.block
  let running ← Http.serve (.router started router (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000 } }))
    { port := 0, poll_ms := 20 }
  let port := running.port
  -- The first tick after the start resyncs every watch, as after any loss.
  IO.sleep settle_ms.toUInt32
  discard <| get port ["write", "1", "a"]
  let first ← get port ["notes", "1"]
  let token := (first.header? Live.tokenHeader).getD ""
  let again ← get port ["notes", "1"] [(Live.watchingHeader, token)]
  let other ← get port ["notes", "2"] [(Live.watchingHeader, token)]
  let wrote ← IO.mkRef false
  let told ← stream port [token] (fun es => !(named "changed" es).isEmpty) fun e => do
    if e.event == some "watching" && !(← wrote.get) then
      wrote.set true
      discard <| get port ["write", "1", "b"]
  let fresh := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let untouched ← stream port [fresh] (fun _ => false) (timeout_ms := 500) fun e => do
    if e.event == some "watching" then discard <| get port ["write", "9", "z"]
  -- POST subscription handle API: create, attach via ?sub=<handle>, in-place upsert without SSE teardown, remove, close.
  let subTok1 := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let subTok2 := ((← get port ["notes", "2"]).header? Live.tokenHeader).getD ""
  let subCreateRes ← postSub port (.create [{ id := 0, token := subTok1 }])
  let subHandle := match parseSubResp subCreateRes with | some (.subscribed h _ _ _) => h | _ => ""
  let subUpserted ← IO.mkRef false
  let subUpsertOk ← IO.mkRef false
  let subEvents ← if subHandle.isEmpty then pure [] else
    subStream port subHandle (fun es => !(named "changed" es).isEmpty) fun e => do
      if e.event == some "watching" && !(← subUpserted.get) then
        subUpserted.set true
        let upRes ← postSub port (.upsert subHandle [{ id := 1, token := subTok2 }])
        subUpsertOk.set (upRes.status == 200)
        IO.sleep 50
        discard <| get port ["write", "2", "post_upsert"]
  let subRemRes ← if subHandle.isEmpty then pure ({ status := 0 } : Response) else postSub port (.remove subHandle [0])
  let subCloseRes ← if subHandle.isEmpty then pure ({ status := 0 } : Response) else postSub port (.close subHandle)
  let subAfterClose ← if subHandle.isEmpty then pure ({ status := 0 } : Response) else postSub port (.upsert subHandle [{ id := 2, token := subTok1 }])
  let subUpsertWasOk ← subUpsertOk.get
  let forged ← stream port ["x" ++ token] (fun es => !(named "denied" es).isEmpty)
  let many ← stream port (List.replicate (Live.tokens_max + 1) token) (fun es => !(named "denied" es).isEmpty)
  let script ← get port Live.scriptPath
  let small ← get port ["span", "2"]
  let large ← get port ["span", "40"] [(Live.watchingHeader, (small.header? Live.tokenHeader).getD "")]
  let oversized ← Client.fetch port
    { method := .get, path := ["span", "2"]
      query := [("pad", String.ofList (List.replicate (Live.token_max + 20) 'a'))]
      headers := [(Live.watchingHeader, (small.header? Live.tokenHeader).getD "")] }
  running.stop.block
  let rechecking ← Http.serve (.router started router (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 200 } }))
    { port := 0, poll_ms := 20 }
  let port := rechecking.port
  IO.sleep settle_ms.toUInt32
  let quiet := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let rechecked ← stream port [quiet] (fun es => !(named "changed" es).isEmpty)
  rechecking.stop.block
  let capped ← Http.serve (.router started router
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], cfg := { conns_max := 1 }, recheck_ms := 600000 } }))
    { port := 0, poll_ms := 20 }
  let capPort := capped.port
  IO.sleep settle_ms.toUInt32
  let capTok := ((← get capPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let capFull ← IO.mkRef ([] : List String)
  let capDone ← IO.mkRef false
  discard <| stream capPort [capTok] (fun _ => false) (timeout_ms := 600) fun e => do
    if e.event == some "watching" && !(← capDone.get) then
      capDone.set true
      let second ← stream capPort [capTok] (fun es => !(named "full" es).isEmpty) (timeout_ms := 1000)
      capFull.set (named "full" second)
  let capGot ← capFull.get
  capped.stop.block
  -- SSE token expiry re-check on subsequent pulls: token valid for 2 s stops stream once expired.
  let expSrv ← Http.serve (.router started router
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], token_s := 2, recheck_ms := 600000 } }))
    { port := 0, poll_ms := 50 }
  let expPort := expSrv.port
  IO.sleep settle_ms.toUInt32
  let expTok := ((← get expPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let expEvents ← stream expPort [expTok] (fun es => !(named "denied" es).isEmpty) (timeout_ms := 4500)
  expSrv.stop.block
  -- SSE session re-check on subsequent pulls: a session that ends mid-stream triggers denied.
  let sessEnd := (← Clock.wallMs) / 1000 + (settle_ms + 999) / 1000 + 2
  let sessSrv ← Http.serve (.router started router
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000
                           sessionOf := fun req => if req.arrived_ms / 1000 < sessEnd then "sess-1" else "" } }))
    { port := 0, poll_ms := 50 }
  let sessPort := sessSrv.port
  IO.sleep settle_ms.toUInt32
  let sessTok := ((← get sessPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let sessEvents ← stream sessPort [sessTok] (fun es => !(named "denied" es).isEmpty) (timeout_ms := 4500)
  sessSrv.stop.block
  -- DB-backed auth revocation (checkAuth): revoking a session emits `expired` on open SSE and returns 401 on POST.
  let revokedRef ← IO.mkRef false
  let revSrv ← Http.serve (.router started router
      (opts := { live := { keys := [⟨0, Hmac.Key.of key⟩], recheck_ms := 600000, revocationCheck_ms := 80
                           sessionOf := fun _ => "sess-rev"
                           checkAuth := some fun sess => do
                             let rev ← revokedRef.get
                             pure (!(rev && sess == "sess-rev")) } }))
    { port := 0, poll_ms := 30 }
  let revPort := revSrv.port
  IO.sleep settle_ms.toUInt32
  let revTok := ((← get revPort ["notes", "1"]).header? Live.tokenHeader).getD ""
  let revCreate ← postSub revPort (.create [{ id := 0, token := revTok }])
  let revHandle := match parseSubResp revCreate with | some (.subscribed h _ _ _) => h | _ => ""
  let revFlipped ← IO.mkRef false
  let revEvents ← if revHandle.isEmpty then pure [] else
    subStream revPort revHandle (fun es => !(named "expired" es).isEmpty) (timeout_ms := 3000) fun e => do
      if e.event == some "watching" && !(← revFlipped.get) then
        revFlipped.set true
        revokedRef.set true
  let revPostAfter ← postSub revPort (.create [{ id := 0, token := revTok }])
  revSrv.stop.block
  -- Runner.start cleans up background threads cleanly when announcements.listen throws.
  let failedStart ← (Live.Runner.start { keys := [⟨0, Hmac.Key.of key⟩], tick_ms := 20, jitter_ms := 5 }
    { current := ⟨0, Hmac.Key.of key⟩ }
    { listen := fun _ => throw (.userError "boom") }).toBaseIO
  -- deferGone keeps deferred connection IDs in `streams.gone` without dropping them past conns_max.
  let deferGoneOk ← do
    let inbox ← Std.CloseableChannel.new (some 1)
    let streams ← IO.mkRef ({} : Live.StreamTable)
    let newConns ← IO.mkRef ({} : Std.HashMap Nat Nat)
    let nextConn ← IO.mkRef 1
    let stopping ← IO.mkRef false
    let stopListening ← IO.mkRef (pure ())
    let keys : Auth.Keys := { current := ⟨0, Hmac.Key.of key⟩ }
    let opts : Live.Options := { keys := [⟨0, Hmac.Key.of key⟩], cfg := { conns_max := 1 }, inbox_max := 1 }
    let onWake ← IO.mkRef (fun (_ : ReqId) => (pure () : BaseIO Unit))
    let r : Live.Runner := { inbox, streams, newConns, nextConn, stopping, stopListening, onWake, opts, keys }
    let now_s := (← Clock.wallMs) / 1000
    let w : Live.Watch := { route := "/notes/1", version := Version.ofCount 1, spans := [.key "notes" [.int 1]] }
    let tok := (w.token keys (now_s + 60) "").getD ""
    let req : Request := { method := .get, path := Live.streamPath, query := [("w", tok)] }
    let r1 ← r.opened req
    let st1 ← streams.get
    let r2 ← r.opened req
    let st2 ← streams.get
    let popped ← inbox.tryRecv
    let c := (st1.gone.toArray)[0]?.getD 0
    r.deferGone c
    let st3 ← streams.get
    let goneMsg ← inbox.tryRecv
    pure ((String.fromUTF8? r1.body).any (fun b => (b.splitOn "inbox_max").length > 1)
      && st1.active.isEmpty && st1.gone.size == 1
      && (String.fromUTF8? r2.body).any (fun b => (b.splitOn "conns_max").length > 1)
      && st2.active.isEmpty && st2.gone.size == 1
      && popped == some (.opened c)
      && st3.gone.isEmpty
      && goneMsg == some (.gone c))
  return [
    (s!"{label}: a program with live routes and no key is refused at start",
      match noKey with | .error e => (toString e).startsWith "live routes need a key" | .ok _ => false),
    (s!"{label}: a program with live routes whose store's driver on a loop does not watch is refused at start",
      match noWatch with | .error e => (toString e).startsWith "live routes need a store" | .ok _ => false),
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
      named "watching" untouched == ["1"] && named "changed" untouched == []),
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
    (s!"{label}: Runner.start cleans up background threads when announcements.listen throws",
      match failedStart with | .error e => toString e == "boom" | .ok _ => false),
    (s!"{label}: deferGone holds its conns_max slot until delivered so no connection ID leaks",
      deferGoneOk),
    (s!"{label}: a token the server's key did not sign is denied",
      named "denied" forged == ["a token does not verify"]),
    (s!"{label}: a stream naming more than tokens_max routes is denied, not cut short",
      (named "denied" many).length == 1 && (named "watching" many).isEmpty),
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

def cells : List (Option Value) :=
  [none, some .null, some (.int (-5)), some (.int 9223372036854775807), some (.bytes ⟨#[0, 124, 255]⟩),
   some (.text "a|b;c~d:e é"), some (.text ""), some (.bool true), some (.bool false)]

def spans : List Span :=
  [.key "notes" [.int 1, .text "x|y"], .range "notes" [(0, .ge (.int 3)), (1, .lt (.text "m"))], .range "t" []]

def watch : Live.Watch :=
  { route := "/users/~alice/notes?a=b~c", version := { xmin := 10, xmax := 15, xip := [11, 13] }, spans }

def signing : Auth.Keys := { current := ⟨0, Hmac.Key.of key⟩, previous := [⟨1, Hmac.Key.of "an older key".toUTF8⟩] }

def other : Auth.Keys := { current := ⟨0, Hmac.Key.of "another key".toUTF8⟩ }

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
        && Live.Watch.decodeText? enc == some watch
        && Live.Watch.decodeText? ("v2" ++ (enc.drop 2).toString) == none
        && Live.Watch.decodeText? (enc.drop 3).toString == none),
    ("live wire: a watch's token is encrypted, session-bound, rotatable, and expires (#653)",
      let t := (watch.token signing 1000 "sess-a").getD ""
      let before := (watch.token { current := ⟨1, Hmac.Key.of "an older key".toUTF8⟩ } 1000 "sess-a").getD ""
      t.startsWith "v2." && !t.contains "notes" && !t.contains "alice"
        && Live.Watch.ofToken? signing 999 t "sess-a" == some watch
        && Live.Watch.ofToken? signing 999 before "sess-a" == some watch
        && Live.Watch.ofToken? signing 999 t "sess-b" == none
        && Live.Watch.ofToken? signing 999 t "" == none
        && Live.Watch.ofToken? other 999 t "sess-a" == none
        && Live.Watch.ofToken? signing 1001 t "sess-a" == none
        && Live.Watch.ofToken? signing 999 ("x" ++ t) "sess-a" == none),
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
      let coarseTok := ({ watch with spans := manySame } : Live.Watch).token signing 1000
      let decoded := coarseTok.bind (Live.Watch.ofToken? signing 999)
      decoded == some { watch with spans := [.range "notes" []] }
        && decoded.any (fun d => Live.covered d.spans manySame)
        && ({ watch with spans := manyTables } : Live.Watch).token signing 1000 == none),
    ("live wire: spans cover a key a range admits, and a range with every condition of another, of the same table only",
      Live.covered [.range "notes" [(0, .ge (.int 3))]]
          [.key "notes" [.int 4], .range "notes" [(0, .ge (.int 3)), (1, .lt (.text "m"))]]
        && !Live.covered [.range "notes" [(0, .gt (.int 5))]] [.range "notes" [(0, .ge (.int 3))]]
        && !Live.covered [.range "notes" [(0, .ge (.int 3)), (1, .lt (.int 9))]] [.range "notes" [(0, .ge (.int 3))]]
        && !Live.covered [.range "notes" [(0, .ge (.int 3))]] [.key "notes" [.int 2]]
        && !Live.covered [.key "notes" [.int 1]] [.key "other" [.int 1]]
        && !Live.covered [.key "notes" [.int 1]] [.range "notes" [(0, .eq (.int 1))]]),
    ("live wire: a stream names between 1 and tokens_max tokens, and an event's id reads back",
      (Live.tokens { method := .get, path := Live.streamPath, query := [] } matches .error _)
        && (Live.tokens { method := .get, path := Live.streamPath, query := List.replicate Live.tokens_max ("w", "t") } matches .ok _)
        && (Live.tokens { method := .get, path := Live.streamPath, query := List.replicate (Live.tokens_max + 1) ("w", "t") } matches .error _)
        && Live.eventId? (Live.eventId 4096 7) == some (4096, 7)),
    ("live wire: Runner.route percent-encodes path segments and query values",
      Live.Runner.route { method := .get, path := ["a/b", "c d"], query := [("k&1", "v=2#3")] }
        == "/a%2Fb/c%20d?k%261=v%3D2%233"),
    ("live wire: outputs wait for a pull once each, and a pull tells one kind, leaving the rest for the next",
      let p := ([.changed 1 [0, 2], .changed 1 [2], .refused 1 2, .refused 1 3] : List Live.Out).foldl Live.Pending.add {}
      p == { refused := [2, 3], changed := [0, 2] }
        && p.next == some (("refused", "2 3"), { changed := [0] })
        && ({ changed := [0] } : Live.Pending).next == some (("changed", "0"), {})
        && ({ resync := true, refused := [3], changed := [0] } : Live.Pending).next == some (("resync", "all"), { refused := [3] })
        && ({ full := true, changed := [0] } : Live.Pending).next == some (("full", "conns_max"), {})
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
      let sTok := ssub.token signing 1000 "sess-a"
      let sDec := sTok.bind (Live.StatelessSub.ofToken? signing 999 · "sess-a")
      let sWrongSess := sTok.bind (Live.StatelessSub.ofToken? signing 999 · "sess-b")
      let sCookie := Live.subCookie "tok123" (some 600) false
      reqs.all (fun r => (Live.SubRequest.ofJson? r.toJson).toOption == some r)
        && resps.all (fun r => (Live.SubResponse.ofJson? r.toJson).toOption == some r)
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", goodH)] } == some goodH
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", badH)] } == none
        && Live.subHandle? { method := .get, path := Live.streamPath, query := [("sub", "bad/handle")] } == none
        && Live.subWatches_max == 64 && Live.subBody_max == 262144
        && opts.token_max == Live.subToken_max && ({} : Live.Options).token_max == Live.token_max
        && sDec == some ssub && sWrongSess == none
        && sCookie.path == "/_lanes/live" && sCookie.httpOnly && sCookie.sameSite == .lax)]

/-- The machine holding `n` watches of distinct keys, `watches_per_conn_max` a connection, after
a loss at the version now. -/
def holding (cfg : Db.Live.Config) (n : Nat) : Live.State :=
  let s := (Db.Live.step cfg Live.footprint {} (.lost (Version.ofCount 0))).1
  (List.range n).foldl (fun s i =>
    let c := i / cfg.watches_per_conn_max
    let s := (Db.Live.step cfg Live.footprint s (.opened c)).1
    (Db.Live.step cfg Live.footprint s (.watch c i [.key notes.table.name [.int (Int64.ofNat i)]] (Version.ofCount 0))).1)
    (Db.Live.step cfg Live.footprint s .tick).1

/-- A commit that touches one watch, a tick, a re-check and a tick: what a tick costs at most. -/
def turn (cfg : Db.Live.Config) (s : Live.State) : Bool :=
  let (s, _) := Db.Live.step cfg Live.footprint s (.commit (Version.ofCount 1) [Change.ofKey notes.table [.int 0]])
  let (s, told) := Db.Live.step cfg Live.footprint s .tick
  let (s, _) := Db.Live.step cfg Live.footprint s .recheck
  let (_, rechecked) := Db.Live.step cfg Live.footprint s .tick
  told.length == 1 && !rechecked.isEmpty

/-- The machine's turn at `watches_max` watches, against a quarter of them, and within a tick. -/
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
    held.1 == cfg.watches_max
      && LanesTests.HttpPieces.atMost atFull (some (opts.tick_ms * 1000000))
      && LanesTests.HttpPieces.atMost atFull ((8 * ·) <$> atQuarter))]

/-- Push-on-notify SSE delivery (#647) wakes the core loop immediately on DB commit (sub-50ms even
with 5s poll/tick timers), and closing a legacy `?w=` SSE socket frees its slot immediately without
waiting for `lease_ms`. -/
def pushNotifyAndDisconnect : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok started ← (Http.start mem program).block
    | return [("live push: store starts", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    cfg := { conns_max := 1 }
    tick_ms := 5000, jitter_ms := 0, recheck_ms := 60000, lease_ms := 30000 }
  let server ← Http.serve (.router started router [] { live := liveOpts })
    { port := 0, cores := 1, tick_ms := 2000 }
  let port := server.port
  try
    let first ← get port ["notes", "1"]
    let tok := (first.header? Live.tokenHeader).getD ""
    let wroteAt ← IO.mkRef 0
    let gotAt ← IO.mkRef 0
    let wrote ← IO.mkRef false
    let events ← stream port [tok] (fun es => es.any (·.event == some "changed")) fun e => do
      if e.event == some "watching" && !(← wrote.get) then
        wrote.set true
        let t0 ← IO.monoMsNow
        wroteAt.set t0
        discard <| get port ["write", "1", "pushed"]
      else if e.event == some "changed" then
        gotAt.set (← IO.monoMsNow)
    let elapsed_ms := (← gotAt.get) - (← wroteAt.get)
    -- Because client 1 closed its socket right after receiving `changed` (and conns_max = 1,
    -- lease_ms = 30000), immediate disconnect cleanup must free the slot so client 2 succeeds now.
    let secondEvents ← stream port [tok] (fun es => es.any (·.event == some "watching"))
      (timeout_ms := 1500)
    server.stop.block
    return [
      (s!"live push: DB commit delivers SSE changed event in < 50ms with 5s tick_ms (#647, actual={elapsed_ms}ms)",
        events.any (·.event == some "changed") && (← gotAt.get) > 0 && elapsed_ms < 50),
      ("live push: closing SSE socket frees conns_max=1 slot immediately without waiting 30s lease_ms",
        secondEvents.any (·.event == some "watching")) ]
  catch e =>
    server.stop.block
    throw e

/-- 2-instance stateless Live test: Instance A mints an authenticated `__lanes_live` cookie scoped
strictly to `Path=/_lanes/live` on `POST /_lanes/live`, and Instance B (zero shared RAM, sharing
only `Auth.Keys` and the DB) hydrates the SSE stream and delivers live `changed` events on commit. -/
def statelessMultiInstance : IO (List (String × Bool)) := do
  let mem ← Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok started ← (Http.start mem program).block
    | return [("live stateless: store starts", false)]
  let liveOpts : Live.Options := {
    keys := [⟨0, Hmac.Key.of key⟩]
    recheck_ms := 600000 }
  let srvA ← Http.serve (.router started router [] { live := liveOpts }) { port := 0, cores := 1, poll_ms := 20 }
  let srvB ← Http.serve (.router started router [] { live := liveOpts }) { port := 0, cores := 1, poll_ms := 20 }
  let portA := srvA.port
  let portB := srvB.port
  try
    IO.sleep 150
    discard <| get portA ["write", "1", "init"]
    let rNote ← get portA ["notes", "1"]
    let watchTok := (rNote.header? Live.tokenHeader).getD ""
    -- POST /_lanes/live on Instance A
    let createRes ← postSub portA (.create [{ id := 0, token := watchTok }])
    let setCookie := (createRes.header? "set-cookie").getD ""
    let cookieScoped := setCookie.contains s!"{Live.subCookieName}="
      && setCookie.contains "Path=/_lanes/live"
      && setCookie.contains "HttpOnly"
      && setCookie.contains "SameSite=Lax"
      && !(setCookie.contains "Path=/;")
    let cookiePair := (setCookie.splitOn ";").headD ""
    let subHandle := match parseSubResp createRes with | some (.subscribed h _ _ _) => h | _ => ""
    let hasJsonToken := match parseSubResp createRes with | some (.subscribed _ _ _ (some t)) => !t.isEmpty | _ => false
    -- Open GET /_lanes/live?sub=<handle> on Instance B (empty RAM!) with Instance A's signed cookie
    let wrote ← IO.mkRef false
    let eventsB ← Client.events portB
      { method := .get, path := Live.streamPath
        query := [("sub", subHandle)]
        headers := [("cookie", cookiePair)] }
      (fun es => !(named "changed" es).isEmpty)
      (timeout_ms := 4000) (onEvent := fun e => do
        if e.event == some "watching" && !(← wrote.get) then
          wrote.set true
          discard <| get portA ["write", "1", "from-instance-a"])
    -- Also test stateless POST upsert on Instance B using Instance A's cookie
    let rNote2 ← get portA ["notes", "2"]
    let watchTok2 := (rNote2.header? Live.tokenHeader).getD ""
    let upsertB ← Client.fetch portB {
      method := .post, path := Live.streamPath
      headers := [("content-type", "application/json"), ("cookie", cookiePair)]
      body := (Live.SubRequest.upsert subHandle [{ id := 1, token := watchTok2 }]).toJson.compress.toUTF8 }
    let upsertScoped := (upsertB.header? "set-cookie").any fun c =>
      c.contains s!"{Live.subCookieName}=" && c.contains "Path=/_lanes/live"
    srvA.stop.block
    srvB.stop.block
    return [
      ("live stateless: POST /_lanes/live sets __lanes_live cookie strictly scoped to Path=/_lanes/live (never Path=/)",
        createRes.status == 200 && cookieScoped && hasJsonToken),
      ("live stateless: Instance B (empty RAM) hydrates GET /_lanes/live and POST upsert from Instance A's signed cookie and delivers invalidations",
        eventsB.any (·.event == some "watching")
          && eventsB.any (·.event == some "changed")
          && upsertB.status == 200 && upsertScoped) ]
  catch e =>
    srvA.stop.block
    srvB.stop.block
    throw e

def live : IO (List (String × Bool)) := do
  return (← serving "live serve" (← Memory.Database.new (begin := some ⟨0, by decide⟩)) 300)
    ++ (← pushNotifyAndDisconnect)
    ++ (← statelessMultiInstance)

end LanesTests.LiveServe
