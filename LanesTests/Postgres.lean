/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Postgres.Conn
import Lanes.Services.Postgres.Attempt
import Lanes.Services.Postgres.Script
import Lanes.Services.Postgres.CoreMachine
import Lanes.Services.Postgres.IO.Core
import Lanes.Lib.Crypto.Certificate
import LanesTests.Live

/-!
PostgreSQL's client against what a real server sent. `LanesTests/Postgres/psql-*.txt` are sessions of
`psql` (libpq 16) with PostgreSQL 16, recorded by a proxy between them; `LanesTests/Postgres/lanes-*.txt`
are sessions of this client with the same server (`LanesTests/PostgresLive.lean` records them). Each
line is `C` or `S`, for what the client or the server wrote, and the bytes of one write in hex.

Every frame of every recording is read by `Frame.read` and decoded, and written again by the
encoders as the same bytes: a differential test of the decoders and the encoders against libpq
and the server. The authentication libpq computed is computed again, from the same password,
nonce and salt, and the connection is replayed through `Conn.step` with what the server sent,
for the replies it must give. The hash functions are tested against their RFCs' vectors.
-/

namespace LanesTests.Postgres

open Lanes Lanes.Postgres

open LanesTests.Live (hex)

def recording (path : String) : IO (List (Bool × ByteArray)) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [dir, bytes] => some (dir == "C", hex bytes)
    | _ => none

/-- The frames of one write, or `none` if it is not whole frames. -/
def frames (bytes : ByteArray) : Option (List (UInt8 × ByteArray × ByteArray)) :=
  go bytes.size 0
where
  go : Nat → Nat → Option (List (UInt8 × ByteArray × ByteArray))
    | 0, _ => none
    | fuel + 1, pos =>
      if pos = bytes.size then some []
      else
        match Frame.read 1073741824 bytes pos with
        | .done tag body next => (go fuel next).map ((tag, body, bytes.extract pos next) :: ·)
        | _ => none

/-- What the server expects next, from the last message it sent. -/
def expectAfter : Option Backend → Frontend.Expect
  | some .authCleartext | some (.authMd5 _) => .password
  | some (.authSasl _) => .saslInitial
  | some (.authSaslContinue _) => .saslResponse
  | _ => .query

/-- Every message of a recording, decoded; `none` where one is not read back or not written
again as the same bytes. -/
def decodeAll (writes : List (Bool × ByteArray)) : Option (List (Sum Frontend Backend)) :=
  go writes none true
where
  go : List (Bool × ByteArray) → Option Backend → Bool → Option (List (Sum Frontend Backend))
    | [], _, _ => some []
    | (true, bytes) :: rest, last, first => do
      let ms ← if first then
          (Frontend.decode .startup bytes).filter (·.encode == bytes) |>.map ([·])
        else
          (frames bytes).bind fun fs => fs.mapM fun (_, _, whole) =>
            (Frontend.decode (expectAfter last) whole).filter (·.encode == whole)
      return ms.map .inl ++ (← go rest last false)
    | (false, bytes) :: rest, _, first => do
      let fs ← frames bytes
      let ms ← fs.mapM fun (tag, body, whole) =>
        (Backend.decode tag body).filter (·.encode == whole)
      return ms.map .inr ++ (← go rest ms.getLast? first)

def frontends (ms : List (Sum Frontend Backend)) : List Frontend :=
  ms.filterMap fun | .inl m => some m | _ => none

def backends (ms : List (Sum Frontend Backend)) : List Backend :=
  ms.filterMap fun | .inr m => some m | _ => none

/-- The request a client message of `psql` stands for. -/
def requestOf : Frontend → Option Request
  | .query sql =>
    if sql.startsWith "BEGIN" then some (.begin .readCommitted)
    else if sql.startsWith "COMMIT" then some .commit
    else if sql.startsWith "ROLLBACK" then some .rollback
    else some (.statement { sql })
  | .parse _ sql _ => some (.statement { sql })
  | _ => none

/-- `psql`'s session replayed through `Conn.step`: each request `psql` sent submitted when
`psql` sent it, and each write of the server received as it came. -/
def replay (cfg : Conn.Config) (writes : List (Bool × ByteArray)) : List Conn.Action :=
  let (c, first) := Conn.start cfg
  let (_, _, actions) := writes.foldl (init := (c, 0, first)) fun (c, n, acc) (client, bytes) =>
    if client then
      match (frames bytes).bind fun fs => fs.head?.bind fun (_, _, w) => Frontend.decode .query w with
      | some m =>
        match requestOf m with
        | some r =>
          let (c, out) := c.step cfg (.submit n r)
          (c, n + 1, acc ++ out)
        | none => (c, n, acc)
      | none => (c, n, acc)
    else
      let (c, out) := c.step cfg (.received bytes)
      (c, n, acc ++ out)
  actions

def replies (actions : List Conn.Action) : List Reply :=
  actions.filterMap fun | .reply _ r => some r | _ => none

def sqlstate (r : Reply) : Option String :=
  match r with
  | .error fields => (fields.find? (·.code == 67)).map (·.value)
  | _ => none

def text (s : String) : Option String := some s

def trustReplies : List Reply := [
  .rows { columns := ["one", "nothing", "greeting"], rows := [[text "1", none, text "héllo, wörld"]]
          tag := "SELECT 1" },
  .rows { columns := ["answer", "echo"], rows := [[text "42", text "a 'quoted' value"]], tag := "SELECT 1" },
  .rows { columns := ["n", "label"], rows := [[text "1", text "row 1"], [text "2", text "row 2"],
          [text "3", text "row 3"]], tag := "SELECT 3" },
  .rows { tag := "BEGIN" },
  .rows { tag := "CREATE TABLE" },
  .rows { columns := ["id"], rows := [[text "1"]], tag := "INSERT 0 1" },
  .rows { columns := ["id", "title"], rows := [[text "1", text "buy milk"]], tag := "SELECT 1" },
  .committed,
  .rows { tag := "BEGIN" },
  .rolledBack,
  .rolledBack ]

def refusal : Except Scram.Refusal (String × ByteArray) → Option Scram.Refusal
  | .error why => some why
  | .ok _ => none

def vectorTests : List (String × Bool) :=
  let md5 (s : String) := Bytes.hex (Md5.hash s.toUTF8)
  [ ("postgres: MD5 gives RFC 1321's digests",
      md5 "" == "d41d8cd98f00b204e9800998ecf8427e" && md5 "a" == "0cc175b9c0f1b6a831c399e269772661"
        && md5 "abc" == "900150983cd24fb0d6963f7d28e17f72"
        && md5 "message digest" == "f96b697d7cb7938d525a2f31aaf161d0"
        && md5 "abcdefghijklmnopqrstuvwxyz" == "c3fcd3d76192e4007dfb496cca67e13b"
        && md5 (String.join (List.replicate 8 "1234567890")) == "57edf4a22be3c955ac49da2e2107b67a"),
    ("postgres: PBKDF2-HMAC-SHA-256 gives RFC 7914's and hashlib's keys",
      Bytes.hex (Pbkdf2.derive "passwd".toUTF8 "salt".toUTF8 1 64)
          == "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc49ca9cccf179b645991664b39d77ef317c71b845b1e30bd509112041d3a19783"
        && Bytes.hex (Pbkdf2.derive "password".toUTF8 "salt".toUTF8 4096 32)
          == "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a"),
    ("postgres: SCRAM-SHA-256 gives RFC 7677's messages",
      let serverFirst := "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
      match Scram.respond .none "user" "pencil" "rOprNGfwEbeRWgbNEkqO" serverFirst 4096 with
      | .ok (final, signature) =>
        final == "c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ="
          && Scram.verify signature "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4="
          && !Scram.verify signature "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G5="
          && !Scram.verify signature "e=invalid-proof"
      | .error _ => false),
    ("postgres: SCRAM refuses a server nonce that does not extend the client's, and too many iterations",
      refusal (Scram.respond .none "" "p" "abc" "r=abd1,s=AAAA,i=1" 10) == some .nonce
        && refusal (Scram.respond .none "" "p" "abc" "r=abc,s=AAAA,i=1" 10) == some .nonce
        && refusal (Scram.respond .none "" "p" "abc" "r=abcd,s=AAAA,i=11" 10) == some .iterations
        && refusal (Scram.respond .none "" "p" "abc" "m=x,r=abcd,s=AAAA,i=1" 10) == some .malformed),
    ("postgres: SCRAM's first message names no user, or escapes its name",
      Scram.mechanism == "SCRAM-SHA-256" && Scram.first .none "" "abc" == "n,,n=,r=abc"
        && Scram.first .none "a=b,c" "x" == "n,,n=a=3Db=2Cc,r=x"),
    ("postgres: SCRAM-SHA-256-PLUS binds the certificate's hash, as Python's hashlib computes it",
      let serverFirst := "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
      let hash : ByteArray := ⟨(List.range 32).toArray.map (·.toUInt8)⟩
      let bound := Scram.respond (.endPoint hash) "user" "pencil" "rOprNGfwEbeRWgbNEkqO" serverFirst 4096
      let unoffered := Scram.respond .unoffered "user" "pencil" "rOprNGfwEbeRWgbNEkqO" serverFirst 4096
      Scram.first (.endPoint hash) "" "abc" == "p=tls-server-end-point,,n=,r=abc"
        && Scram.first .unoffered "" "abc" == "y,,n=,r=abc"
        && (Scram.Binding.endPoint hash).mechanism == "SCRAM-SHA-256-PLUS"
        && Scram.Binding.unoffered.mechanism == "SCRAM-SHA-256"
        && (match bound, unoffered with
          | .ok (final, signature), .ok (final', signature') =>
            final == "c=cD10bHMtc2VydmVyLWVuZC1wb2ludCwsAAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh8=,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=nY1Wus9a+gM2DrbQ1msXFgyhW6KM5ktOxWiU+/P/EGY="
              && Scram.verify signature "v=RwppMGddhz/J0lFYaRReBjXcQeNUFP5Qc76Lo5Exrig="
              && final' == "c=eSws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=FoqiHTtQEDE8lz1CdaEe3tK4mS+iMDTl77SPyDS53DY="
              && Scram.verify signature' "v=dI4KpiQJwBr1+V+K6U1dA6l6I4I9DUNXWND4pcpRU3U="
          | _, _ => false)) ]

/-- What a ready connection answers a statement whose reply is `rows`, each a row of one value,
and whether it is then ready for the next request. -/
def replyTo (cfg : Conn.Config) (rows : List String) : List Conn.Action × Bool :=
  let (c, _) := Conn.submit cfg 1 (.statement { sql := "SELECT v FROM t" }) { phase := .ready }
  let reply := rows.map (fun v => Backend.dataRow [some v.toUTF8])
    ++ [.commandComplete s!"SELECT {rows.length}", .readyForQuery .idle]
  let (c, actions) := Conn.step cfg c (.received (reply.foldl (fun acc m => acc ++ m.encode) .empty))
  (actions, c.reusable)

def replyTests : List (String × Bool) :=
  let cfg : Conn.Config := { user := "u", database := "d", rows_max := 3, replyBytes_max := 24 }
  let rows (vs : List String) : Reply := .rows { rows := vs.map fun v => [some v], tag := s!"SELECT {vs.length}" }
  [ ("postgres: a row's bytes are each value's four bytes of length and its bytes",
      Conn.rowBytes [some "abcd", none, some ""] == 16),
    ("postgres: a reply of replyBytes_max bytes of rows is answered, and of one more is too large",
      replyTo cfg ["abcd", "efgh", "ijkl"] == ([.reply 1 (rows ["abcd", "efgh", "ijkl"])], true)
        && replyTo cfg ["abcd", "efgh", "ijklm"] == ([.reply 1 .tooLarge], true)),
    ("postgres: after the row that passes replyBytes_max the rest are read and dropped, and the connection is ready",
      replyTo { cfg with rows_max := 9 } ["abcdefghijklmnopqrstuvwxyz", "a", "b", "c"] == ([.reply 1 .tooLarge], true)),
    ("postgres: a row past replyBytes_max, after rows of exactly replyBytes_max bytes, makes the reply too large",
      replyTo cfg ["abcdefghijklmnopqrst"] == ([.reply 1 (rows ["abcdefghijklmnopqrst"])], true)
        && replyTo cfg ["abcdefghijklmnopqrst", "x"] == ([.reply 1 .tooLarge], true)),
    ("postgres: a message of message_max bytes is sent, and bytes up to message_max and one more are read at once",
      let reply := [Backend.dataRow [some "a".toUTF8], .commandComplete "SELECT 1", .readyForQuery .idle]
      let bytes := reply.foldl (fun acc m => acc ++ m.encode) .empty
      let tight := { cfg with message_max := bytes.size - 1 }
      Conn.fits { cfg with message_max := 4 } .sync && !Conn.fits { cfg with message_max := 3 } .sync
        && replyTo tight ["a"] == ([.reply 1 (rows ["a"])], true)),
    ("postgres: a reply of more rows than rows_max is too large",
      replyTo cfg ["a", "b", "c"] == ([.reply 1 (rows ["a", "b", "c"])], true)
        && replyTo cfg ["a", "b", "c", "d"] == ([.reply 1 .tooLarge], true)),
    ("postgres: startup pins bytea_output=hex alongside client_encoding=UTF8",
      match Conn.startup cfg with
      | .startup params => params.contains ("bytea_output", "hex") && params.contains ("client_encoding", "UTF8")
      | _ => false),
    ("postgres: BackendKeyData is retained and cancelBytes builds a 16-byte CancelRequest",
      let (c, _) := Conn.start cfg
      let (c, _) := Conn.step cfg c (.received (Backend.authOk.encode
        ++ (Backend.backendKeyData 12345 67890).encode
        ++ (Backend.readyForQuery .idle).encode))
      let expected := cancelRequest 12345 67890
      c.backendKey == some (12345, 67890)
        && c.cancelBytes == some expected
        && expected.size == 16
        && expected.data.toList.take 8 == [0, 0, 0, 16, 4, 210, 22, 46]),
    ("postgres: NegotiateProtocolVersion round-trips and is accepted during auth",
      let npv := Backend.negotiateProtocolVersion 196608 ["_pq_.foo", "_pq_.bar"]
      let wire := npv.encode
      let rt := match Frame.read 4096 wire 0 with
        | .done tag body _ => Backend.decode tag body == some npv
        | _ => false
      let (c, _) := Conn.start cfg
      let (c, a) := Conn.step cfg c (.received (npv.encode ++ Backend.authOk.encode
        ++ (Backend.readyForQuery .idle).encode))
      rt && c.phase == .ready && a.contains .opened),
    ("postgres: ParameterStatus is accepted across auth phases without closing",
      let ps := (Backend.parameterStatus "server_version" "16.4").encode
      let authCfg : Conn.Config := { cfg with password := some ⟨"pw"⟩, requireScram := false, allowCleartext := true }
      let (c, _) := Conn.start authCfg
      let (c, _) := Conn.step authCfg c (.received (ps ++ Backend.authCleartext.encode))
      let (c, a) := Conn.step authCfg c (.received (ps ++ Backend.authOk.encode ++ (Backend.readyForQuery .idle).encode))
      c.phase == .ready && a.contains .opened),
    ("postgres: PortalSuspended answers tooLarge and keeps connection synced and reusable",
      let (c, _) := Conn.submit cfg 1 (.statement { sql := "SELECT v FROM t" }) { phase := .ready }
      let bytes := [Backend.dataRow [some "a".toUTF8], .portalSuspended, .readyForQuery .idle].foldl
        (fun acc m => acc ++ m.encode) .empty
      let (c, a) := Conn.step cfg c (.received bytes)
      a == [.reply 1 .tooLarge] && c.reusable),
    ("postgres: cleartext password containing NUL byte is refused with closing invalid",
      let badCfg : Conn.Config := { cfg with password := some ⟨"ab\x00cd"⟩, allowCleartext := true, requireScram := false }
      let (c, _) := Conn.start badCfg
      let (c, a) := Conn.step badCfg c (.received Backend.authCleartext.encode)
      c.phase == .closed && a == [.close .invalid]),
    ("postgres: SCRAM SASLprep (RFC 4013) normalizes non-ASCII and verify accepts trailing extensions",
      let prepOk := Scram.saslPrep "ascii-123!" == "ascii-123!"
        && Scram.saslPrep "I\u00ADX" == "IX"
        && Scram.saslPrep "a\u00A0b" == "a b"
        && Scram.saslPrep "\u2168" == "IX"
        && Scram.saslPrep "\uFF21\uFF22" == "AB"
        && Scram.saslPrep "e\u0301" == "é"
      let serverFirst := "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
      let extOk := match Scram.respond .none "user" "pencil" "rOprNGfwEbeRWgbNEkqO" serverFirst 4096 with
        | .ok (_, sig) => Scram.verify sig "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=,ext=foo"
        | .error _ => false
      prepOk && extOk),
    ("postgres: LRU prepared-statement cache promotes hits and evicts the least-recently-used entry",
      let lruCfg : Conn.Config := { cfg with prepared_max := 2 }
      let stA : Statement := { sql := "SELECT 1", prepare := true }
      let stB : Statement := { sql := "SELECT 2", prepare := true }
      let stC : Statement := { sql := "SELECT 3", prepare := true }
      let okReply := [Backend.parseComplete, .bindComplete, .noData, .commandComplete "SELECT 1", .readyForQuery .idle].foldl
        (fun acc m => acc ++ m.encode) .empty
      let c0 : Conn := { phase := .ready }
      let (c1, _) := Conn.step lruCfg c0 (.submit 1 (.statement stA))
      let (c1, _) := Conn.step lruCfg c1 (.received okReply)
      let (c2, _) := Conn.step lruCfg c1 (.submit 2 (.statement stB))
      let (c2, _) := Conn.step lruCfg c2 (.received okReply)
      -- Reuse A: promotes A to MRU so B becomes LRU (at head).
      let (c3, _) := Conn.step lruCfg c2 (.submit 3 (.statement stA))
      let hitReply := [Backend.bindComplete, .noData, .commandComplete "SELECT 1", .readyForQuery .idle].foldl
        (fun acc m => acc ++ m.encode) .empty
      let (c3, _) := Conn.step lruCfg c3 (.received hitReply)
      -- Next uncached statement C must evict B (LRU), NOT A!
      c2.prepared.map (·.1) == ["SELECT 1", "SELECT 2"]
        && c3.prepared.map (·.1) == ["SELECT 2", "SELECT 1"]
        && Conn.use lruCfg c3 (.statement stC) == .replace (Conn.statementName "SELECT 2") (Conn.statementName "SELECT 3")),
    ("postgres: Request.batch pipelines BEGIN + multiple statements in 1 RTT and returns batchRows",
      let req := Request.batch (.begin .serializableReadOnly)
        [{ sql := "SELECT 1" }, { sql := "SELECT 2" }]
      let (c, qActs) := Conn.submit cfg 7 req { phase := .ready }
      let wireReply :=
        [ Backend.parseComplete, .bindComplete, .commandComplete "BEGIN",
          .parseComplete, .bindComplete, .rowDescription [{ name := "a", type := 25, size := 0, modifier := 0 }], .dataRow [some "1".toUTF8], .commandComplete "SELECT 1",
          .parseComplete, .bindComplete, .rowDescription [{ name := "b", type := 25, size := 0, modifier := 0 }], .dataRow [some "2".toUTF8], .commandComplete "SELECT 1",
          .readyForQuery .inTx ].foldl (fun acc m => acc ++ m.encode) .empty
      let (c, rActs) := Conn.step cfg c (.received wireReply)
      (qActs matches [.query 7 _])
        && rActs == [.reply 7 (.batchRows
            [{ columns := ["a"], rows := [[some "1"]], tag := "SELECT 1" },
             { columns := ["b"], rows := [[some "2"]], tag := "SELECT 1" }])]
        && c.status == .inTx),
    ("postgres: Request.batch .beginCommit pipelines BEGIN + statements + COMMIT in 1 RTT and returns batchCommitted",
      let req := Request.batch (.beginCommit .serializable)
        [{ sql := "INSERT INTO t VALUES (1) RETURNING 1" }, { sql := "INSERT INTO t VALUES (2) RETURNING 1" }]
      let (c, qActs) := Conn.submit cfg 8 req { phase := .ready }
      let wireReply :=
        [ Backend.parseComplete, .bindComplete, .commandComplete "BEGIN",
          .parseComplete, .bindComplete, .rowDescription [{ name := "a", type := 23, size := 0, modifier := 0 }], .dataRow [some "1".toUTF8], .commandComplete "INSERT 0 1",
          .parseComplete, .bindComplete, .rowDescription [{ name := "b", type := 23, size := 0, modifier := 0 }], .dataRow [some "1".toUTF8], .commandComplete "INSERT 0 1",
          .parseComplete, .bindComplete, .commandComplete "COMMIT",
          .readyForQuery .idle ].foldl (fun acc m => acc ++ m.encode) .empty
      let (c, rActs) := Conn.step cfg c (.received wireReply)
      (qActs matches [.query 8 _])
        && rActs == [.reply 8 (.batchCommitted
            [{ columns := ["a"], rows := [[some "1"]], tag := "INSERT 0 1" },
             { columns := ["b"], rows := [[some "1"]], tag := "INSERT 0 1" }])]
        && c.reusable),
    ("postgres: Request.batch .commit on an idle connection is refused pre-send, and an unexpected COMMIT outcome is unknown (never rolledBack)",
      let req := Request.batch .commit [{ sql := "INSERT INTO t VALUES (1)" }]
      let idleConn : Conn := { phase := .ready, status := .idle }
      let (cIdle, actsIdle) := Conn.submit cfg 9 req idleConn
      let pUnexpected : Conn.Pending := {
        id := 9, kind := .batchCommit, began := false,
        completed := [{ tag := "COMMIT" }, { tag := "INSERT 0 1" }] }
      let out := Conn.outcome cfg pUnexpected .idle .idle
      actsIdle == [.reply 9 (.refused .invalid)]
        && cIdle.queue.isEmpty
        && out == .unknown
        && out != .rolledBack),
    ("postgres: committing Request.batch (.beginCommit and .commit) queued behind an in-flight BEGIN is refused pre-send with queue unchanged",
      let (cBegun, beginActs) := Conn.submit cfg 10 (.begin .serializable) { phase := .ready, status := .idle }
      let (cAfterBeginCommit, actsBC) :=
        Conn.submit cfg 11 (.batch (.beginCommit .serializable) [{ sql := "INSERT INTO t VALUES (1)" }]) cBegun
      let (cAfterCommit, actsC) :=
        Conn.submit cfg 12 (.batch .commit [{ sql := "INSERT INTO t VALUES (2)" }]) cBegun
      (beginActs matches [.query 10 _])
        && !cBegun.queue.isEmpty
        && actsBC == [.reply 11 (.refused .invalid)]
        && cAfterBeginCommit.queue == cBegun.queue
        && actsC == [.reply 12 (.refused .invalid)]
        && cAfterCommit.queue == cBegun.queue),
    ("postgres: a pool of 10 with a runner of 1 gives 4 cores 3, 2, 2 and 2, and is refused for 10 cores or a runner of 0",
      (List.range 4).map (Postgres.coreSlice 10 1 4) == [3, 2, 2, 2]
        && Postgres.sliceProblem 10 1 9 == none && (Postgres.sliceProblem 10 1 10).isSome
        && (Postgres.sliceProblem 10 0 0).isSome && (Postgres.sliceProblem 1 2 0).isSome
        && Postgres.sliceProblem 1 1 0 == none),
    ("postgres: a dial past its deadline is slow and its connection, told `.deadline`, asks to close: failed with no target left, dialled again with one; a request is slow at its own deadline, an idle or closed connection never; the loop wakes at the first deadline",
      let dial : Wire.LineOf Unit := {
        socket := 1, peerAddr := .empty, peerPort := 5432
        target := { host := "127.0.0.1", port := 5432, password := none }, want := .any, dialRest := []
        cfg := cfg, conn := {}, since_ms := 100 }
      let next : TargetSessionAttrs × Target := (.any, { host := "127.0.0.2", port := 5432, password := none })
      let client : Client.Config :=
        { host := "127.0.0.1", conn := cfg, timeout_ms := 3000, connectTimeout_ms := some 500 }
      let lines (line : Wire.LineOf Unit) (use : Core.UseOf Unit Unit) :
          Std.HashMap Nat (Core.LineOf Unit Unit Unit) :=
        Std.HashMap.emptyWithCapacity.insert 7 { wire := line, use }
      let slow (line : Wire.LineOf Unit) (now : Nat) (use : Core.UseOf Unit Unit := .idle) :=
        Core.collectSlowLines client now (lines line use)
      let wake (line : Wire.LineOf Unit) (use : Core.UseOf Unit Unit := .idle) :=
        Core.nextDeadline client {} (lines line use)
      let opened := { dial with opened := true }
      slow dial 599 == [] && slow dial 600 == [7]
        && slow { dial with dialRest := [next] } 600 == [7]
        && (Wire.stepConn dial .deadline).2 == [.close .deadline]
        && (Wire.stepClose dial .deadline matches .failed .deadline)
        && (Wire.stepClose { dial with dialRest := [next] } .deadline matches .redial [_] .deadline)
        && slow opened 100000 == [] && slow opened 3099 (.prune 3) == []
        && slow opened 3100 (.prune 3) == [7]
        && slow { dial with closed := true } 100000 == []
        && wake dial == some 600 && wake opened (.prune 3) == some 3100 && wake opened == none),
    ("postgres: Request.batch prepares statements on empty queue and reuses cached prepared names",
      let prepCfg : Conn.Config := { cfg with prepared_max := 4 }
      let st1 : Statement := { sql := "SELECT 1", prepare := true }
      let st2 : Statement := { sql := "SELECT 2", prepare := true }
      let req := Request.batch (.begin .serializableReadOnly) [st1, st2]
      let c0 : Conn := { phase := .ready }
      let u1 := Conn.use prepCfg c0 req
      let (c1, _) := Conn.submit prepCfg 1 req c0
      let batchWire :=
        [ Backend.parseComplete, .bindComplete, .commandComplete "BEGIN",
          .parseComplete, .bindComplete, .commandComplete "SELECT 1",
          .parseComplete, .bindComplete, .commandComplete "SELECT 1",
          .readyForQuery .inTx ].foldl (fun acc m => acc ++ m.encode) .empty
      let (c2, _) := Conn.step prepCfg c1 (.received batchWire)
      let u2 := Conn.use prepCfg c2 req
      let preparesFirst := match u1 with
        | .batch _ (some (0, name)) => name == Conn.statementName "SELECT 1"
        | _ => false
      let reusesFirstAndPreparesSecond := match u2 with
        | .batch names (some (1, name)) =>
          names[0]? == some (some (Conn.statementName "SELECT 1"))
            && name == Conn.statementName "SELECT 2"
        | _ => false
      preparesFirst && reusesFirstAndPreparesSecond) ]

/-- This client's session replayed: the server's writes received as they came, and each request
submitted where the recording has the client send it. What the connection sends, all of it,
must be the bytes the recording has the client send. -/
def replayExact (cfg : Conn.Config) (writes : List (Bool × ByteArray)) (requests : List Request) :
    Bool :=
  let sent (actions : List Conn.Action) : ByteArray := actions.foldl (init := .empty) fun acc a =>
    match a with
    | .send b | .query _ b => acc ++ b
    | _ => acc
  let (c, first) := Conn.start cfg
  let (_, _, out) := (writes.drop 1).foldl (init := (c, requests, sent first)) fun (c, rs, out) (client, bytes) =>
    if client then
      if bytes[0]? == some 112 then (c, rs, out)
      else if bytes[0]? == some 88 then
        let (c, actions) := c.step cfg .stop
        (c, rs, out ++ sent (actions.take 1))
      else
        match rs with
        | r :: rest =>
          let (c, actions) := c.step cfg (.submit 0 r)
          (c, rest, out ++ sent actions)
        | [] => (c, rs, out)
    else
      let (c, actions) := c.step cfg (.received bytes)
      (c, rs, out ++ sent actions)
  out == writes.foldl (fun acc (client, bytes) => if client then acc ++ bytes else acc) .empty

def recorded (name : String) : IO (List (Bool × ByteArray)) := recording s!"LanesTests/Postgres/{name}.txt"

def scramConfig (nonce : String) : Conn.Config :=
  { user := "lanes_scram", database := "lanes_test", password := some ⟨"scram-pw"⟩, nonce }

def scramConfig' (nonce : String) : Conn.Config := { scramConfig nonce with user := "lanes_scram" }

def md5Config : Conn.Config :=
  { user := "lanes_md5", database := "lanes_test", password := some ⟨"md5-pw"⟩, allowMd5 := true,
    requireScram := false }

def clearConfig (allow : Bool) : Conn.Config :=
  { user := "lanes_clear", database := "lanes_test", password := some ⟨"clear-pw"⟩, allowCleartext := allow,
    requireScram := false }

/-- What a connection with a password does when the server answers its start-up with `first`
and then says it is ready. -/
def afterAuth (cfg : Conn.Config) (first : Backend) : List Conn.Action :=
  let (c, _) := Conn.start cfg
  let (c, a) := Conn.step cfg c (.received first.encode)
  let (_, b) := Conn.step cfg c (.received (Backend.readyForQuery .idle).encode)
  a ++ b

def sends (actions : List Conn.Action) : Bool := actions.any fun | .send _ => true | _ => false

/-- Scripts run on answers given here (`Script.run`): what they send, in order, and what they
answer. -/
def scriptTests : List (String × Bool) :=
  let lock := Request.statement { sql := s!"SELECT pg_advisory_lock({Postgres.migrationsLock})" }
  let unlock := Request.statement { sql := s!"SELECT pg_advisory_unlock({Postgres.migrationsLock})" }
  let bad := Request.statement { sql := "CREATE TABLE b (id bigint);" }
  let answer (lost : Request) (r : Request) : Reply :=
    if r == lost then .unknown
    else match r with
      | .commit => .committed
      | _ => .rows { columns := ["name", "sha256"] }
  let files := [("0001_a.sql", "CREATE TABLE a (id bigint);\n"), ("0002_b.sql", "CREATE TABLE b (id bigint);\n")]
  let (ran, ranErrors) := Script.run (answer .rollback) (Postgres.migrateOnce files)
  let (lost, lostErrors) := Script.run (answer bad) (Postgres.migrateOnce files)
  [ ("postgres script: migrateOnce takes the advisory lock first and gives it back last",
      ranErrors.isEmpty && ran.head? == some lock && ran.getLast? == some unlock
        && ran.contains .commit),
    ("postgres script: a migration whose connection is lost is a problem, and the lock is still asked back",
      !lostErrors.isEmpty && lost.getLast? == some unlock && !lost.contains .commit) ]

/-- A server that never proves it knows the password: `AuthenticationOk` at once, which is
`trust`, or a request for MD5 or a cleartext password, any of which an impostor on the path can
send. -/
def downgradeTests : List (String × Bool) :=
  let cfg : Conn.Config :=
    { user := "lanes", database := "lanes", password := some ⟨"pw"⟩, nonce := "abcdefghijklmnop" }
  let md5 := Backend.authMd5 ⟨#[1, 2, 3, 4]⟩
  [ ("postgres: with a password, AuthenticationOk before SCRAM closes the connection, unopened",
      let a := afterAuth cfg .authOk
      !a.contains .opened && a.contains (.close .signature)),
    ("postgres: with a password, MD5 and cleartext are refused by default, nothing sent",
      let m := afterAuth cfg md5
      let t := afterAuth { cfg with allowCleartext := true } .authCleartext
      !sends m && m.contains (.close .method) && !sends t && t.contains (.close .method)
        && !sends (afterAuth { cfg with allowMd5 := true } md5)),
    ("postgres: with requireScram off, trust and an allowed MD5 open as before",
      (afterAuth { cfg with requireScram := false } .authOk).contains .opened
        && sends (afterAuth { cfg with requireScram := false, allowMd5 := true } md5)),
    ("postgres: without a password, a server that trusts the user opens",
      (afterAuth { cfg with password := none } .authOk).contains .opened),
    ("postgres: once a password is sent, the server asking again closes the connection: the password goes once",
      let open_ := { cfg with requireScram := false, allowCleartext := true, allowMd5 := true }
      let twice (first : Backend) : List Conn.Action × List Conn.Action :=
        let (c, _) := Conn.start open_
        let (c, a) := Conn.step open_ c (.received first.encode)
        (a, (Conn.step open_ c (.received first.encode)).2)
      [Backend.authCleartext, md5].all fun first =>
        let (a, b) := twice first
        sends a && !sends b && b.contains (.close .protocol)),
    ("postgres: SCRAM's nonce is printable ASCII from ! to ~ but the comma (RFC 5802 §7)",
      Conn.nonceOk "!~" && !Conn.nonceOk "a,b" && !Conn.nonceOk "a b" && !Conn.nonceOk ""
        && !Conn.nonceOk "a\x7f") ]

/-- A connection that asks for TLS: what it sends and does as the server answers. -/
def tlsTests : List (String × Bool) :=
  let cfg : Conn.Config :=
    { user := "lanes", database := "lanes", password := some ⟨"pw"⟩, nonce := "abcdefghijklmnop",
      encryption := .negotiated }
  let (c, first) := Conn.start cfg
  let answer (bytes : List UInt8) := Conn.step cfg c (.received ⟨bytes.toArray⟩)
  let (afterS, startTls) := answer [83]
  let secured (cfg : Conn.Config) (c : Conn) (endPoint : Option ByteArray) (alpn : ByteArray) :=
    Conn.step cfg c (.secured endPoint alpn)
  let hash : ByteArray := ⟨#[7, 7, 7]⟩
  let (afterTls, startup) := secured cfg afterS (some hash) .empty
  let offer (cfg : Conn.Config) (c : Conn) (mechanisms : List String) :=
    Conn.step cfg c (.received (Backend.authSasl mechanisms).encode)
  let both := ["SCRAM-SHA-256-PLUS", "SCRAM-SHA-256"]
  let initial (b : Scram.Binding) :=
    Conn.Action.send (Frontend.saslInitial b.mechanism (Scram.first b "" cfg.nonce).toUTF8).encode
  [ ("postgres tls: SSLRequest is the eight bytes of length 8 and code 80877103",
      Conn.sslRequest.data.toList == [0, 0, 0, 8, 4, 210, 22, 47]
        && first == [.send Conn.sslRequest] && c.phase == .sslRequest),
    ("postgres tls: an S starts the handshake, and the start-up is sent only once it is done",
      startTls == [.startTls] && afterS.phase == .handshake
        && startup == [.send (Conn.startup cfg).encode] && afterTls.phase == .startup
        && afterTls.endPoint == some hash),
    ("postgres tls: an N is refused, nothing sent",
      let (c', a) := answer [78]
      c'.phase == .closed && a == [.close .refusedTls]),
    ("postgres tls: bytes after the S, sent in the clear, are refused (CVE-2021-23222)",
      let (_, a) := answer [83, 82, 0, 0, 0, 8, 0, 0, 0, 0]
      a == [.close .protocol] && (answer [69, 0, 0, 0, 4]).2 == [.close .protocol]),
    ("postgres tls: a stop before TLS sends nothing; a failed handshake closes with its reason",
      (Conn.step cfg c .stop).2 == [.close .stopped]
        && (Conn.step cfg afterS (.insecure "bad")).2 == [.close (.tls "bad")]
        && (Conn.step cfg afterS (.submit 1 .commit)).2 == [.reply 1 (.refused .notReady)]),
    ("postgres tls: direct TLS starts with the handshake and needs the ALPN protocol postgresql",
      let d := { cfg with encryption := .direct }
      let (c, a) := Conn.start d
      a == [.startTls] && c.phase == .handshake
        && (secured d c none .empty).2 == [.close .alpn]
        && (secured d c none "h2".toUTF8).2 == [.close .alpn]
        && (secured d c none "postgresql".toUTF8).2 == [.send (Conn.startup d).encode]
        && (secured cfg afterS none "h2".toUTF8).2 == [.close .alpn]),
    ("postgres tls: SCRAM-SHA-256-PLUS is chosen when offered, bound to the certificate's hash",
      let (c', a) := offer cfg afterTls both
      a == [initial (.endPoint hash)] && c'.phase == .sasl (.endPoint hash)),
    ("postgres tls: a server that does not offer PLUS is told the client could bind (y)",
      (offer cfg afterTls ["SCRAM-SHA-256"]).2 == [initial .unoffered]),
    ("postgres tls: with channel binding required, a server without PLUS is refused",
      let r := { cfg with channelBinding := .require }
      (offer r afterTls ["SCRAM-SHA-256"]).2 == [.close .method]
        && (offer r afterTls both).2 == [initial (.endPoint hash)]
        && (offer r { afterTls with endPoint := none } both).2 == [.close .method]),
    ("postgres tls: with channel binding disabled, or a certificate with no hash, n is sent",
      (offer { cfg with channelBinding := .disable } afterTls both).2 == [initial .none]
        && (offer cfg { afterTls with endPoint := none } both).2 == [initial .none]),
    ("postgres tls: without TLS, PLUS is never chosen, and requiring it refuses",
      let plain := { cfg with encryption := .plain }
      let (c, _) := Conn.start plain
      (offer plain c both).2 == [initial .none]
        && (offer { plain with channelBinding := .require } c both).2 == [.close .method]),
    ("postgres tls: a connection is reusable only open, idle, and with nothing in flight",
      let ready : Conn := { phase := .ready }
      ready.reusable && !{ ready with status := .inTx }.reusable
        && !{ ready with queue := [{ id := 0, kind := .commit }] }.reusable
        && !({ phase := .closed } : Conn).reusable) ]

/-- The certificate's signature algorithm, and the hash RFC 5929 takes for it. -/
def endPointTests : List (String × Bool) :=
  let cert (oid : List Nat) : ByteArray :=
    (Der.sequence [.sequence [.int 0], .sequence [.oid oid, .null], .bits { bytes := [1] }]).encode
  let pkcs1 (n : Nat) := Certificate.pkcs1 ++ [n]
  [ ("certificate: the hash of tls-server-end-point is the signature's, SHA-256 for MD5 and SHA-1",
      Certificate.hashOf (pkcs1 11) == some .sha256 && Certificate.hashOf (pkcs1 5) == some .sha256
        && Certificate.hashOf (pkcs1 4) == some .sha256 && Certificate.hashOf (pkcs1 12) == some .sha384
        && Certificate.hashOf (pkcs1 13) == some .sha512
        && Certificate.hashOf (Certificate.ecdsa ++ [3, 2]) == some .sha256
        && Certificate.hashOf (Certificate.ecdsa ++ [3, 3]) == some .sha384
        && Certificate.hashOf (Certificate.ecdsa ++ [3, 4]) == some .sha512
        && Certificate.hashOf (Certificate.ecdsa ++ [1]) == some .sha256
        && Certificate.hashOf (pkcs1 10) == none && Certificate.hashOf [1, 3, 101, 112] == none),
    ("certificate: the signature algorithm is read from the outer SEQUENCE",
      Certificate.signatureAlgorithm (cert (pkcs1 12)) == some (pkcs1 12)
        && Certificate.endPoint (cert (pkcs1 12)) == some (Sha512.hash384 (cert (pkcs1 12)))
        && Certificate.endPoint (cert (pkcs1 11)) == some (Sha256.hash (cert (pkcs1 11)))
        && Certificate.endPoint (cert [1, 3, 101, 112]) == none
        && Certificate.endPoint .empty == none
        && Certificate.endPoint ((cert (pkcs1 11)).extract 0 10) == none
        && Certificate.endPoint ((cert (pkcs1 11)).push 0) == none),
    ("certificate: the signature algorithm is read from bytes written by hand",
      let der : ByteArray := ⟨#[0x30, 0x18, 0x30, 0x03, 0x02, 0x01, 0x00, 0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48,
        0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b, 0x05, 0x00, 0x03, 0x02, 0x00, 0x01]⟩
      Certificate.signatureAlgorithm der == some (pkcs1 11) && cert (pkcs1 11) == der),
    ("certificate: a tbsCertificate that is not a SEQUENCE has no signature algorithm",
      let oid := Der.oid (pkcs1 11)
      Certificate.signatureAlgorithm
          (Der.sequence [.sequence [], .sequence [oid, .null], .bits { bytes := [1] }]).encode == some (pkcs1 11)
        && [Der.int 0, .cons ⟨.context, 0⟩ [], .octets []].all fun tbs => Certificate.signatureAlgorithm
          (Der.sequence [tbs, .sequence [oid, .null], .bits { bytes := [1] }]).encode == none),
    ("certificate: an object identifier of Der's limit of bytes is read, and one of a byte more is not",
      let arcs (bytes : Nat) : List Nat := [1, 2] ++ List.replicate (bytes - 1) 1
      let limit := Der.maxOidBytes
      Certificate.signatureAlgorithm (cert (arcs limit)) == some (arcs limit)
        && Certificate.signatureAlgorithm (cert (arcs (limit + 1))) == none
        && Certificate.signatureAlgorithm (cert (arcs 90000)) == none),
    ("certificate: a length in more bytes than it takes is not DER, and has no binding",
      let der := cert (pkcs1 11)
      der.get! 1 < 128 && Certificate.endPoint (⟨#[0x30, 0x81, der.get! 1]⟩ ++ der.extract 2 der.size) == none) ]

def psqlTests : IO (List (String × Bool)) := do
  let names := ["psql-trust", "psql-cleartext", "psql-md5", "psql-scram", "psql-scram-wrong",
    "lanes-trust", "lanes-md5", "lanes-scram", "lanes-scram-wrong"]
  let mut results := []
  for name in names do
    let writes ← recorded name
    results := results ++ [(s!"postgres: every message of {name} is read and written again as the same bytes",
      !writes.isEmpty && (decodeAll writes).isSome)]
  let md5 := (decodeAll (← recorded "psql-md5")).getD []
  let md5Right := match backends md5, frontends md5 with
    | .authMd5 salt :: _, _ :: .password sent :: _ => sent == md5Answer "lanes_md5" "md5-pw" salt
    | _, _ => false
  let scram := (decodeAll (← recorded "psql-scram")).getD []
  let nonceOf (data : ByteArray) := ((String.fromUTF8? data).getD "").drop 8 |>.toString
  let scramRight := match backends scram, frontends scram with
    | _ :: .authSaslContinue first :: .authSaslFinal final :: _, _ :: .saslInitial _ data :: .saslResponse sent :: _ =>
      match Scram.respond .none "" "scram-pw" (nonceOf data) ((String.fromUTF8? first).getD "") 4096 with
      | .ok (mine, signature) => mine.toUTF8 == sent && Scram.verify signature ((String.fromUTF8? final).getD "")
      | .error _ => false
    | _, _ => false
  let scramNonce := match frontends scram with
    | _ :: .saslInitial _ data :: _ => nonceOf data
    | _ => ""
  let trust := replay { user := "lanes_trust", database := "lanes_test" } (← recorded "psql-trust")
  let trustReplies' := (replies trust).filter fun r => (sqlstate r).isNone
  let errors := (replies trust).filterMap sqlstate
  let scramReplay := replay (scramConfig scramNonce) (← recorded "psql-scram")
  let wrong := (decodeAll (← recorded "psql-scram-wrong")).getD []
  let wrongNonce := match frontends wrong with
    | _ :: .saslInitial _ data :: _ => nonceOf data
    | _ => ""
  let wrongReplay := replay (scramConfig wrongNonce) (← recorded "psql-scram-wrong")
  let md5Replay := replay md5Config (← recorded "psql-md5")
  let cleartext ← recorded "psql-cleartext"
  let clearReplay (allow : Bool) := replay (clearConfig allow) cleartext
  let lanesNonce (name : String) : IO String := do
    let ms := (decodeAll (← recorded name)).getD []
    return match frontends ms with
      | _ :: .saslInitial _ data :: _ => nonceOf data
      | _ => ""
  let who := Request.statement { sql := "SELECT current_user" }
  let lanesTrust := replayExact { user := "lanes_trust", database := "lanes_test" } (← recorded "lanes-trust")
    [.statement { sql := "SELECT $1::text AS a, NULL::int AS b, 'é' AS c", params := [some "x"] },
     .statement { sql := "SELECT 1 / 0" }, .begin .readCommitted, .statement { sql := "SELECT 1 / 0" },
     .commit]
  let lanesScram := replayExact (scramConfig' (← lanesNonce "lanes-scram")) (← recorded "lanes-scram") [who]
  let lanesMd5 := replayExact md5Config (← recorded "lanes-md5") [who]
  let lanesWrong := replayExact { scramConfig' (← lanesNonce "lanes-scram-wrong") with password := some ⟨"wrong"⟩ }
    (← recorded "lanes-scram-wrong") []
  let mkJob (jobId : Nat) (reqId : Runtime.ReqId) : Core.JobOf Unit Unit :=
    { id := jobId, reqId, call := .counted "q"
      startStep := .done .dropped none
      onFail := () }
  let j1 := mkJob 1 10
  let j2 := mkJob 2 20
  let items : Array (Core.TodoOf Unit Unit) :=
    #[.pool (.opened 1), .start j1, .step j1 (.done .dropped none), .start j2,
      .ended j1 .dropped none]
  let filtered := Core.filterTodoForCancel 10 items
  let cancelFilterOk := filtered.size == 2
    && (match filtered[0]? with | some (Core.TodoOf.pool (.opened 1)) => true | _ => false)
    && (match filtered[1]? with | some (Core.TodoOf.start j) => j.reqId == 20 | _ => false)
  -- A dropped attempt is tried again; of a call cancelled meanwhile it is the last.
  let flowCfg : Db.CallFlow.Config := {}
  let again := Db.CallFlow.decide (E := Unit) (A := Unit) flowCfg {} 0 0 .dropped
  let given := Db.CallFlow.decide (E := Unit) (A := Unit) flowCfg { cancelled := true } 0 0 .dropped
  let cancelEndsOk := (again matches .retry ..)
    && (Core.afterCancel false again matches .retry ..)
    && Core.afterCancel true given == .done (.failed .unavailable)
    && Core.afterCancel true (.done (.ok ())) == .done (.ok ())
  -- `Core.cancel` on a core with a call waiting for a connection, one running on a line whose
  -- server gave a cancel key, one on a line that has none, and another request's call.
  let failed ← IO.mkRef (0 : Nat)
  let mkCall (jobId : Nat) (id : Runtime.ReqId) : Core.JobOf (BaseIO Unit) Core.FailFn :=
    { id := jobId, reqId := id, call := .counted "q", startStep := .done .dropped none
      onFail := fun _ => failed.modify (· + 1) }
  let waitingJob := mkCall 101 10
  let keyedJob := mkCall 102 10
  let keylessJob := mkCall 103 10
  let otherJob := mkCall 104 20
  let clientCfg : Client.Config := { host := "127.0.0.1", sslmode := .disable, conn := { user := "u", database := "d" } }
  let place : Runtime.LoopPlace :=
    { index := 0, cores := 1, watch := fun _ => pure true, close := Loop.close
      now_ms := pure 0, wall_ms := pure 0, offloadCancellable := fun _ _ => pure (pure ()) }
  let core ← Core.openOnPlace (← Pool.new clientCfg) {} none none {} 1000 0 place
  let wire (keyed : Bool) : Wire.Line :=
    { socket := 0, peerAddr := ⟨#[127, 0, 0, 1]⟩, peerPort := 9
      target := { host := "127.0.0.1", port := 9, password := none }, want := .any, dialRest := []
      cfg := clientCfg.conn, conn := { backendKey := if keyed then some (1, 2) else none }, since_ms := 0
      opened := true }
  let running (job : Core.JobOf (BaseIO Unit) Core.FailFn) : Core.UseOf (BaseIO Unit) Core.FailFn :=
    .attempt job (fun _ => .done .dropped none) false 1
  core.state.modify fun st =>
    let rstates := (((st.rstates.insert 101 {}).insert 102 {}).insert 103 {}).insert 104 {}
    let clients := st.clients.insert 1 (.attempt waitingJob .commit (fun _ => .done .dropped none) false, 1000)
    let lines := ((st.lines.insert 7 { wire := wire true, use := running keyedJob }).insert 8
      { wire := wire false, use := running keylessJob }).insert 9 { wire := wire true, use := running otherJob }
    { st with rstates, clients, lines }
  core.cancel 10
  let stAfterCancel ← core.state.get
  let sentCancel := !stAfterCancel.cancels.isEmpty
  for (socket, _) in stAfterCancel.cancels.toList do Loop.close socket
  let marked (job : Core.JobOf (BaseIO Unit) Core.FailFn) : Bool :=
    (stAfterCancel.rstates[job.id]?.map (·.cancelled)).getD false
  let retired (id : Nat) : Bool := stAfterCancel.lines[id]?.any (·.cancelled)
  let marks := [waitingJob, keyedJob, keylessJob, otherJob].map marked
  let cancelMarksOk := marks == [true, true, true, false]
  -- Retired exactly when a `CancelRequest` was started for it; never the line with no key, nor
  -- another request's.
  let retires := [7, 8, 9].map retired
  let cancelRetiresOk := retires == [sentCancel, false, false]
  let ctx1 := Core.endedWithJitter core.cfg 0 0 waitingJob .dropped none { st := stAfterCancel }
  for a in ctx1.acts do
    if let .fail f o := a then f o
  let failedOnce ← failed.get
  let endedOnce := failedOnce == 1 && ctx1.st.retries.isEmpty
  let ctx2 := Core.endedWithJitter core.cfg 0 0 otherJob .dropped none { st := ctx1.st }
  for a in ctx2.acts do
    if let .fail f o := a then f o
  let failedTwice ← failed.get
  let cancelEndsCoreOk := endedOnce && failedTwice == 1 && ctx2.st.retries.size == 1
  let twoLines : Std.HashMap Nat (Core.LineOf Tls.Session Unit Unit) :=
    (Std.HashMap.emptyWithCapacity.insert 7 { wire := wire true }).insert 8 { wire := wire true }
  let retireOk := (Core.retire [7] twoLines)[7]?.any (!·.poolable)
    && (Core.retire [7] twoLines)[8]?.any (!·.cancelled)
  let flag (s : Script Reply) : Option Bool :=
    match Core.StepOf.ofScript (D := Unit) (E := Empty) (fun _ => ()) false (.committed <$> s) with
    | .send _ _ mayCommit => some mayCommit
    | _ => none
  -- The flag of a script's second request, the first answered.
  let second (s : Script Reply) : Option Bool :=
    match Core.StepOf.ofScript (D := Unit) (E := Empty) (fun _ => ()) false (.committed <$> s) with
    | .send _ next _ =>
      (match next (.rows { columns := [], rows := [], tag := "" }) with
        | .send _ _ mayCommit => some mayCommit
        | _ => none)
    | _ => none
  let insert : Request := .statement { sql := "INSERT INTO t VALUES (1)" }
  let inTxFailed := second (Script.exec (.begin .serializable) *> Script.exec insert) == some false
    && second (Script.exec (.begin .serializable) *> Script.exec .commit) == some true
    && second (Script.exec .rollback *> Script.exec insert) == some true
  let stopUnknown := flag (Script.statement { sql := "INSERT INTO t VALUES (1)" }) == some true
    && flag (Script.exec .commit) == some true
    && flag (Script.exec (.batch .continueTx [{ sql := "DELETE FROM t" }])) == some true
    && flag (Script.exec (.begin .serializable)) == some false
    && flag (Script.exec .rollback) == some false
  -- Regression tests for CoreMachine fuel boundaries (drainLoop 255/256/260 local draws,
  -- advanceOnLine 63/64/65 local draws) and Core.Config.announced_max bound.
  let rec mkNeedIdChain (n slot : Nat) (inTx : Bool) (tail : Core.StepOf String) : Core.StepOf String :=
    match n with
    | 0 => tail
    | k + 1 => .needId slot (fun _ => mkNeedIdChain k (slot + 1) inTx tail) inTx
  let fuelCfg : Core.Config := {
    client := clientCfg
    policy := { max := 1, waiting_max := 8 }
    flow := {}
    checkout_ms := 1000
    announced_max := 4
    sequence := some { name := "test_seq", block := 512 } }
  let fuelSupply : Lanes.Db.Ids.Supply := ({} : Lanes.Db.Ids.Supply).refill 1 1 512 0
  let runDrainBoundary (n : Nat) : Bool :=
    let step := mkNeedIdChain n 0 false (.done (.committed ()) (some "delivered"))
    let st0 : Core.State Tls.Session String Unit := { supply := fuelSupply }
    let (st1, acts1) := Core.turn fuelCfg st0 (.start 1 .uncounted step () 100)
    let deliv1 := acts1.any fun | .deliver s => s == "delivered" | _ => false
    if deliv1 then st1.pending.isEmpty && st1.rstates.isEmpty
    else
      let wakesNow := Core.wakeAt fuelCfg st1 100 == some 100
      let (st2, acts2) := Core.turn fuelCfg st1 (.tick 100)
      let deliv2 := acts2.any fun | .deliver s => s == "delivered" | _ => false
      !st1.pending.isEmpty && wakesNow && deliv2 && st2.pending.isEmpty && st2.rstates.isEmpty
  let drainFuelOk := runDrainBoundary 254 && runDrainBoundary 255
    && runDrainBoundary 256 && runDrainBoundary 260
  let runAdvanceBoundary (n : Nat) : Bool :=
    let commitStep : Core.StepOf String :=
      .send .commit (fun _ => .done (.committed ()) (some "committed")) true
    let chain := mkNeedIdChain n 0 true commitStep
    let job : Core.JobOf String Unit := {
      id := 1, reqId := 1, call := .uncounted, startStep := chain, onFail := () }
    let w : Wire.Line := wire true
    let line : Core.LineOf Tls.Session String Unit := {
      wire := w, use := .attempt job (fun _ => chain) false 1 }
    let st0 : Core.State Tls.Session String Unit := {
      supply := fuelSupply
      rstates := Std.HashMap.emptyWithCapacity.insert 1 { started_ms := 0 } }
    let (st1, acts1) := Core.turn fuelCfg st0
      (.wireDone 1 line w #[.reply 1 (.rows { columns := [], rows := [], tag := "BEGIN" })] false 0 100)
    let sentCommit := acts1.any fun
      | .runWire 1 line' _ => (line'.use matches .attempt _ _ true _)
      | _ => false
    let noFail := !(acts1.any fun | .fail .. => true | _ => false)
    sentCommit && noFail && st1.pending.isEmpty
  let advanceLine64Ok := runAdvanceBoundary 63 && runAdvanceBoundary 64 && runAdvanceBoundary 65
  let announcedBoundOk : Bool :=
    let w : Wire.Line := wire true
    let line : Core.LineOf Tls.Session String Unit := { wire := w, use := .idle }
    let (pool1, _) := Lanes.Pool.step fuelCfg.policy {} (.checkout 0)
    let (pool2, _) := Lanes.Pool.step fuelCfg.policy pool1 (.opened 2)
    let (pool3, _) := Lanes.Pool.step fuelCfg.policy pool2 (.checkin 2 true)
    let st0 : Core.State Tls.Session String Unit := {
      pool := pool3
      lines := Std.HashMap.emptyWithCapacity.insert 2 line }
    let (_, acts) := Core.turn fuelCfg st0 (.startPrune 100)
    let pruned := acts.any fun
      | .runWire 2 line' _ => (line'.use matches .prune _)
      | _ => false
    let cfgAt := { fuelCfg with announced_max := 4 }
    let cfgPast := { fuelCfg with announced_max := 5 }
    pruned && Live.pruneEvery cfgAt.announced_max > 0
      && Live.pruneExcess cfgAt.announced_max != Live.pruneExcess cfgPast.announced_max
  let cancelIdsReplyOk : Bool :=
    let nextStep : Int64 → Core.StepOf String := fun _ =>
      .send .commit (fun _ => .done (.committed ()) (some "committed")) true
    let job : Core.JobOf String Unit := {
      id := 99, reqId := 42, call := .uncounted, startStep := .needId 0 nextStep false, onFail := () }
    let w : Wire.Line := wire true
    let line : Core.LineOf Tls.Session String Unit := {
      wire := w, use := .ids job 0 nextStep 1 }
    let (pool1, _) := Lanes.Pool.step fuelCfg.policy {} (.checkout 0)
    let (pool2, _) := Lanes.Pool.step fuelCfg.policy pool1 (.opened 1)
    let st0 : Core.State Tls.Session String Unit := {
      pool := pool2
      lines := Std.HashMap.emptyWithCapacity.insert 1 line
      rstates := Std.HashMap.emptyWithCapacity.insert 99 { started_ms := 0 } }
    let (st1, _) := Core.turn fuelCfg st0 (.cancel 42 100)
    let line1 := st1.lines[1]?.getD line
    let st1' := { st1 with lines := st1.lines.erase 1 }
    let seqReply : Reply := .rows { columns := ["nextval"], rows := [[text "100"]], tag := "SELECT 1" }
    let (st2, acts2) := Core.turn fuelCfg st1' (.wireDone 1 line1 w #[.reply 1 seqReply] false 0 105)
    let failedUnavail := acts2.any fun
      | .fail _ (.failed .unavailable) => true
      | _ => false
    let noSubmit := !(acts2.any fun | .runWire .. => true | _ => false)
    let noDeliver := !(acts2.any fun | .deliver .. => true | _ => false)
    failedUnavail && noSubmit && noDeliver
      && st2.rstates.isEmpty && st2.clients.isEmpty && st2.retries.isEmpty
  let cancelPendingCheckoutOk : Bool :=
    -- With 1 idle line in st0.lines, drain fuel is 1*4 + 256 = 260:
    -- 1 (.start) + 258 (.needId) + 1 (.send -> checkout) = 260, leaving .pool (.checkout _) in pending.
    let w : Wire.Line := wire true
    let line : Core.LineOf Tls.Session String Unit := { wire := w, use := .idle }
    let (pool1, _) := Lanes.Pool.step fuelCfg.policy {} (.checkout 0)
    let (pool2, _) := Lanes.Pool.step fuelCfg.policy pool1 (.opened 2)
    let (pool3, _) := Lanes.Pool.step fuelCfg.policy pool2 (.checkin 2 true)
    let st0 : Core.State Tls.Session String Unit := {
      pool := pool3
      lines := Std.HashMap.emptyWithCapacity.insert 2 line
      supply := fuelSupply }
    let sendStep : Core.StepOf String :=
      .send .commit (fun _ => .done (.committed ()) (some "committed")) true
    let step := mkNeedIdChain 259 0 false sendStep
    let (st1, acts1) := Core.turn fuelCfg st0 (.start 77 .uncounted step () 100)
    let checkoutPending := !st1.pending.isEmpty && !st1.clients.isEmpty
      && !(acts1.any fun | .runWire .. => true | _ => false)
    let (st2, acts2) := Core.turn fuelCfg st1 (.cancel 77 105)
    let failedUnavail := acts2.any fun
      | .fail _ (.failed .unavailable) => true
      | _ => false
    let noSubmit := !(acts2.any fun | .runWire .. => true | _ => false)
    let noDeliver := !(acts2.any fun | .deliver .. => true | _ => false)
    let connReturnedIdle := st2.pool.idle.contains 2 && st2.lines.contains 2
    checkoutPending && failedUnavail && noSubmit && noDeliver && connReturnedIdle
      && st2.clients.isEmpty && st2.rstates.isEmpty && st2.retries.isEmpty && st2.pending.isEmpty
  -- Consecutive immediate dial failures at waiting_max must drain iteratively without stack overflow
  let failNow ← IO.mkRef false
  let nowRef ← IO.mkRef (0 : Nat)
  let dialCount ← IO.mkRef (0 : Nat)
  let failedCount ← IO.mkRef (0 : Nat)
  let failNet : Loop.Ops := { Loop.Ops.real with
    connect := fun _ _ => do
      dialCount.modify (· + 1)
      if ← failNow.get then pure Loop.failed else pure 100
    close := fun _ => pure () }
  let failPlace : Runtime.LoopPlace :=
    { index := 0, cores := 1, watch := fun _ => pure true, close := fun _ => pure ()
      now_ms := nowRef.get, wall_ms := pure 0, offloadCancellable := fun _ _ => pure (pure ()) }
  let waiterLimit := 2048
  let failCore ← Core.openOnPlace (← Pool.new clientCfg) { max := 1, waiting_max := waiterLimit }
    none none { attempts_max := 1 } 60000 0 failPlace failNet
    (fun n => pure (.ok (ByteArray.mk (Array.replicate n 0))))
  for i in [0:waiterLimit] do
    failCore.script (E := Empty) i none (Db.Attempt.committed <$> Script.exec .commit) fun o => do
      if o matches .failed _ then failedCount.modify (· + 1)
  let queuedAtLimit := (← failCore.state.get).pool.waiting.length
  failNow.set true
  nowRef.set 20000
  failCore.hooks.tick
  let stAfterCascade ← failCore.state.get
  let finalFailed ← failedCount.get
  let finalDials ← dialCount.get
  let dialCascadeOk := queuedAtLimit == waiterLimit
    && finalFailed == waiterLimit
    && finalDials == waiterLimit
    && stAfterCascade.clients.isEmpty
    && stAfterCascade.pool.waiting.isEmpty
    && stAfterCascade.rstates.isEmpty
  failCore.stop
  -- Regression tests for .cancel and .stop arriving between .needJitter and .retryJitter
  let jitterGapTests : Bool × Bool :=
    let step : Core.StepOf String := .done .conflict none
    let st0 : Core.State Tls.Session String Unit := {}
    let (st1, acts1) := Core.turn fuelCfg st0 (.start 55 .uncounted step () 100)
    let emittedJitter := acts1.findSome? fun
      | .needJitter job attempt => some (job, attempt)
      | _ => none
    match emittedJitter with
    | none => (false, false)
    | some (job, attempt) =>
      -- (a) .cancel arrives between .needJitter and .retryJitter
      let (stC1, _) := Core.turn fuelCfg st1 (.cancel 55 101)
      let (stC2, actsC2) := Core.turn fuelCfg stC1 (.retryJitter job attempt 2 102)
      let failedUnavail := actsC2.any fun
        | .fail _ (.failed .unavailable) => true
        | _ => false
      let cancelGapOk := st1.jittering.contains job.id
        && failedUnavail
        && stC2.retries.isEmpty
        && stC2.rstates.isEmpty
        && stC2.jittering.isEmpty
      -- (b) .stop arrives between .needJitter and .retryJitter
      let (stS1, actsS1) := Core.turn fuelCfg st1 (.stop 101)
      let stopFailedJob := actsS1.any fun
        | .fail _ (.failed .unavailable) => true
        | _ => false
      let (stS2, actsS2) := Core.turn fuelCfg stS1 (.retryJitter job attempt 2 102)
      let stopGapOk := stopFailedJob
        && stS1.pool.closed
        && stS1.rstates.isEmpty
        && stS1.retries.isEmpty
        && stS1.jittering.isEmpty
        && stS2.pool.closed
        && stS2.rstates.isEmpty
        && stS2.retries.isEmpty
        && stS2.jittering.isEmpty
        && actsS2.isEmpty
      (cancelGapOk, stopGapOk)
  return results ++ [
    ("postgres: Core.turn cancel between needJitter and retryJitter fails unavailable with no retries or lingering rstates",
      jitterGapTests.1),
    ("postgres: Core.turn stop between needJitter and retryJitter does not resurrect rstates or retries after shutdown",
      jitterGapTests.2),
    ("postgres: Core.execActions drains consecutive immediate dial failures at waiting_max iteratively without stack overflow",
      dialCascadeOk),
    ("postgres: Core.turn does not dispatch a cancelled pending checkout when an idle connection is available",
      cancelPendingCheckoutOk),
    ("postgres: Core.turn terminates a cancelled job as unavailable on a successful sequence ID reply without submitting",
      cancelIdsReplyOk),
    ("postgres: Core.turn preserves pending work across drainLoop fuel boundaries (254/255/256/260 local draws)",
      drainFuelOk),
    ("postgres: Core.advanceOnLine resumes across 63/64/65 consecutive local freshId draws without dropping",
      advanceLine64Ok),
    ("postgres: Core.Config.announced_max governs startPrune and pruneExcess at and past the bound",
      announcedBoundOk),
    ("postgres: a script's statement outside a transaction, in flight when the client stops, is unknown like a COMMIT",
      stopUnknown),
    ("postgres: a script's statement inside its own transaction, in flight when the client stops, has changed nothing; its COMMIT is unknown",
      inTxFailed),
    ("postgres: an attempt that ends, of a call cancelled meanwhile, is not tried again; one that committed still counts as committed",
      cancelEndsOk),
    ("postgres: Core.cancel marks the calls of its request, waiting and running, and no other's",
      cancelMarksOk),
    (s!"postgres: Core.cancel retires the line a CancelRequest was started for (started: {sentCancel}), and no line it sent none for",
      cancelRetiresOk),
    ("postgres: a cancelled call whose attempt ends is told it failed, once, and is not queued again; another's is",
      cancelEndsCoreOk),
    ("postgres: Core.retire leaves a line unpoolable and the others as they were", retireOk),
    ("postgres: Core.filterTodoForCancel purges queued work for cancelled reqId while keeping pool events and other reqIds",
      cancelFilterOk),
    ("postgres: this client's recorded sessions replayed send exactly the bytes recorded",
      lanesTrust && lanesScram && lanesMd5 && lanesWrong),
    ("postgres: the MD5 answer is libpq's", md5Right),
    ("postgres: the SCRAM answer is libpq's, and the server's signature is verified", scramRight),
    ("postgres: psql's session replayed gives each reply, a failed transaction's COMMIT rolled back",
      trust.contains .opened && trustReplies' == trustReplies
        && errors == ["22012", "22012", "25P02", "42P01"]),
    ("postgres: replayed with SCRAM, the connection opens and reads the reply",
      scramReplay.contains .opened
        && replies scramReplay == [.rows { columns := ["who"], rows := [[text "lanes_scram"]], tag := "SELECT 1" }]),
    ("postgres: replayed with MD5, the connection opens",
      md5Replay.contains .opened
        && replies md5Replay == [.rows { columns := ["who"], rows := [[text "lanes_md5"]], tag := "SELECT 1" }]),
    ("postgres: a cleartext password is sent only when allowed",
      (clearReplay true).contains .opened && !(clearReplay false).contains .opened
        && (clearReplay false).contains (.close .method)),
    ("postgres: a wrong password is refused by the server, and the connection closes",
      !wrongReplay.contains .opened
        && wrongReplay.any fun | .close (.server fields) => fields.any (·.value == "28P01") | _ => false) ]

end LanesTests.Postgres
