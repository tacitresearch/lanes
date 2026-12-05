/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Http.WebSocketSession
import LanesTests.Live
import LanesTests.Tls
import LanesTests.WebSocket

/-!
The HTTP server with `ServerConfig.tls`, with certificates made for the test by `openssl`: an
authority, a certificate from it for `localhost` and `127.0.0.1`, one for another name, one that
has expired, and a second authority with a certificate of its own, for reloads. The server is
called by the HTTPS client, by a TLS client written here over `Tls.Session` (several requests on
one connection, ALPN, a WebSocket), by `openssl s_client`, and in the clear. A child process
(`LanesTests/StopChildMain.lean`) is reloaded by SIGHUP and stopped by SIGTERM over TLS. Skipped where
there is no `openssl` command.
-/

namespace LanesTests.TlsServer

open Lanes Lanes.Http Std Std.Async LanesTests.Live

/-- `LanesTests.Tls.config`, with an authority that signs for any dates (`openssl ca`). -/
def config : String :=
  LanesTests.Tls.config ++ "[old]\ndatabase = index.txt\nnew_certs_dir = .\nserial = serial\n\
  default_md = sha256\npolicy = any\n[any]\ncommonName = supplied\n"

/-- A certificate `name.pem` for `localhost` from `ca` that expired in 2020. -/
def expired (dir : System.FilePath) (name : String) : IO Unit := do
  LanesTests.Tls.key dir name
  IO.FS.writeFile (dir / "index.txt") ""
  IO.FS.writeFile (dir / "serial") "01\n"
  IO.FS.writeFile (dir / s!"{name}.ext") "subjectAltName=DNS:localhost\nextendedKeyUsage=serverAuth\n"
  LanesTests.Tls.run dir #["req", "-new", "-key", s!"{name}.key", "-subj", s!"/CN={name}", "-out",
    s!"{name}.csr", "-config", "ca.cnf"]
  LanesTests.Tls.run dir #["ca", "-batch", "-config", "ca.cnf", "-name", "old", "-cert", "ca.pem",
    "-keyfile", "ca.key", "-in", s!"{name}.csr", "-out", s!"{name}.pem", "-startdate",
    "20200101000000Z", "-enddate", "20200102000000Z", "-extfile", s!"{name}.ext", "-notext"]

def tlsOf (dir : System.FilePath) (cert : String) (key : String := cert) : TlsConfig :=
  { cert := dir / s!"{cert}.pem", key := dir / s!"{key}.key" }

/-! ### A client over `Tls.Session` -/

structure Peer where
  socket : TCP.Socket.Client
  session : Tls.Session

def Peer.flush (p : Peer) : Async Unit := do
  let out ← p.session.take
  unless out.isEmpty do p.socket.send out

/-- A TLS connection to `port`, as a client of `host` that trusts `trust` and offers `alpn`; the
reason if the handshake fails. -/
def dial (port : UInt16) (trust : Tls.Trust) (alpn : List String := ["http/1.1"])
    (host : String := "localhost") : Async (Except String Peer) := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  try
    let p : Peer := { socket, session := ← Tls.Session.start trust host alpn }
    for _ in [0:64] do
      let done ← p.session.handshake
      p.flush
      if done then return .ok p
      match ← within 5000 (socket.recv? 65536) with
      | some (some bytes) => p.session.feed bytes
      | _ => break
    socket.close
    return .error "the server sent nothing more"
  catch e =>
    socket.close
    return .error (toString e)

def Peer.send (p : Peer) (bytes : ByteArray) : Async Unit := do
  p.session.write bytes
  p.flush

/-- What the server sent next, decrypted; `none` once it has closed, or after five seconds of
nothing. -/
def Peer.recv (p : Peer) : Async (Option ByteArray) := do
  for _ in [0:4096] do
    let got ← p.session.readAll
    p.flush
    unless got.isEmpty do return some got
    if ← p.session.closed then return none
    match ← within 5000 (p.socket.recv? 65536) with
    | some (some bytes) => p.session.feed bytes
    | _ => return none
  return none

def text (b : ByteArray) : String := (String.fromUTF8? b).getD ""

def count (s part : String) : Nat := (s.splitOn part).length - 1

/-- What the server sends until `enough` holds of it, or it sends nothing more. -/
def Peer.until (p : Peer) (enough : String → Bool) : Async String := do
  let mut got := ""
  for _ in [0:256] do
    if enough got then break
    match ← p.recv with
    | some bytes => got := got ++ text bytes
    | none => break
  return got

def get (path : String) (close : Bool := false) : ByteArray :=
  s!"GET {path} HTTP/1.1\r\nHost: localhost\r\n{if close then "Connection: close\r\n" else ""}\r\n".toUTF8

/-- An HTTPS call through `Http.Client`. -/
def call (port : UInt16) (trust : Tls.Trust) (path : String := "/") (host := "localhost") :
    Async (Except String Response) :=
  Client.exchangeExplained
    { host, port, scheme := .https, request := { method := .get, path := (path.splitOn "/").filter (· != "") } }
    { timeout_ms := 5000, trust }

def says (answer : Except String Response) (status : Nat) (body : String) : Bool :=
  match answer with
  | .ok r => r.status == status && text r.body == body
  | .error _ => false

def refusedFor (answer : Except String Response) (why : String) : Bool :=
  match answer with
  | .ok _ => false
  | .error e => (e.splitOn why).length > 1

/-- In the clear: what the server sends to `bytes` until it closes, and whether it closed
within five seconds. -/
def plain (port : UInt16) (bytes : ByteArray) : Async (ByteArray × Bool) := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  unless bytes.isEmpty do socket.send bytes
  let mut got := ByteArray.empty
  let mut ended := false
  for _ in [0:64] do
    match ← within 5000 (socket.recv? 65536) with
    | some (some more) => got := got ++ more
    | some none => ended := true; break
    | none => break
  socket.close
  return (got, ended)

/-- `openssl s_client` with `args`, sending a request that closes: what it printed. -/
def sClient (dir : System.FilePath) (port : UInt16) (args : Array String) : Async String := do
  let child ← IO.Process.spawn {
    cmd := "openssl", cwd := dir, stdin := .piped, stdout := .piped, stderr := .null
    args := #["s_client", "-connect", s!"127.0.0.1:{port}", "-servername", "localhost",
      "-CAfile", "ca.pem", "-verify_return_error", "-ign_eof"] ++ args }
  let (stdin, child) ← child.takeStdin
  stdin.putStr (text (get "/" (close := true)))
  stdin.flush
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let printed ← within 10000 (await out)
  if printed.isNone then child.kill
  discard <| exitWithin child 10000
  return match printed with
    | some (.ok s) => s
    | _ => ""

/-- A server of one connection over `Tls.Session`, which answers `reply` to what it reads and
resolves `told` with whether the client said it closes (`close_notify`) before its socket ended. -/
def oneShot (dir : System.FilePath) (reply : ByteArray) (told : IO.Promise Bool) :
    Async UInt16 := do
  let identity ← Tls.Identity.load (dir / "good.pem") (dir / "good.key")
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 8
  let port := (← server.getSockName).port
  background do
    try
      let client ← server.accept
      let s ← Tls.Session.accept identity
      let mut answered := false
      let mut closed := false
      for _ in [0:256] do
        let got ← s.readAll
        if !got.isEmpty && !answered then
          s.write reply
          answered := true
        let out ← s.take
        unless out.isEmpty do client.send out
        if ← s.closed then
          closed := true
          break
        match ← within 5000 (client.recv? 65536) with
        | some (some bytes) => s.feed bytes
        | _ => break
      told.resolve closed
      client.close
    catch _ => told.resolve false
    server.close
  return port

/-- The client says it closes once its answer is whole, before it closes the socket. -/
def closeNotify (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let told ← IO.Promise.new
  let port ← oneShot dir "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8 told
  let answer ← call port trust
  let closed ← within 5000 (await told)
  return [("tls client: an answer read whole is followed by the client's close_notify",
    says answer 200 "ok" && closed == some true)]

/-! ### The tests -/

def echoServer (tls : TlsConfig) (idle_ms : Nat := 10000) : Async Running :=
  Http.serve (.respond fun r => if r.path == ["bad"] then .text "bad" 400 else .text "ok")
      { port := 0, tls := some tls, idle_ms, maxBodyBytes := 16 }

/-- Requests, keep-alive, ALPN, the limits and the gate, and what is not TLS. -/
def requests (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let server ← echoServer (tlsOf dir "good") (idle_ms := 500)
  let port := server.port
  let byName ← call port trust
  let byAddress ← call port trust (host := "127.0.0.1")
  let refused ← call port trust "/bad"
  let kept ← match ← dial port trust with
    | .ok p => do
      p.send (get "/a")
      let one ← p.until fun s => count s "HTTP/1.1 200" == 1 && s.endsWith "ok"
      p.send (get "/b")
      let two ← p.until fun s => count s "HTTP/1.1 200" == 1 && s.endsWith "ok"
      p.send (get "/c" (close := true))
      let three ← p.until fun _ => false
      let notified ← p.session.closed
      let alpn ← p.session.alpn
      p.socket.close
      pure (some (one, two, three, notified, alpn))
    | .error _ => pure none
  let large ← match ← dial port trust with
    | .ok p => do
      p.send "POST / HTTP/1.1\r\nHost: localhost\r\nContent-Length: 17\r\n\r\n12345678901234567".toUTF8
      let got ← p.until (·.startsWith "HTTP/1.1 413")
      p.socket.close
      pure got
    | .error e => pure e
  let quiet ← match ← dial port trust with
    | .ok p => do
      let start ← IO.monoMsNow
      let ended := (← p.until fun _ => false).isEmpty
      pure (ended && (← IO.monoMsNow) - start < 4000)
    | .error _ => pure false
  let noAlpn ← match ← dial port trust (alpn := []) with
    | .ok p => do
      p.send (get "/" (close := true))
      let got ← p.until fun _ => false
      pure ((← p.session.alpn).isEmpty && got.startsWith "HTTP/1.1 200")
    | .error _ => pure false
  let h2 ← dial port trust (alpn := ["h2"])
  let zeroRead ← match ← dial port trust with
    | .ok p => do
      let z0 ← try some <$> p.session.read 0 catch _ => pure none
      p.send (get "/" (close := true))
      let got ← p.until fun _ => false
      let z1 ← try some <$> p.session.read 0 catch _ => pure none
      p.socket.close
      pure (z0 == some .empty && z1 == some .empty && got.startsWith "HTTP/1.1 200")
    | .error _ => pure false
  let (clear, clearEnded) ← plain port (get "/")
  let (_, silentEnded) ← plain port .empty
  let after ← call port trust
  server.stop
  let kept := kept.any fun (one, two, three, notified, alpn) =>
    one.startsWith "HTTP/1.1 200" && two.startsWith "HTTP/1.1 200"
      && three.startsWith "HTTP/1.1 200" && notified && alpn == "http/1.1".toUTF8
  return [
    ("tls server: an HTTPS request is answered, to the name and to the address",
      says byName 200 "ok" && says byAddress 200 "ok"),
    ("tls server: the gate refuses over TLS what it refuses in the clear", says refused 400 "bad"),
    ("tls server: several requests on one connection are answered, ALPN chose http/1.1, and the \
      server says it closes (close_notify)", kept),
    ("tls server: a body over the limit is answered 413", large.startsWith "HTTP/1.1 413"),
    ("tls server: a connection quiet after its handshake is closed at idle_ms", quiet),
    ("tls server: a client that offers no ALPN is served", noAlpn),
    ("tls server: a client that offers only h2 is refused with no_application_protocol",
      match h2 with
      | .ok _ => false
      | .error e => (e.splitOn "no application protocol").length > 1),
    ("tls server: Tls.Session.read with max = 0 returns empty bytes without failing", zeroRead),
    ("tls server: a request in the clear gets no HTTP answer, and the connection is closed",
      clearEnded && !(text clear).startsWith "HTTP"),
    ("tls server: a connection that sends nothing is closed at idle_ms", silentEnded),
    ("tls server: after them it still serves", says after 200 "ok") ]

/-- `openssl s_client` with `args`, trying TLS 1.2 client-initiated renegotiation (`R`). -/
def sClientReneg (dir : System.FilePath) (port : UInt16) : Async (String × String) := do
  let child ← IO.Process.spawn {
    cmd := "openssl", cwd := dir, stdin := .piped, stdout := .piped, stderr := .piped
    args := #["s_client", "-connect", s!"127.0.0.1:{port}", "-servername", "localhost",
      "-CAfile", "ca.pem", "-verify_return_error", "-tls1_2"] }
  let (stdin, child) ← child.takeStdin
  stdin.putStr "R\n"
  stdin.flush
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let err ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let printed ← within 5000 (await out)
  let errText ← within 5000 (await err)
  if printed.isNone then child.kill
  discard <| exitWithin child 5000
  let sOut := match printed with | some (.ok s) => s | _ => ""
  let sErr := match errText with | some (.ok s) => s | _ => ""
  return (sOut, sErr)

/-- `openssl s_client`: TLS 1.3 and 1.2 with ALPN; an old protocol, a weak suite, and renegotiation refused. -/
def openssl (dir : System.FilePath) : Async (List (String × Bool)) := do
  let server ← echoServer (tlsOf dir "good")
  let port := server.port
  let modern ← sClient dir port #["-alpn", "http/1.1"]
  let twelve ← sClient dir port #["-tls1_2"]
  let weak ← sClient dir port #["-tls1_2", "-cipher", "ECDHE-ECDSA-AES128-SHA"]
  let old ← sClient dir port #["-tls1_1", "-cipher", "DEFAULT@SECLEVEL=0"]
  let (renegOut, renegErr) ← sClientReneg dir port
  server.stop
  let answered := fun (s : String) => count s "HTTP/1.1 200" == 1
  let renegRefused := count (renegOut ++ renegErr) "no renegotiation" > 0
    || count (renegOut ++ renegErr) "RENEGOTIATING" > 0 && count (renegOut ++ renegErr) "alert" > 0
  return [
    ("tls server: openssl s_client is answered over TLS 1.3, with ALPN http/1.1 and the chain verified",
      answered modern && count modern "ALPN protocol: http/1.1" == 1
        && count modern "TLSv1.3" > 0 && count modern "Verify return code: 0 (ok)" > 0),
    ("tls server: openssl s_client is answered over TLS 1.2, with an ECDHE suite",
      answered twelve && count twelve "ECDHE" > 0),
    ("tls server: a TLS 1.2 suite without AEAD is refused", !answered weak),
    ("tls server: TLS 1.1 is refused", !answered old),
    ("tls server: TLS 1.2 client-initiated renegotiation is refused", renegRefused) ]

/-- The client refuses a certificate that has expired or is for another name; the server refuses
to start with a key that is not the certificate's, one encrypted, or a file missing. -/
def refusals (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let old ← echoServer (tlsOf dir "expired")
  let other ← echoServer (tlsOf dir "elsewhere")
  let expiredAnswer ← call old.port trust
  let elsewhere ← call other.port trust
  old.stop
  other.stop
  let mismatched ← throws (echoServer (tlsOf dir "good" "elsewhere"))
  let locked ← throws (echoServer (tlsOf dir "good" "locked"))
  let missing ← throws (echoServer (tlsOf dir "none"))
  return [
    ("tls server: a client refuses a certificate that has expired",
      refusedFor expiredAnswer "expired"),
    ("tls server: a client refuses a certificate for another name", elsewhere matches .error _),
    ("tls server: the server does not start with a key that is not the certificate's, one \
      encrypted, or a file that is not there", mismatched && locked && missing) ]

/-- `reloadTls`: connections accepted after it present the new identity, one open keeps its own,
and a reload that fails changes nothing. -/
def reload (dir : System.FilePath) (trust next : Tls.Trust) : Async (List (String × Bool)) := do
  IO.FS.writeFile (dir / "live.pem") (← IO.FS.readFile (dir / "good.pem"))
  IO.FS.writeFile (dir / "live.key") (← IO.FS.readFile (dir / "good.key"))
  let server ← echoServer (tlsOf dir "live")
  let port := server.port
  let before ← call port next
  let opened ← dial port trust
  IO.FS.writeFile (dir / "live.pem") (← IO.FS.readFile (dir / "next.pem"))
  IO.FS.writeFile (dir / "live.key") (← IO.FS.readFile (dir / "next.key"))
  server.reloadTls
  let after ← call port next
  let oldName ← call port trust
  let kept ← match opened with
    | .ok p => do
      p.send (get "/" (close := true))
      pure ((← p.until fun _ => false).startsWith "HTTP/1.1 200")
    | .error _ => pure false
  IO.FS.writeFile (dir / "live.key") "not a key\n"
  let failed ← throws server.reloadTls
  let still ← call port next
  server.stop
  return [
    ("tls server: after reloadTls new connections present the new certificate, and not the old",
      before matches .error _ && says after 200 "ok" && oldName matches .error _),
    ("tls server: a connection open before reloadTls keeps its certificate and is answered", kept),
    ("tls server: a reload that fails throws and leaves the certificate as it was",
      failed && says still 200 "ok") ]

/-- A WebSocket over TLS: the handshake, a text echoed to its sender, and a close at `stop`. -/
def webSocket (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let server ← Http.serve (.websocket (LanesTests.WebSocket.roomHandler LanesTests.WebSocket.wsConfig))
      { port := 0, tls := some (tlsOf dir "good") }
  let port := server.port
  let .ok p ← dial port trust | do
    server.stop
    return [("tls server: a WebSocket over TLS opens", false)]
  p.send (LanesTests.WebSocket.handshake (path := "/chat?greet=1")).toUTF8
  let buffer ← IO.mkRef ByteArray.empty
  let mut head := ""
  for _ in [0:64] do
    let got ← buffer.get
    if let some stop := LanesTests.WebSocket.headEnd? got then
      head := text (got.extract 0 (stop + 4))
      buffer.set (got.extract (stop + 4) got.size)
      break
    match ← p.recv with
    | some bytes => buffer.modify (· ++ bytes)
    | none => break
  let frame : Async (Option WebSocket.Frame) := do
    for _ in [0:256] do
      match WebSocket.decode { maxPayload := 1 <<< 24 } (← buffer.get) (some false) with
      | .frame f n =>
        buffer.modify fun b => b.extract n b.size
        return some f
      | .fail _ => return none
      | .more =>
        match ← p.recv with
        | some bytes => buffer.modify (· ++ bytes)
        | none => return none
    return none
  let here ← frame
  p.send (LanesTests.WebSocket.masked .text "over tls".toUTF8)
  let echoed ← frame
  let stopping ← async server.stop
  let closed ← frame
  let ended ← within 5000 do
    await stopping
    p.recv
  p.socket.close
  return [
    ("tls server: a WebSocket over TLS opens with 101, and a text is echoed to its sender",
      head.startsWith "HTTP/1.1 101" && here.any (LanesTests.WebSocket.isText "here")
        && echoed.any (LanesTests.WebSocket.isText "over tls")),
    ("tls server: a WebSocket over TLS is closed when the server stops",
      closed.any (·.opcode == .close)),
    ("tls server: a WebSocket over TLS whose peer does not answer its close is ended at \
      close_ms, and stop returns", ended matches some none) ]

/-- Whether readiness over TLS answers `want` within ten seconds. -/
def readiness (port : UInt16) (trust : Tls.Trust) (want : Nat) : Async Bool :=
  waitFor 10000 do
    match ← call port trust "/readyz" with
    | .ok r => return r.status == want
    | .error _ => return false

/-- A child with TLS: reloaded by SIGHUP, then stopped by SIGTERM while a request is in flight,
which is answered during the drain. -/
def child (dir : System.FilePath) (trust next : Tls.Trust) : Async (List (String × Bool)) := do
  IO.FS.writeFile (dir / "child.pem") (← IO.FS.readFile (dir / "good.pem"))
  IO.FS.writeFile (dir / "child.key") (← IO.FS.readFile (dir / "good.key"))
  let some (child, port) ←
      spawnChild #["30000", (dir / "child.pem").toString, (dir / "child.key").toString] |
    return [("tls server: the child with TLS starts", false)]
  let ready ← readiness port trust 200
  unless ready do
    child.kill
    return [("tls server: the child with TLS answers readiness over TLS", false)]
  let before ← call port next "/readyz"
  IO.FS.writeFile (dir / "child.pem") (← IO.FS.readFile (dir / "next.pem"))
  IO.FS.writeFile (dir / "child.key") (← IO.FS.readFile (dir / "next.key"))
  discard <| IO.Process.output { cmd := "kill", args := #["-HUP", toString child.pid] }
  let reloaded ← readiness port next 200
  let request ← async (call port next "/work")
  let started := (← lineWithin child.stdout 10000) == "working"
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", toString child.pid] }
  let draining ← readiness port next 503
  let (stdin, child) ← child.takeStdin
  try
    stdin.putStrLn "done"
    stdin.flush
  catch _ => pure ()
  let response ← within 10000 (await request)
  let code ← exitWithin child 10000
  return [
    ("tls server: on SIGHUP the certificate and key are read again",
      ready && before matches .error _ && reloaded),
    ("tls server: on SIGTERM readiness answers 503 over TLS while a request in flight is \
      answered, and the process exits 0",
      started && draining && response.any (says · 200 "done\n") && code == some 0) ]

def offline : Async (List (String × Bool)) := do
  let dir ← scratch "tls-server"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ca.cnf") config
    LanesTests.Tls.authority dir "ca"
    LanesTests.Tls.authority dir "ca2"
    LanesTests.Tls.leaf dir "good" "ca" "DNS:localhost,IP:127.0.0.1"
    LanesTests.Tls.leaf dir "elsewhere" "ca" "DNS:elsewhere.example"
    LanesTests.Tls.leaf dir "next" "ca2" "DNS:localhost,IP:127.0.0.1"
    expired dir "expired"
    LanesTests.Tls.run dir #["ec", "-in", "good.key", "-aes256", "-passout", "pass:secret", "-out",
      "locked.key"]
    let trust := Tls.Trust.file (dir / "ca.pem")
    let next := Tls.Trust.file (dir / "ca2.pem")
    -- A server that does not speak TLS at all would make every wait below run to its end.
    let probe ← echoServer (tlsOf dir "good")
    let spoken ← call probe.port trust
    probe.stop
    unless says spoken 200 "ok" do
      return [("tls server: an HTTPS request is answered, to the name and to the address", false)]
    return (← requests dir trust) ++ (← openssl dir) ++ (← refusals dir trust)
      ++ (← reload dir trust next) ++ (← webSocket dir trust) ++ (← child dir trust next) ++ (← closeNotify dir trust)
  finally
    IO.FS.removeDirAll dir

def live : Async (List (String × Bool)) := do
  unless ← LanesTests.Tls.hasOpenssl do
    return ← Lanes.Testing.skip "tls server" .openssl
  offline

end LanesTests.TlsServer
