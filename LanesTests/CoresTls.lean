/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.CoresLive
import LanesTests.TlsServer

/-!
`Http.Cores.serveDispatch` with `ServerConfig.tls`, with the certificates of `LanesTests/TlsServer.lean`: HTTPS
calls on two cores, several requests on one connection and the server's `close_notify`, a batch
of requests that spans several records, a client that says it closes first, a client in the
clear, one the handshake refuses, `openssl s_client`, `reloadTls`, client sessions started from
certificates read once, and a stop with a connection open. Skipped where there is no `openssl`
command.
-/

namespace LanesTests.CoresTls

open Lanes Lanes.Http Std Std.Async LanesTests.Live LanesTests.TlsServer LanesTests.CoresLive

def serveTls (tls : TlsConfig) : IO Running := do
  Http.serve (App.serveBackend router (LanesTests.CoresLive.backend (← IO.mkRef []) (← IO.Promise.new)))
      { port := 0, cores := 2, tls := some tls }

/-- The answer of the store to `abort`, as `LanesTests.CoresLive.router` gives it. -/
def unknown (answer : Except String Response) : Bool := says answer 504 "unknown\n"

/-- `n` requests for `abort` in one write, the last of which closes. -/
def batch (n : Nat) : ByteArray :=
  (List.range n).foldl (init := .empty) fun b i => b ++ get "/abort" (close := i + 1 == n)

/-- Whether a handshake with the server at `port` over `session` ends, and the request is
answered. -/
def shake (port : UInt16) (session : Tls.Session) : Async Bool := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  let p : Peer := { socket, session }
  try
    for _ in [0:64] do
      let done ← session.handshake
      p.flush
      if done then
        p.send (get "/abort" (close := true))
        return (← p.until fun _ => false).startsWith "HTTP/1.1 504"
      match ← within 5000 (socket.recv? 65536) with
      | some (some bytes) => session.feed bytes
      | _ => break
    return false
  catch _ => return false
  finally socket.close

/-- Client sessions started from certificates read once, after their file is gone. -/
def trusted (dir : System.FilePath) : Async (List (String × Bool)) := do
  let server ← serveTls (tlsOf dir "good")
  let port := server.port
  IO.FS.writeFile (dir / "once.pem") (← IO.FS.readFile (dir / "ca.pem"))
  let read ← Tls.Trusted.load (.file (dir / "once.pem"))
  IO.FS.removeFile (dir / "once.pem")
  let one ← shake port (← Tls.Session.startTrusted read "localhost")
  let two ← shake port (← Tls.Session.startTrusted read "127.0.0.1")
  let other ← shake port (← Tls.Session.startTrusted read "elsewhere.example")
  let chain ← shake port (← Tls.Session.startTrusted read "elsewhere.example" (chainOnly := true))
  let missing ← throws (Tls.Trusted.load (.file (dir / "once.pem")))
  server.stop
  return [
    ("cores tls: sessions started from certificates read once verify the server, after the file "
      ++ "is gone", one && two && missing),
    ("cores tls: such a session refuses a certificate for another name, unless it checks the "
      ++ "chain only", !other && chain) ]

/-- A stop with a TLS connection open: the connection is sent `close_notify` and closed, and the
stop returns. -/
def stopping (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let server ← serveTls (tlsOf dir "good")
  let port := server.port
  let .ok p ← dial port trust | do
    server.stop
    return [("cores tls: a connection open at the stop is sent close_notify and closed", false)]
  try
    p.send (get "/abort")
    let answered := (← p.until (·.endsWith "unknown\n")).startsWith "HTTP/1.1 504"
    let stop ← async server.stop
    let rest ← p.until fun _ => false
    let notified ← p.session.closed
    p.socket.close
    let stopped ← within 10000 (await stop)
    return [
      ("cores tls: a connection open at the stop is sent close_notify and closed, and the stop "
        ++ "returns", answered && rest.isEmpty && notified && stopped.isSome) ]
  catch _ =>
    p.socket.close
    server.stop
    return [
      ("cores tls: a connection open at the stop is sent close_notify and closed, and the stop "
        ++ "returns", false) ]

def requests (dir : System.FilePath) (trust : Tls.Trust) : Async (List (String × Bool)) := do
  let server ← serveTls (tlsOf dir "good")
  let port := server.port
  let byName ← call port trust "/abort"
  let byAddress ← call port trust "/abort" (host := "127.0.0.1")
  let kept ← try match ← dial port trust with
    | .ok p => do
      p.send (get "/abort")
      let one ← p.until (·.endsWith "unknown\n")
      p.send (get "/abort" (close := true))
      let two ← p.until fun _ => false
      let notified ← p.session.closed
      let alpn ← p.session.alpn
      p.socket.close
      pure (one.startsWith "HTTP/1.1 504" && two.startsWith "HTTP/1.1 504" && notified
        && alpn == "http/1.1".toUTF8)
    | .error _ => pure false
    catch _ => pure false
  let many ← try match ← dial port trust with
    | .ok p => do
      p.send (batch 600)
      let got ← p.until fun _ => false
      p.socket.close
      pure (count got "HTTP/1.1 504" == 600)
    | .error _ => pure false
    catch _ => pure false
  let first ← try match ← dial port trust with
    | .ok p => do
      p.send (get "/abort")
      let answered := (← p.until (·.endsWith "unknown\n")).startsWith "HTTP/1.1 504"
      p.session.shutdown
      p.flush
      let rest ← p.until fun _ => false
      let notified ← p.session.closed
      p.socket.close
      pure (answered && rest.isEmpty && notified)
    | .error _ => pure false
    catch _ => pure false
  let h2 ← match ← dial port trust (alpn := ["h2"]) with
    | .ok p => do p.socket.close; pure false
    | .error e => pure ((e.splitOn "no application protocol").length > 1)
  let (clear, clearEnded) ← plain port (get "/abort")
  let modern ← sClient dir port #["-alpn", "http/1.1"]
  let after ← call port trust "/abort"
  server.stop
  return [
    ("cores tls: an HTTPS request on loops is answered, to the name and to the address",
      unknown byName && unknown byAddress),
    ("cores tls: several requests on one connection are answered, ALPN chose http/1.1, and the \
      server says it closes (close_notify) before it closes", kept),
    ("cores tls: 600 requests in one write, which spans several records, are all answered", many),
    ("cores tls: a client that says it closes is answered with the server's close_notify", first),
    ("cores tls: a client that offers only h2 gets the alert no_application_protocol",
      h2),
    ("cores tls: a request in the clear gets no HTTP answer, and the connection is closed",
      clearEnded && !(text clear).startsWith "HTTP"),
    ("cores tls: openssl s_client is answered over TLS 1.3, the chain verified",
      count modern "HTTP/1.1 404" == 1 && count modern "TLSv1.3" > 0
        && count modern "Verify return code: 0 (ok)" > 0),
    ("cores tls: after them it still serves", unknown after) ]

/-- `reloadTls` on loops: connections accepted after it present the new identity, and a reload
that fails throws and changes nothing. -/
def reload (dir : System.FilePath) (trust next : Tls.Trust) : Async (List (String × Bool)) := do
  IO.FS.writeFile (dir / "loop.pem") (← IO.FS.readFile (dir / "good.pem"))
  IO.FS.writeFile (dir / "loop.key") (← IO.FS.readFile (dir / "good.key"))
  let server ← serveTls (tlsOf dir "loop")
  let port := server.port
  let before ← call port next "/abort"
  IO.FS.writeFile (dir / "loop.pem") (← IO.FS.readFile (dir / "next.pem"))
  IO.FS.writeFile (dir / "loop.key") (← IO.FS.readFile (dir / "next.key"))
  server.reloadTls
  let after ← call port next "/abort"
  let oldName ← call port trust "/abort"
  IO.FS.writeFile (dir / "loop.key") "not a key\n"
  let failed ← throws server.reloadTls
  let still ← call port next "/abort"
  server.stop
  return [
    ("cores tls: after reloadTls new connections present the new certificate, and not the old",
      before matches .error _ && unknown after && oldName matches .error _),
    ("cores tls: a reload that fails throws and leaves the certificate as it was",
      failed && unknown still) ]

def offline : Async (List (String × Bool)) := do
  let dir ← LanesTests.Live.scratch "cores-tls"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ca.cnf") config
    LanesTests.Tls.authority dir "ca"
    LanesTests.Tls.authority dir "ca2"
    LanesTests.Tls.leaf dir "good" "ca" "DNS:localhost,IP:127.0.0.1"
    LanesTests.Tls.leaf dir "next" "ca2" "DNS:localhost,IP:127.0.0.1"
    let trust := Tls.Trust.file (dir / "ca.pem")
    return (← requests dir trust) ++ (← reload dir trust (.file (dir / "ca2.pem")))
      ++ (← trusted dir) ++ (← stopping dir trust)
  finally
    IO.FS.removeDirAll dir

def live : Async (List (String × Bool)) := do
  unless ← LanesTests.Tls.hasOpenssl do
    return ← Lanes.Testing.skip "cores tls" .openssl
  offline

end LanesTests.CoresTls
