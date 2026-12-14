/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.Live

/-!
The HTTPS client against `openssl s_server`, with certificates made for the test by `openssl`: a
certificate authority of its own, which the client is told to trust, a certificate from it for
`localhost` and `127.0.0.1`, another from it for a name that is not the server's, and one from a
second authority the client does not trust. Each refusal is a test of `native/tls.c`: verifying
the chain, the name and the address, and sending the name (SNI). The test is skipped where there
is no `openssl` command. A second reference, Go's `crypto/tls` (`oracles/go/tls/main.go`), serves
certificates that are good, expired, for another name, self-signed and from an authority not
trusted, and says which it takes; the client must take the same, and the comparison is skipped
where there is no `go` command. Against a public server it runs only when the network reaches
one.
-/

namespace LanesTests.Tls

open Lanes Lanes.Http Std Std.Async

def run (dir : System.FilePath) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd := "openssl", args, cwd := dir }
  unless out.exitCode == 0 do throw (.userError s!"openssl {args}: {out.stderr}")

def config : String :=
  "[req]\ndistinguished_name = dn\n[dn]\n[ca]\nbasicConstraints = critical,CA:TRUE\n\
  keyUsage = critical,keyCertSign,cRLSign\n"

def key (dir : System.FilePath) (name : String) : IO Unit :=
  run dir #["ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", s!"{name}.key"]

/-- An authority `name.pem`, its key `name.key`. -/
def authority (dir : System.FilePath) (name : String) : IO Unit := do
  key dir name
  run dir #["req", "-x509", "-new", "-key", s!"{name}.key", "-out", s!"{name}.pem", "-days", "2",
    "-subj", s!"/CN=Lanes test {name}", "-config", "ca.cnf", "-extensions", "ca"]

/-- A server's certificate `name.pem` for the names in `san`, from `issuer`. -/
def leaf (dir : System.FilePath) (name issuer san : String) : IO Unit := do
  key dir name
  IO.FS.writeFile (dir / s!"{name}.ext") s!"subjectAltName={san}\nextendedKeyUsage=serverAuth\n"
  run dir #["req", "-new", "-key", s!"{name}.key", "-subj", s!"/CN={name}", "-out",
    s!"{name}.csr", "-config", "ca.cnf"]
  run dir #["x509", "-req", "-in", s!"{name}.csr", "-CA", s!"{issuer}.pem", "-CAkey",
    s!"{issuer}.key", "-set_serial", "2", "-days", "2", "-extfile", s!"{name}.ext", "-out",
    s!"{name}.pem"]

def freePort : IO UInt16 := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  let port := (← server.getSockName).port
  server.close
  return port

/-- Whether something listens on `port` within five seconds. -/
def listening (port : UInt16) : Async Bool :=
  LanesTests.Live.waitFor 5000 (every_ms := 50) do
    let socket ← TCP.Socket.Client.mk
    let up ← try socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩); pure true catch _ => pure false
    socket.close
    return up

/-- `openssl s_server` serving the files of `dir`, with the certificate `cert`; to a client that
names `localhost` in SNI, with `sni` instead when it is given. It listens on a port the system
chose, which it prints (`ACCEPT 127.0.0.1:<port>`, after a line or two of its own): no other
process can take the port between its choice and the server's start. -/
def server (dir : System.FilePath) (cert : String) (sni : Option String := none) :
    Async (IO.Process.Child ⟨.null, .piped, .null⟩ × UInt16) := do
  let named := match sni with
    | some other => #["-servername", "localhost", "-cert2", s!"{other}.pem", "-key2", s!"{other}.key"]
    | none => #[]
  let args := #["s_server", "-accept", "127.0.0.1:0", "-cert", s!"{cert}.pem", "-key",
    s!"{cert}.key", "-WWW"] ++ named
  let child ← IO.Process.spawn
    { cmd := "openssl", args, cwd := dir, stdin := .null, stdout := .piped, stderr := .null }
  let mut accepted := none
  for _ in [0:5] do
    let line ← LanesTests.Live.lineWithin child.stdout 10000
    accepted := (line.dropPrefix? "ACCEPT 127.0.0.1:").bind (·.toString.toNat?)
    if accepted.isSome then break
  let some port := accepted | child.kill; throw (.userError "openssl s_server did not start")
  -- What it prints after is read and dropped, so that it never waits on a full pipe.
  discard <| IO.asTask (prio := .dedicated) child.stdout.readToEnd
  return (child, port.toUInt16)

/-- Where each complete TLS record from `start` on ends: a record is a header of five bytes, the
last two its length, and that many bytes. -/
def recordEnds (bytes : ByteArray) : (fuel start : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, start =>
    if start + 5 ≤ bytes.size then
      let next := start + 5 + bytes[start + 3]!.toNat * 256 + bytes[start + 4]!.toNat
      if next ≤ bytes.size then next :: recordEnds bytes fuel next else []
    else []

/-- In front of `upstream`: what the client sends is passed on, and what the server sends record
by record, except that a last record of 24 bytes, the size of TLS 1.3's `close_notify`, is held
back until another follows. When the server's side ends, or sends nothing more for 300 ms (it
waits for the client to close), the connection is closed after the record held back, which is
dropped if `cut`: the end an attacker who cuts the connection makes. -/
def relay (upstream : UInt16) (cut : Bool) : Async (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 16
  let port := (← server.getSockName).port
  background do
    try
      repeat
        let client ← server.accept
        background do
          let up ← TCP.Socket.Client.mk
          try
            up.connect (.v4 ⟨.ofParts 127 0 0 1, upstream⟩)
            background do
              try
                repeat
                  let some bytes ← client.recv? 65536 | break
                  up.send bytes
              catch _ => pure ()
            let mut held := ByteArray.empty
            repeat
              let arrived := try up.recv? 65536 catch _ => pure none
              let quiet := (fun _ => none) <$> Async.sleep 300
              let some bytes ← if held.isEmpty then arrived else Async.race arrived quiet | break
              held := held ++ bytes
              let ends := 0 :: recordEnds held held.size 0
              let upTo := match ends.reverse with
                | last :: before :: _ => if last - before == 24 then before else last
                | _ => 0
              if 0 < upTo then client.send (held.extract 0 upTo)
              held := held.extract upTo held.size
            unless cut || held.isEmpty do client.send held
          catch _ => pure ()
          up.close
          client.close
    catch _ => pure ()
  return (server, port)

def fetch (host : String) (port : UInt16) (trust : Tls.Trust) :
    Async (Except Client.Failure Response) :=
  Client.exchange { host, port, scheme := .https, request := { method := .get, path := ["hello"] } }
    { timeout_ms := 5000, trust }

def says (answer : Except Client.Failure Response) (text : String) : Bool :=
  answer.toOption.any fun r => r.status == 200 && String.fromUTF8? r.body == some text

def refused (answer : Except Client.Failure Response) : Bool :=
  answer matches .error (.tls _)

def offline : Async (List (String × Bool)) := do
  let dir ← LanesTests.Live.scratch "tls"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "ca.cnf") config
  IO.FS.writeFile (dir / "hello") "hello over tls\n"
  authority dir "ca"
  authority dir "rogue"
  leaf dir "good" "ca" "DNS:localhost,IP:127.0.0.1"
  leaf dir "elsewhere" "ca" "DNS:elsewhere.example"
  leaf dir "forged" "rogue" "DNS:localhost,IP:127.0.0.1"
  let trust := Tls.Trust.file (dir / "ca.pem")
  let children ← IO.mkRef ([] : List (IO.Process.Child ⟨.null, .piped, .null⟩))
  let start (cert : String) (sni : Option String := none) : Async UInt16 := do
    let (child, port) ← server dir cert sni
    children.modify (child :: ·)
    return port
  let relays ← IO.mkRef ([] : List TCP.Socket.Server)
  let startRelay (upstream : UInt16) (cut : Bool) : Async UInt16 := do
    let (server, port) ← relay upstream cut
    relays.modify (server :: ·)
    return port
  try
    let goodPort ← start "good"
    let namedPort ← start "elsewhere" (sni := some "good")
    let otherPort ← start "elsewhere"
    let forgedPort ← start "forged"
    let byName ← fetch "localhost" goodPort trust
    let byAddress ← fetch "127.0.0.1" goodPort trust
    let bySni ← fetch "localhost" namedPort trust
    let addressNotNamed ← fetch "127.0.0.1" namedPort trust
    let wrongName ← fetch "localhost" otherPort trust
    let untrusted ← fetch "localhost" forgedPort trust
    let notSystem ← fetch "localhost" goodPort .system
    let missing ← fetch "localhost" goodPort (.file (dir / "none.pem"))
    let relayed ← fetch "localhost" (← startRelay goodPort false) trust
    let truncated ← fetch "localhost" (← startRelay goodPort true) trust
    let nulHost ← LanesTests.Live.throws (Tls.Session.start trust "localhost\x00.evil.com")
    let nulChain ← LanesTests.Live.throws (Tls.Session.startChain trust "localhost\x00.evil.com")
    let nulIp ← LanesTests.Live.throws (Tls.Session.start trust "127.0.0.1\x00.evil.com")
    let dotHost ← LanesTests.Live.throws (Tls.Session.start trust ".localhost")
    let dotChain ← LanesTests.Live.throws (Tls.Session.startChain trust ".com")
    let nulTrust ← LanesTests.Live.throws (Tls.Trusted.load (.file ((dir / "ca.pem").toString ++ "\x00.pem")))
    let nulId ← LanesTests.Live.throws (Tls.Identity.load ((dir / "good.pem").toString ++ "\x00") (dir / "good.key"))
    run dir #["genrsa", "-out", "rsa.key", "2048"]
    let mismatchSameAlg ← LanesTests.Live.throws (Tls.Identity.load (dir / "good.pem") (dir / "elsewhere.key"))
    let mismatchCrossAlg ← LanesTests.Live.throws (Tls.Identity.load (dir / "good.pem") (dir / "rsa.key"))
    let modeSome ← Tls.fileMode (dir / "hello").toString
    let modeMissing ← Tls.fileMode (dir / "missing-file").toString
    let modeNul ← Tls.fileMode ((dir / "hello").toString ++ "\x00")
    let modeOk := if System.Platform.isWindows then modeSome.isNone && modeMissing.isNone && modeNul.isNone
      else (modeSome.any fun m => (m &&& 0o170000) == 0o100000) && modeMissing.isNone && modeNul.isNone
    let t1 ← Tls.Trusted.load trust
    let t2 ← Tls.Trusted.load trust
    let tRogue ← Tls.Trusted.load (.file (dir / "rogue.pem"))
    let sameCtx ← Tls.Trusted.same t1 t2
    let diffCtx := !(← Tls.Trusted.same t1 tRogue)
    let tasks ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) (Tls.Trusted.load trust)
    let mut concurrentSame := true
    for task in tasks do
      match ← await task with
      | .ok tk => if !(← Tls.Trusted.same t1 tk) then concurrentSame := false
      | .error _ => concurrentSame := false
    let mut repeatedOk := true
    for _ in [0:3] do
      if !says (← fetch "localhost" goodPort trust) "hello over tls\n" then repeatedOk := false
    let rotPath := dir / "rot.pem"
    let rotTrust := Tls.Trust.file rotPath
    IO.FS.writeFile rotPath (← IO.FS.readFile (dir / "ca.pem"))
    let rot1 ← Tls.Trusted.load rotTrust
    let rotBeforeGood ← fetch "localhost" goodPort rotTrust
    let rotBeforeForged ← fetch "localhost" forgedPort rotTrust
    IO.FS.writeFile (dir / "rot.tmp") (← IO.FS.readFile (dir / "rogue.pem"))
    IO.FS.rename (dir / "rot.tmp") rotPath
    let rot2 ← Tls.Trusted.load rotTrust
    let rotChanged := !(← Tls.Trusted.same rot1 rot2)
    let rotAfterGood ← fetch "localhost" goodPort rotTrust
    let rotAfterForged ← fetch "localhost" forgedPort rotTrust
    return [
      ("tls: a server whose certificate is for its name is answered, over TLS",
        says byName "hello over tls\n"),
      ("tls: a server whose certificate is for its address is answered",
        says byAddress "hello over tls\n"),
      ("tls: the name is sent (SNI), and the server picks its certificate by it",
        says bySni "hello over tls\n"),
      ("tls: a certificate for another name is refused", refused wrongName),
      ("tls: a certificate not for the address called is refused", refused addressNotNamed),
      ("tls: a certificate from an authority not trusted is refused", refused untrusted),
      ("tls: the test's authority is not in the system's trust store", refused notSystem),
      ("tls: a trust store that is not there trusts nothing", refused missing),
      ("tls: an answer framed by the end of the connection is taken once the server says it closes",
        says relayed "hello over tls\n"),
      ("tls: an answer framed by the end of the connection, cut before the server says it closes, \
        is no answer", truncated matches .error (.broken _)),
      ("tls: embedded NUL bytes in host names, addresses, or PEM paths are rejected",
        nulHost && nulChain && nulIp && nulTrust && nulId),
      ("tls: a server name that starts with a dot, which OpenSSL matches against every name \
        under it, is rejected", dotHost && dotChain),
      ("tls: mismatched certificate and private key (same or cross algorithm) fail at load time",
        mismatchSameAlg && mismatchCrossAlg),
      ("tls: fileMode reports POSIX st_mode and rejects missing or NUL-containing paths",
        modeOk),
      ("tls: client SSL_CTX is shared per trust store across sequential and concurrent loads and repeated handshakes",
        sameCtx && diffCtx && concurrentSame && repeatedOk),
      ("tls: replacing a trust store file invalidates the cached SSL_CTX",
        says rotBeforeGood "hello over tls\n" && refused rotBeforeForged && rotChanged
          && refused rotAfterGood && says rotAfterForged "hello over tls\n") ]
  finally
    for server in ← relays.get do server.close
    for child in ← children.get do
      child.kill
      discard child.wait
    IO.FS.removeDirAll dir

/-- A public server, when the network reaches it directly; else nothing is asserted. -/
def online (host : String := "example.com") : Async (List (String × Bool)) := do
  let reached : Async Bool := do
    let found ← DNS.getAddrInfo host "" (some .ipv4)
    let some (Std.Net.IPAddr.v4 addr) := found[0]? | return false
    let socket ← TCP.Socket.Client.mk
    let up ← try socket.connect (.v4 ⟨addr, 443⟩); pure true catch _ => pure false
    socket.close
    return up
  let patience := (fun _ => false) <$> Async.sleep 3000
  unless ← (try Async.race reached patience catch _ => pure false) do
    return ← Lanes.Testing.skip s!"tls: the call to {host}" .network
  let some call := Client.Call.at s!"https://{host}" { method := .get, path := [] }
    | return [("tls: an https origin is a call", false)]
  let answer ← Client.exchange call { timeout_ms := 10000 }
  if let .error why := answer then IO.eprintln s!"tls: {host}: {why}"
  return [(s!"tls: {host} is answered over TLS, checked against the system's trust store",
    match answer with | .ok response => response.status == 200 | .error _ => false)]

def hasOpenssl : IO Bool := do
  try return (← IO.Process.output { cmd := "openssl", args := #["version"] }).exitCode == 0
  catch _ => return false

def hasGo : IO Bool := do
  try return (← IO.Process.output { cmd := "go", args := #["version"] }).exitCode == 0
  catch _ => return false

/-- What Go's `crypto/tls` was expected to make of each server of `oracles/go/tls`: only `good`
is taken. -/
def goCases : List (String × Bool) :=
  [("good", true), ("expired", false), ("wronghost", false), ("selfsigned", false),
    ("unknownroot", false)]

abbrev GoServer : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .null }

/-- The servers of `oracles/go/tls`, each with whether Go's `crypto/tls` takes it: the client,
trusting the same authority, takes it exactly when Go does. -/
def againstGo (goDir dir : System.FilePath) : Async (List (String × Bool)) := do
  let built ← IO.Process.output
    { cmd := "go", args := #["build", "-o", (dir / "tls").toString, "./tls"], cwd := goDir }
  unless built.exitCode == 0 do return [(s!"tls against Go: the oracle builds: {built.stderr}", false)]
  let child : IO.Process.Child GoServer ← IO.Process.spawn
    { cmd := (dir / "tls").toString, args := #[(dir / "ca.pem").toString], stdin := .piped,
      stdout := .piped, stderr := .null }
  try
    let mut served := []
    for _ in goCases do
      match (← LanesTests.Live.lineWithin child.stdout 20000).splitOn " " with
      | [name, port, verdict] => served := served ++ [(name, (port.toNat?.getD 0).toUInt16, verdict == "ok")]
      | _ => pure ()
    let trust := Tls.Trust.file (dir / "ca.pem")
    let mut results := [("tls against Go: each case is served, and Go takes only the good one",
      served.map (fun (name, _, ok) => (name, ok)) == goCases)]
    for (name, port, goTakes) in served do
      let taken := says (← fetch "localhost" port trust) "hello over tls\n"
      results := results ++ [(s!"tls against Go: {name}: the client {if goTakes then "takes" else "refuses"} \
        it, as crypto/tls does", taken == goTakes)]
    return results
  finally
    child.kill
    discard child.wait

def compareWithGo : Async (List (String × Bool)) := do
  let goDir := (← IO.currentDir) / "oracles" / "go"
  let go ← hasGo
  let dirThere ← goDir.pathExists
  unless go && dirThere do
    return ← Lanes.Testing.skip "tls: the comparison with Go's crypto/tls" .go
  let dir ← LanesTests.Live.scratch "tls-go"
  IO.FS.createDirAll dir
  try againstGo goDir dir finally IO.FS.removeDirAll dir

def live : Async (List (String × Bool)) := do
  let go ← compareWithGo
  unless ← hasOpenssl do
    return (← Lanes.Testing.skip "tls: the local servers" .openssl) ++ go ++ (← online)
  return (← offline) ++ go ++ (← online)

def origin (url : String) : Option (Client.Scheme × String × UInt16) :=
  (Client.Call.at url { method := .get, path := [] }).map fun c => (c.scheme, c.host, c.port)

def tests : List (String × Bool) :=
  [ ("tls: an IPv4 or IPv6 address is checked as one and sent as no SNI, a name is sent",
      ["127.0.0.1", "10.0.0.5", "::1", "2001:db8::5", "::ffff:10.0.0.5"].all Tls.isAddress
        && !(["db.example.com", "localhost", "10.0.0", "[::1]", ""].any Tls.isAddress)),
    ("tls: an https origin is called on 443, an http one on 80, unless a port is given",
      origin "https://api.example.com" == some (.https, "api.example.com", 443)
        && origin "https://api.example.com/" == some (.https, "api.example.com", 443)
        && origin "http://10.0.0.1" == some (.http, "10.0.0.1", 80)
        && origin "https://[::1]" == some (.https, "::1", 443)
        && origin "http://[::1]:8080" == some (.http, "::1", 8080)
        && origin "HTTPS://s3.amazonaws.com:8443" == some (.https, "s3.amazonaws.com", 8443)
        && origin "http://a:/" == some (.http, "a", 80)),
    ("tls: what is not an origin of http or https is no call",
      [ "ftp://a", "https://", "https://u@a", "https://a/x", "https://a?q", "https://a#f",
        "https://a:0", "https://a:65536", "https://[::1", "https://a%2e", "a", "/x",
        "https://a b" ].all (origin · == none)) ]

end LanesTests.Tls
