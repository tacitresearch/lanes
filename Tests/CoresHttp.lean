/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Live
import Tests.Web
import Tests.Fixtures.Upload

/-!
A system with actors of its own served on loops (`Http.serveActors`): the bank of
`Tests/Fixtures/BankWeb.lean`, its three accounts on three of four cores, over sockets. A
transfer's request comes to one core, its accounts live on others, and its answer goes back to
the core whose gate waits for it.
-/

namespace Tests.CoresHttp

open Lanes Lanes.Http Std.Async

def bank := Tests.Fixtures.Bank.bank Tests.Fixtures.BankWeb.Acct 100

def balance (port : UInt16) (k : Nat) : Async (Option Nat) := do
  let page ← Tests.Web.fetch port s!"/accounts/{k}"
  let some rest := (page.splitOn "<span>")[1]? | return none
  return (rest.splitOn "</span>")[0]? >>= String.toNat?

/-- Transfers among three accounts on several cores, many at once over separate connections:
every request is answered `200`, and the balances keep their sum. -/
def transfers : Async (List (String × Bool)) := do
  let running ← serveActors bank Tests.Fixtures.BankWeb.bridge { port := 0, cores := 4 }
    (home := fun k => k.val + 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let moves := (List.range 60).map fun n =>
    let src := n % 3
    let dst := (n + 1) % 3
    Tests.Web.fetch port "/transfer" (method := "POST") (body := s!"src={src}&dst={dst}&amount=1")
  let answers ← Tests.Live.within 60000 (Async.concurrentlyAll moves.toArray)
  let answers := answers.getD #[]
  let balances ← (List.range 3).mapM (balance port)
  running.stop
  return [
    ("actors on loops: every transfer between accounts on other cores is answered 200",
      answers.size == 60 && answers.all (·.startsWith "HTTP/1.1 200")),
    ("actors on loops: the balances keep their sum",
      balances.all Option.isSome && (balances.filterMap id).foldl (· + ·) 0 == 300) ]

/-- A balance read comes back from the account's core to the request's, on each core. -/
def reads : Async (List (String × Bool)) := do
  let running ← serveActors bank Tests.Fixtures.BankWeb.bridge { port := 0, cores := 3 }
    (home := fun k => k.val)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let answers ← Tests.Live.within 60000 ((List.range 12).mapM fun n => balance port (n % 3))
  let answers := answers.getD []
  running.stop
  return [("actors on loops: reads of accounts on each of three cores are answered",
    answers.length == 12 && answers.all (· == some 100))]

/-- With no room in another core's mailbox, a request whose account lives there is answered
`503`; one on the account's own core is not refused. -/
def refusals : Async (List (String × Bool)) := do
  let running ← serveActors bank Tests.Fixtures.BankWeb.bridge { port := 0, cores := 2 }
    (cores := { inbox_max := 0 }) (home := fun _ => 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let answers ← Tests.Live.within 60000
    ((List.range 6).mapM fun _ => Tests.Web.fetch port "/accounts/1")
  let answers := answers.getD []
  running.stop
  return [("actors on loops: a request refused by its actor's core is answered 503",
    answers.length == 6 && answers.any (·.startsWith "HTTP/1.1 503")
      && answers.all fun a => a.startsWith "HTTP/1.1 503" || a.startsWith "HTTP/1.1 200")]

open Tests.Fixtures.Upload in
/-- `examples/upload`'s service, its one actor on core 1, from connections on either core: an
upload in pieces is answered with its size and checksum, and a streamed response the bridge
answers is read whole. -/
def uploads : Async (List (String × Bool)) := do
  let running ← serveActors system bridge
    { port := 0, cores := 2, streams := some streams, piece_max := 1000, poll_ms := 10 }
    (home := fun _ => 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let text := String.ofList ((List.range 100000).map fun k => Char.ofNat (97 + k % 26))
  let data := text.toUTF8
  let answers ← Tests.Live.within 60000 do
    (List.range 4).mapM fun _ => do
      let up ← Tests.Web.fetch port "/upload" (method := "PUT")
        (body := text)
      let count ← Tests.Web.fetch port "/count"
      return (up, count)
  let answers := answers.getD []
  running.stop
  return [
    ("actors on loops: uploads in pieces to an actor of another core are answered with their size and checksum",
      answers.length == 4 && answers.all fun (up, _) =>
        up.endsWith s!"100000 bytes, Adler-32 {checksum data}\n"),
    ("actors on loops: a streamed response is read whole",
      answers.all fun (_, count) =>
        count.startsWith "HTTP/1.1 200" && count.endsWith "2\r\n0\n\r\n2\r\n1\n\r\n2\r\n2\n\r\n0\r\n\r\n") ]

inductive Tick where
  | head (req : ReqId)
  | pull (req index : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev tickSig : Signature := Server.sig Tick (ReqId × Response)

/-- An actor that answers a stream's head and each of its pulls itself: three parts, then the
end. -/
def ticker : Service tickSig.In tickSig.Out Unit where
  init := ()
  step _
    | .head req => ((), [(req, Response.stream)])
    | .pull req index =>
      ((), [(req, if index < 3 then Response.part s!"t{index}\n".toUTF8 else Response.finished)])

def tickBridge : Bridge tickSig where
  decode id r :=
    match Stream.msg? r with
    | some (.pull _ index _) => .ok (.pull id index)
    | some (.piece ..) => .error (.text "no pieces\n" 400)
    | none => if r.path == ["ticks"] then .ok (.head id) else .error (.text "not found\n" 404)
  encode out := some out

/-- A stream whose head and pulls an actor of the other core answers: each part comes back to
the connection's core, and the stream is read whole. -/
def ticks : Async (List (String × Bool)) := do
  let running ← serveActors (Server.system ticker) tickBridge
    { port := 0, cores := 2, streams := some (·.path == ["ticks"]), poll_ms := 10 }
    (home := fun _ => 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let answers ← Tests.Live.within 60000 ((List.range 4).mapM fun _ => Tests.Web.fetch port "/ticks")
  let answers := answers.getD []
  running.stop
  return [("actors on loops: a stream whose head and pulls an actor of another core answers is read whole",
    answers.length == 4 && answers.all fun a =>
      a.startsWith "HTTP/1.1 200" && a.endsWith "3\r\nt0\n\r\n3\r\nt1\n\r\n3\r\nt2\n\r\n0\r\n\r\n")]

open Tests.Fixtures.Upload in
/-- With room for one input in the actor's core's mailbox, uploads from four connections at once
finish with their checksums, or are refused `503` at their head: a piece another core refuses is
answered `503`, and its connection offers it again. -/
def crowded : Async (List (String × Bool)) := do
  let running ← serveActors system bridge
    { port := 0, cores := 2, streams := some streams, piece_max := 1000, poll_ms := 5 }
    (cores := { inbox_max := 1 }) (home := fun _ => 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let text := String.ofList ((List.range 20000).map fun k => Char.ofNat (97 + k % 26))
  let up := Tests.Web.fetch port "/upload" (method := "PUT") (body := text)
  let answers ← Tests.Live.within 60000 (Async.concurrentlyAll #[up, up, up, up])
  let answers := answers.getD #[]
  running.stop
  let done := fun (a : String) => a.endsWith s!"20000 bytes, Adler-32 {checksum text.toUTF8}\n"
  -- A head may be refused too, as its input waits in the same mailbox; a piece never is lost.
  return [("actors on loops: uploads past a full mailbox of the actor's core finish with their checksums",
    answers.size == 4 && answers.any done
      && answers.all fun a => done a || a.startsWith "HTTP/1.1 503")]

/-- Which way `serveSystem` serves, each case. -/
def tests : List (String × Bool) :=
  [ ("actors on loops: a server whose requests may not switch protocols serves on loops",
      (actorsServe false).toBool),
    ("actors on loops: a server whose requests may switch protocols serves on tasks",
      (actorsServe true).toBool == false) ]

def live : IO (List (String × Bool)) := do
  return (← (transfers).block) ++ (← (reads).block) ++ (← (refusals).block) ++ (← (uploads).block)
    ++ (← (ticks).block) ++ (← (crowded).block)

end Tests.CoresHttp
