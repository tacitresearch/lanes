import Lanes
import Bank
import Bank.Web
import Lanes.Testing

/-!
Model checks of the bank on two accounts and three transfers in any order, run by `lake test`
(Lanes rule 5.1). Over reliable links money is conserved and no balance goes negative, and the
two `sometimes` properties show a credit arriving and a transfer refused (rule 5.3). Over links
that lose messages, the checker finds the dropped credit that breaks conservation. A seeded run
of the scheduler is the same run each time, and its events replay through `SysState.run`.
Before `Account.balance_nonneg` is proved, the search for a counterexample to it tries every
message from every small balance, reachable or not, and finds the overdraft of an account that
checks a transfer against its balance plus one.

Then the web front (`Bank/Web.lean`): every request the page can make is decoded to the message
it means, the page asks for balances and posts transfers at its own routes, and the whole front,
driven with no socket by `Http.Loopback`, moves money and shows it.
-/

open Lanes Bank

instance : (sig (Fin 2)).Inspect := {}
instance : (bank (Fin 2) 2).Inspect := {}

abbrev Bank2 := bank (Fin 2) 2
abbrev W := World Bank2 (List (Request (Fin 2)))

def transfers : List (Request (Fin 2)) :=
  [.transfer ⟨1, 0, 1, 1⟩, .transfer ⟨2, 1, 0, 3⟩, .transfer ⟨3, 0, 1, 2⟩]

def props : List (Check.Property W) :=
  [ .always "money is conserved" fun w => conserved w.state,
    .always "no negative balance" fun w =>
      (Enum.all (α := Fin 2)).all fun a => 0 ≤ (w.state.state a).balance,
    .sometimes "a credit arrives" fun w =>
      (Enum.all (α := Fin 2)).any fun a => (w.state.state a).balance > 2,
    .sometimes "a transfer is rejected" fun w =>
      w.state.outbox.any fun r => r.outcome == .insufficient ]

def lossy : EnvModel (sig (Fin 2)) := { link := fun _ _ => Link.network }

instance : Sample Account := .ofEquiv (α := Int) (⟨·⟩)

instance : Sample (Msg (Fin 2)) where
  sample p := (Sample.sample p : List (ReqId × Fin 2 × Nat)).map (fun (r, d, a) => .transfer r d a)
    ++ (Sample.sample p : List Nat).map .credit ++ (Sample.sample p : List ReqId).map .query
  kinds := ["transfer", "credit", "query"]
  kind
    | .transfer .. => "transfer"
    | .credit _ => "credit"
    | .query _ => "query"

/-- An account that lets a transfer overdraw it by one. -/
def overdrawn : (sig (Fin 2)).Actor 0 Account where
  init := { balance := 2 }
  step s
    | .transfer req dst amount =>
      if (amount : Int) ≤ s.balance + 1 then
        ({ balance := s.balance - amount }, [.send dst (.credit amount), .emit ⟨req, .accepted⟩])
      else (s, [.emit ⟨req, .insufficient⟩])
    | m => (account 2 (0 : Fin 2)).step s m
  recover s := (s, [])

def nonneg : Find.Clause Account := { name := "the balance is not negative", holds := (0 ≤ ·.balance) }

/-- Balances from -1 to 2 and transfers of up to 2: a step reaches 4. -/
def problem (A : (sig (Fin 2)).Actor 0 Account) :=
  Find.Actor.Problem.of A [nonneg] (pools := { ints := [-1, 0, 1, 2] }) (ids := Enum.all)
    (isQuery := (· matches .query _))

def found (A : (sig (Fin 2)).Actor 0 Account) : Find.Report := (problem A).run

/-- `lake exe check find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [(problem (account 2 0)).toSearch "no step or restart from a balance not negative leaves a negative one"]

def tests : List (String × Bool) :=
  let reliable := Check.system Bank2 { driver := Driver.anyOrder transfers } props
  let broken := Check.system Bank2 { env := lossy, driver := Driver.anyOrder transfers } props
  let run := simulate Bank2 { driver := Driver.anyOrder transfers } (seed := 42)
  let again := simulate Bank2 { driver := Driver.anyOrder transfers } (seed := 42)
  let replayed := (SysState.init Bank2 {}).run {} run.events.toList
  [ ("reliable links: every property holds in every reachable state",
      reliable.ok),
    ("reliable links: both sometimes properties have a witness", reliable.witnesses.length == 2),
    ("lossy links: dropping a credit breaks conservation",
      match broken.failure with
      | some (.violated "money is conserved" t) =>
        match t.labels.getLast? with
        | some (.drop _) => true
        | _ => false
      | _ => false),
    ("scheduler: a run ends quiescent with money conserved",
      run.quiescent && conserved run.final.state),
    ("scheduler: the same seed gives the same run",
      run.events.size == again.events.size && run.final.state.equiv {} again.final.state),
    ("replay: the run's events lead to the same state through SysState.run",
      match replayed with
      | some c => c.equiv {} run.final.state
      | none => false),
    ("find: an account that lets a transfer overdraw it by one is found, from a balance of zero",
      (found overdrawn).found.any fun e =>
        e.before == ["{ balance := 0 }"] && e.after == ["{ balance := -1 }"]) ]

namespace Web

open Bank.Web

def get (path : List String) : Http.Request := { method := .get, path }

def form : Http.Request :=
  { method := .post, path := ["transfer"], body := "src=0&dst=1&amount=10".toUTF8 }

def body (r : Except String Http.Response) : String :=
  match r with
  | .ok r => (String.fromUTF8? r.body).getD ""
  | .error _ => ""

/-- A transfer posted and the balances read, through the connection, the gate and the bank. -/
def throughTheFront : Bool :=
  let lb := Http.Loopback.start (bank Acct 100) bridge
  let (lb, moved) := lb.post ["transfer"] [("src", "0"), ("dst", "1"), ("amount", "30")]
  let (lb, short) := lb.post ["transfer"] [("src", "2"), ("dst", "0"), ("amount", "101")]
  let (lb, zero) := lb.get ["accounts", "0"]
  let (_, one) := lb.get ["accounts", "1"]
  (body moved).endsWith "Transfer accepted.</span>" && (body short).endsWith "Insufficient funds.</span>"
    && (body zero).endsWith "<span>70</span>" && (body one).endsWith "<span>130</span>"

def tests : List (String × Bool) :=
  [ ("web: through the front, a transfer moves money and a balance shows it", throughTheFront),
    ("web: a balance is asked of the account the link names",
      match bridge.decode 7 (get ["accounts", "2"]) with
      | .ok (.balance 7 account) => account == 2
      | _ => false),
    ("web: a transfer is read from the form",
      match bridge.decode 8 form with
      | .ok (.transfer t) => t.req == 8 && t.src == 0 && t.dst == 1 && t.amount == 10
      | _ => false),
    ("web: an account that does not exist is answered 404",
      match bridge.decode 9 (get ["accounts", "3"]) with
      | .error response => response.status == 404
      | _ => false),
    ("web: the home page is answered by the bridge itself",
      match bridge.decode 9 (get []) with
      | .error response => response.status == 200
      | _ => false),
    ("web: the page asks for balances and posts transfers at its own routes",
      let page := Page.render
      page.contains "hx-get=\"/accounts/2\" hx-trigger=\"load, transferred from:body\""
        && page.contains "<form hx-post=\"/transfer\" hx-target=\"#result\">") ]

end Web

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Lanes.Testing.report args (searches.map (·.result) ++ Lanes.Testing.Result.tests tests .check
    ++ Lanes.Testing.Result.tests Web.tests .test)
