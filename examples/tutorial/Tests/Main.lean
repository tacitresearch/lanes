import Lanes
import Lanes.Testing
import Potluck.Serve
import Tests.Service
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite

/-!
`lake test`: the proofs and their axiom gate built, the router in `Loopback`, the same requests to
a server answered alike, the server on SQLite and PostgreSQL (when `LANES_POSTGRES` is set), then
the model check and the counterexample search (`Tests/Service.lean`).
-/

open Lanes Potluck Potluck.ServiceTests
open Lanes.Testing (page)

/-- A server on a port of its own. -/
def server : Http.ServerConfig := { port := 0, cores := 1, poll_ms := 20 }

/-- `Web.router` served from `store` on `server`; ready once it returns. -/
def serve (store : Db.Store PotluckDb PotluckError) : IO Http.Running :=
  App.start (writes config) (Web.router config testOrigin) store server

/-- `GET /`, the page. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- Whether the page `r` lists `guests`, in its order. -/
def lists (r : Http.Response) (guests : List String) : Bool :=
  page r fun p => (p.elements "li").map (·.text) == guests

/-! ## The router in `Loopback` -/

open Http.Loopback (fetch peek) in
/-- The router in `Loopback`, from the empty database: the page, sign-ups until the seats are
taken, the form's refusals, and requests from another origin or with a wrong method. -/
def loopback : List (String × Bool) :=
  let lb := Http.Loopback.ofSchema (Web.router config testOrigin) (cmdHandler config).run
    PotluckDb.empty
  lb.session do
    let home ← fetch getHome
    let blank ← fetch (signUpRequest " " "")
    let long ← fetch (signUpRequest (String.ofList (List.replicate (Short.max + 1) 'x')) "soup")
    let ada ← fetch (signUpRequest "Ada" "bread")
    let crossOrigin ← fetch (signUpRequest "Eve" "pie" "https://evil.example")
    let wrongMethod ← fetch { signUpRequest "Eve" "pie" with method := .delete }
    let bo ← fetch (signUpRequest "Bo" "soup")
    let full ← fetch (signUpRequest "Cy" "cake")
    let after ← fetch getHome
    let stored ← peek (·.db.guests.size)
    return [
      ("potluck: GET / lists no one in a live region, with the sign-up form",
        home.status == 200
          && page home (fun p =>
            (p.byId Web.guestsId).any (fun ul =>
              ul.attr? "data-lanes-live" == some (Web.Routes.home.link ()) && ul.children.isEmpty)
            && (p.formFor? Web.Routes.signUp ()).isSome)),
      ("potluck: a blank form is answered 422, an error beside each field",
        blank.status == 422
          && page blank (fun p => (p.elements "span").map (·.text)
            == ["Write something here.", "Write something here."])),
      ("potluck: a name too long is answered 422, the error beside it and the texts given back",
        long.status == 422
          && page long (fun p => (p.elements "span").map (·.text) == [s!"At most {Short.max} characters."]
            && (p.elements "input").any (·.attr? "value" == some "soup"))),
      ("potluck: a sign-up is answered 303 back to the page",
        ada.status == 303 && ada.header? "location" == some (Web.Routes.home.link ())),
      ("potluck: a post from another origin is refused 403", crossOrigin.status == 403),
      ("potluck: a method /sign-up does not allow is answered 405", wrongMethod.status == 405),
      ("potluck: with every seat taken, a sign-up is answered 422, why beside the name",
        bo.status == 303 && full.status == 422
          && page full (fun p => (p.elements "span").map (·.text) == ["All 2 seats are taken."])),
      ("potluck: the page lists the guests signed up, and only those",
        lists after ["Ada brings bread", "Bo brings soup"] && stored == 2),
      ("potluck: the pinned migrations make PotluckDb.schema",
        Testing.migrationsDeclare migrations PotluckDb.schema) ]

/-! ## `Loopback` and the server answer alike -/

/-- The requests `parity` sends to both. -/
def parityRequests : List Http.Request := [
  getHome,
  signUpRequest "" "soup",
  signUpRequest "Ada" "bread",
  signUpRequest "Eve" "pie" "https://evil.example",
  signUpRequest "Bo" "soup",
  signUpRequest "Cy" "cake",
  getHome ]

/-- `Loopback` and a server on memory answer `parityRequests` alike (`Testing.parity`). -/
def parity : IO (List (String × Bool)) := do
  -- Its live versions from zero, as `Http.Loopback` numbers them.
  let mem ← Db.Memory.Database.new (migrations := migrations) (liveBase := some 0)
  let .ok () ← mem.declareSchema PotluckDb.schema
    | return [("potluck: parity schema declared", false)]
  let running ← serve (mem.store PotluckDb PotluckError PotluckDb.schema.liveTables)
  let lb := Http.Loopback.ofSchema (Web.router config testOrigin) (cmdHandler config).run
    PotluckDb.empty
  let apart ← try Testing.parity lb running.port parityRequests finally Lanes.block running.stop
  return [("potluck: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]

/-! ## The server on SQLite, and again on the same file -/

/-- The server on SQLite, and again on the same file, which keeps the guests. -/
def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "potluck.db").toString
  try
    let sq1 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps1, ada, bo, cy) ← try
      let ps1 ← (sq1.prepareSchema PotluckDb.schema).block
      let srv1 ← serve (sq1.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try
        pure (ps1, ← Http.Client.fetch srv1.port (signUpRequest "Ada" "bread"),
          ← Http.Client.fetch srv1.port (signUpRequest "Bo" "soup"),
          ← Http.Client.fetch srv1.port (signUpRequest "Cy" "cake"))
      finally Lanes.block srv1.stop
    finally sq1.close
    let sq2 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps2, kept) ← try
      let ps2 ← (sq2.prepareSchema PotluckDb.schema).block
      let srv2 ← serve (sq2.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try pure (ps2, ← Http.Client.fetch srv2.port getHome)
      finally Lanes.block srv2.stop
    finally sq2.close
    return [
      ("potluck: on SQLite two guests sign up, the third is refused 422, and a restart keeps both",
        ps1.isEmpty && ps2.isEmpty && ada.status == 303 && bo.status == 303 && cy.status == 422
          && lists kept ["Ada brings bread", "Bo brings soup"]) ]
  finally
    IO.FS.removeDirAll dir

/-! ## The server on PostgreSQL -/

/-- The server on PostgreSQL: two guests sign up, the third is refused, and a new instance reads
the guests the first left. -/
def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "potluck on PostgreSQL" fun pg => do
    let postgresMigrations := Db.Migration.postgresFiles migrations
    let resetErrs ← (Postgres.Database.once pg
      (Postgres.reset PotluckDb.schema (postgresMigrations.map (·.1)))).block
    unless resetErrs.isEmpty do
      return [(s!"potluck: postgres reset failed: {resetErrs}", false)]
    let dbA ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let (prepared, ada, bo, cy) ← try
      let prepared ← (dbA.prepareSchema PotluckDb.schema PotluckDb.schema.liveTables).block
      let srvA ← serve (dbA.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try
        pure (prepared, ← Http.Client.fetch srvA.port (signUpRequest "Ada" "bread"),
          ← Http.Client.fetch srvA.port (signUpRequest "Bo" "soup"),
          ← Http.Client.fetch srvA.port (signUpRequest "Cy" "cake"))
      finally Lanes.block srvA.stop
    finally Lanes.block dbA.close
    let dbB ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let kept ← try
      let srvB ← serve (dbB.store PotluckDb PotluckError PotluckDb.schema.liveTables)
      try Http.Client.fetch srvB.port getHome
      finally Lanes.block srvB.stop
    finally Lanes.block dbB.close
    return [
      ("potluck: postgres prepareSchema on the reset database", prepared.isEmpty),
      ("potluck: on PostgreSQL two guests sign up, the third is refused 422, and a new instance lists both",
        ada.status == 303 && bo.status == 303 && cy.status == 422
          && lists kept ["Ada brings bread", "Bo brings soup"]) ]

/-! ## What `main` serves -/

/-- `App.run` of `Serve.app`, the configuration `main` runs, in memory: it starts with no store
but memory and answers a sign-up. -/
def served : IO (List (String × Bool)) := do
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000,
      database := none, liveKey := none, uses := .live }
  let answer ← IO.mkRef none
  let exit ← App.run
    { Serve.app { env, config } with
      waitForStop := some fun srv => do
        try answer.set (some (← Http.Client.fetch srv.port (signUpRequest "Ada" "bread")))
        finally Lanes.block srv.stop }
    ["--memory", "0"]
  let status := (← answer.get).map (·.status)
  return [("potluck: Serve.app, as main runs it, serves --memory and signs a guest up",
    exit == 0 && status == some 303)]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← parity) ++ (← onSqlite) ++ (← onPostgres) ++ (← served))
    ++ modelCheck :: searches.map (·.result))
