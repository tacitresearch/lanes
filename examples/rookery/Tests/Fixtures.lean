import Rookery.Web
import Lanes.Testing

/-! What rookery's tests share: a small configuration, members and posts, a database seeded by
transactions, the router's settings, and requests built from the typed routes. -/

namespace Rookery.Check

open Lanes Lanes.Db Lanes.Http

/-- Limits small enough to reach in a few steps. -/
def config : Config :=
  { maxAccounts := 2, maxSessions := 1, maxFailures := 2,
    maxPerWindow := 2, timelineMax := 2, window_s := 10, lockout_s := 10 }

def ann : Name := ⟨"ann", rfl⟩
def bob : Name := ⟨"bob", rfl⟩
def hi : Body := ⟨"hi", rfl⟩
def yo : Body := ⟨"yo", rfl⟩

/-- `db` once `t` commits on it, its ids drawn from `firstId` up, or the abort that stopped it. -/
def seed? {α : Type} (t : TxnM RookeryDb RookeryError α) (db : RookeryDb := RookeryDb.empty)
    (firstId : Nat := 0) : Except RookeryError RookeryDb :=
  (t.run {} (fun i => Int64.ofNat i) firstId db).map (·.2.1)

/-- `seed?`'s database, or `db` as it was when `t` aborts. A fixture built with it has a test
that it committed (`RouterTests.fixtures`), so an abort fails the run. -/
def seed {α : Type} (t : TxnM RookeryDb RookeryError α) (db : RookeryDb := RookeryDb.empty)
    (firstId : Nat := 0) : RookeryDb :=
  (seed? t db firstId).toOption.getD db

/-- Whether every remembered API change is its member's last. -/
def lastKey (db : RookeryDb) : Bool :=
  db.apiKeys.entries.all fun (k, _) =>
    db.members.entries.any fun (_, m) => k == keyOf m.name m.lastSeq

/-- The page's origin in the tests. -/
def origin : String := "http://127.0.0.1:8080"

/-- The router's settings: a fixed key, and the cheapest Argon2id cost. -/
def settings : Web.Settings :=
  { config
    keys := .of (.of "test key, thirty-two bytes or more of it".toUTF8)
    password := { cost := { ops := 1, mem_kib := 8 }, pepper := "pepper".toUTF8 }
    origin }

/-- The salt the tests hash under. -/
def salt : ByteArray := (OffloadOp.seededBytes 1 16).val

theorem salt_size : salt.size = 16 := (OffloadOp.seededBytes 1 16).property

/-- The stored hash of `"longenough"` at the settings' cost. -/
def stored : String :=
  ((settings.password.hash salt salt_size "longenough").map Auth.Phc.encode).getD ""

/-- The stored hash of `"longenough"` at another cost, which a log-in hashes again. -/
def storedOther : String :=
  (({ settings.password with cost := { ops := 1, mem_kib := 16 } }.hash salt salt_size
    "longenough").map Auth.Phc.encode).getD ""

/-- Member `ann`, password `"longenough"`, with session 7 opened at second 1000. -/
def seededDb : RookeryDb :=
  seed (Auth.Rows.Sessions.create (E := RookeryError) RookeryDb.sessionsRef 7 "ann" 1000)
    (seed (signUpTxn config "ann" stored false))

/-- The router on `db` at `now_ms`. -/
def mkLoopback (db : RookeryDb := RookeryDb.empty) (now_ms : Nat := 1500 * 1000)
    (s : Web.Settings := settings) : Loopback RookeryDb RookeryError Cmd :=
  { Loopback.ofSchema (Web.router s) (cmdHandler s.config).run db with now_ms }

/-- The session cookie's value for `name`'s session `session`, sealed at `at_s`. -/
def cookieOf (name : Name) (session : Int64) (at_s : Nat := 1000) (s : Web.Settings := settings) :
    String :=
  ((Web.sessionCookie s { session, name } at_s).map (·.value)).getD ""

/-- The form token of `name`'s session `session`. -/
def csrfOf (name : Name) (session : Int64) : String :=
  Auth.formToken settings.keys (Web.SessionClaim.key { session, name })

/-- `route`'s request from the origin `sentFrom` (this site's unless given), with the session
cookie `cookie` when given. -/
def request {α β : Type} (route : Route α β) (a : α) (b : β) (cookie : Option String := none)
    (headers : List (String × String) := []) (body : String := "") (arrived_ms : Nat := 0)
    (sentFrom : String := origin) : Http.Request :=
  let cookies := (cookie.map fun c => [("cookie", Http.cookieHeader [(settings.sessionCookie, c)])]).getD []
  { route.request a b (("origin", sentFrom) :: cookies ++ headers) body.toUTF8 with arrived_ms }

/-- A form posted to `route` as a browser encodes it. -/
def formPost (route : Route Unit) (fields : List (String × String)) (cookie : Option String := none)
    (headers : List (String × String) := []) (arrived_ms : Nat := 0) (sentFrom : String := origin) :
    Http.Request :=
  request route () () cookie (("content-type", "application/x-www-form-urlencoded") :: headers)
    (Http.encodeForm fields) arrived_ms sentFrom

/-- A bot's call of `route` under `/api`, with `token` and the JSON body `body`. -/
def apiCall {α β : Type} (route : Route α β) (a : α) (b : β) (token : String)
    (body : Option Json := none) : Http.Request :=
  request (Web.Routes.api route) a b
    (headers := ("authorization", s!"Bearer {token}") ::
      (body.map fun _ => ("content-type", "application/json")).toList)
    (body := (body.map (·.compress)).getD "")

/-- The API token of `name` at `generation`, made at `at_s`. -/
def tokenOf (name : Name) (generation : Int64) (at_s : Nat := 0) : String :=
  (Web.apiToken settings { generation, name } at_s).getD ""

/-- The JSON body of a response, decoded. -/
def jsonOf {α : Type} [FromJson α] (resp : Http.Response) : Option α :=
  (String.fromUTF8? resp.body).bind Json.ofText?

/-- The change number `n`, a literal. -/
def seqOf (n : Nat) (h : 0 ≤ Int64.ofNat n := by decide) : Seq := ⟨_, h⟩

/-- A bot's post body numbered `seq`. -/
def postBody (seq : Seq) (text : Body) : Json :=
  toJson ({ seq, text } : Web.PostBody)

end Rookery.Check
