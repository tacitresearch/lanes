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

/-- A person, `ann`. -/
def ann : Name := ⟨"ann", rfl⟩
/-- A bot, `bob`. -/
def bob : Name := ⟨"bob", rfl⟩
/-- A post's text. -/
def hi : Body := ⟨"hi", rfl⟩
/-- Another post's text. -/
def yo : Body := ⟨"yo", rfl⟩

/-- What `t` answers and `db` once it commits on it, its ids drawn from `firstId` up, or the
abort that stopped it. -/
def seed? {α : Type} (t : TxnM RookeryDb RookeryError α) (db : RookeryDb := RookeryDb.empty)
    (firstId : Nat := 0) : Except RookeryError (α × RookeryDb) :=
  (t.run {} (fun i => Int64.ofNat i) firstId db).map fun (a, db', _) => (a, db')

/-- `seed?`'s database, or `db` as it was when `t` aborts. A fixture built with it has a test
that it committed what it was meant to (`RouterTests.fixtures`), so an abort, or a refusal that
commits nothing, fails the run. -/
def seed {α : Type} (t : TxnM RookeryDb RookeryError α) (db : RookeryDb := RookeryDb.empty)
    (firstId : Nat := 0) : RookeryDb :=
  ((seed? t db firstId).toOption.map (·.2)).getD db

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

/-- The hash of `password` under `p`, as rookery stores it; one that no password checks against
when Argon2id fails, so that every log-in test fails then too. -/
def hashOf (p : Auth.Password) (password : String) : PasswordHash :=
  PasswordHash.ofPhc ((p.hash salt salt_size password).getD
    { cost := p.cost, lanes := 1, salt, hash := .empty
      lanes_ok := ⟨by decide, by decide, p.cost.oneLane.2.2⟩, salt_ok := by simp [salt_size] })

/-- The stored hash of `"longenough"` at the settings' cost. -/
def stored : PasswordHash := hashOf settings.password "longenough"

/-- The stored hash of `"longenough"` at another cost, which a log-in hashes again. -/
def storedOther : PasswordHash :=
  hashOf { settings.password with cost := { ops := 1, mem_kib := 16 } } "longenough"

/-- `n`, signed up with the password `"longenough"`, logged in at second 1000 under session
`session`: each a command, so that the proofs show the database `Valid` (`Proofs/Checked.lean`). -/
def withSession (n : Name) (kind : Kind) (session : Nat) (db : RookeryDb) : RookeryDb :=
  seed ((cmdHandler config).run ⟨n, .logIn 1000 (.name n) (.right stored none)⟩)
    (seed ((cmdHandler config).run ⟨n, .signUp stored kind⟩) db) (firstId := session)

/-- Member `ann`, password `"longenough"`, with session 7 opened at second 1000. -/
def seededDb : RookeryDb := withSession ann .person 7 RookeryDb.empty

/-- `seededDb` and member `bob`, a bot, password `"longenough"`. -/
def withBob : RookeryDb := seed ((cmdHandler config).run ⟨bob, .signUp stored .bot⟩) seededDb

/-- `seededDb` and member `bob`, a bot, with session 8 opened at second 1000. -/
def withBobSession : RookeryDb := withSession bob .bot 8 seededDb

/-- The router on `db` at `now_ms`. -/
def mkLoopback (db : RookeryDb := RookeryDb.empty) (now_ms : Nat := 1500 * 1000)
    (s : Web.Settings := settings) : Loopback RookeryDb RookeryError Cmd :=
  { Loopback.ofSchema (Web.router s) (cmdHandler s.config).run db with now_ms }

/-- The session cookie's value for `name`'s session `session`, sealed at `at_s`. -/
def cookieOf (name : Name) (session : Int64) (at_s : Nat := 1000) (s : Web.Settings := settings)
    (kind : Kind := .person) : String :=
  ((Web.sessionCookie s { session := ⟨session⟩, name, kind } at_s).map (·.value)).getD ""

/-- The form token of `name`'s session `session`. -/
def csrfOf (name : Name) (session : Int64) (kind : Kind := .person) : String :=
  Auth.formToken settings.keys (Web.SessionClaim.key { session := ⟨session⟩, name, kind })

/-- The `cookie` header of the session cookie `session` and the flash cookie `flash`, each when
given. -/
def cookies (session : Option String) (flash : Option String := none) : List (String × String) :=
  match (session.map (settings.sessionCookie, ·)).toList ++ (flash.map (settings.flash.cookie, ·)).toList with
  | [] => []
  | pairs => [("cookie", Http.cookieHeader pairs)]

/-- `route`'s request from the origin `sentFrom` (this site's unless given), with the session
cookie `cookie` when given. -/
def request {α β : Type} (route : Route α β) (a : α) (b : β) (cookie : Option String := none)
    (headers : List (String × String) := []) (body : String := "") (arrived_ms : Nat := 0)
    (sentFrom : String := origin) : Http.Request :=
  { route.request a b (("origin", sentFrom) :: cookies cookie ++ headers) body.toUTF8 with arrived_ms }

/-- A form posted to `route` as a browser encodes it, from the origin `sentFrom`. -/
def formPost (route : Route Unit) (fields : List (String × String)) (cookie : Option String := none)
    (headers : List (String × String) := []) (arrived_ms : Nat := 0) (sentFrom : String := origin) :
    Http.Request :=
  { route.formRequest () () fields (("origin", sentFrom) :: cookies cookie ++ headers) with arrived_ms }

/-- Ann's session cookie, of the seeded session 7. -/
def annCookie : Option String := some (cookieOf ann 7)

/-- Ann's form token, of the seeded session 7. -/
def annCsrf : String := csrfOf ann 7

/-- A form of ann's, posted under her session. -/
def asAnn (route : Route Unit) (fields : List (String × String)) (arrived_ms : Nat := 0) :
    Http.Request :=
  formPost route (fields ++ [("csrf", annCsrf)]) annCookie (arrived_ms := arrived_ms)

/-- A bot's call of `route` under `/api`, with `token` and the JSON body `body`. -/
def apiCall {α β : Type} (route : Route α β) (a : α) (b : β) (token : String)
    (body : Option Json := none) : Http.Request :=
  request (Web.Routes.api route) a b
    (headers := ("authorization", s!"Bearer {token}") ::
      (body.map fun _ => ("content-type", "application/json")).toList)
    (body := (body.map (·.compress)).getD "")

/-- The API token of `name` at `generation`, made at `at_s`. -/
def tokenOf (name : Name) (generation : Int64) (at_s : Nat := 0) : String :=
  (Web.apiToken settings { generation := ⟨generation⟩, name } at_s).getD ""

/-- The JSON body of a response, decoded. -/
def jsonOf {α : Type} [FromJson α] (resp : Http.Response) : Option α :=
  (String.fromUTF8? resp.body).bind Json.ofText?

/-- The change number `n`, a literal. -/
def seqOf (n : Nat) (h : 0 ≤ Int64.ofNat n := by decide) : Seq := ⟨_, h⟩

/-- A bot's post body numbered `seq`. -/
def postBody (seq : Seq) (text : Body) : Json :=
  toJson ({ seq, text } : Web.PostBody)

open Lanes.Testing.Html in
/-- The error a form shows beside one of its fields (`Form.fieldError`), if any. -/
def errorIn (form : Element) : Option String :=
  ((Node.elementsAll form.children).find? (·.attr? "class" == some "error")).map (·.text)

open Lanes.Testing.Html in
/-- The value of the field `name` of a form. -/
def fieldIn (form : Element) (name : String) : Option String :=
  ((Node.elementsAll form.children).find? (·.attr? "name" == some name)).bind (·.attr? "value")

/-- The field `name` of the form of `r`'s page that submits to `route`. -/
def formField (r : Http.Response) (route : Route Unit) (name : String) : Option String :=
  (Lanes.Testing.Html.parse (Lanes.Testing.text r)).bind fun p =>
    (p.formFor? route ()).bind (fieldIn · name)

end Rookery.Check
