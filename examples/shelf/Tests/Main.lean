import Lanes.Check
import Lanes.Testing
import Lanes.Services.S3.Testing
import Shelf.Migrations
import Shelf.Serve

/-!
Model checks (good + seeded bug), migration schema check, what `main` builds for the origin it
serves at (`Setup.boot`), and end-to-end HTTP tests against
fake OIDC provider and fake S3 for `examples/shelf`.
-/

namespace Shelf.Tests

open Lanes Lanes.Db Lanes.Http Lanes.Check Lanes.Testing Std.Async

/-- A command the model runs, with what it answers as one type the checker can store. -/
inductive Ask where
  | begin (who : Member)
  | seen (who : Member) (file : Int64) (size : Option Nat)
  | delete (who : Member) (file : Int64)
  deriving DecidableEq, Repr, Hashable

inductive Said where
  | begun (a : Begun)
  | seen (a : Seen)
  | deleted (a : Deleted)
  deriving DecidableEq, Repr, Hashable

def Ask.run (h : CmdHandler ShelfDb ShelfError ShelfCmd) : Ask → ShelfTxn Said
  | .begin who => .begun <$> h.run (.begin who)
  | .seen who file size => .seen <$> h.run (.seen who file size)
  | .delete who file => .deleted <$> h.run (.delete who file)

abbrev St := Service.State (Nat × Ask) ShelfDb Unit (Db.Outcome ShelfError Said) Unit

instance : BEq St := instBEqOfDecidableEq

def holds (db : ShelfDb) (who : Member) (file : Int64) : Bool :=
  (db.uploads.get (who, file)).isSome

def begun (s : St) : Bool := s.results.contains ((1, .begin "alice"), .ok (.begun (.form 0)))

def after : Nat → List (Nat × Ask)
  | 1 => [(2, .seen "alice" 0 (some 5)), (3, .delete "bob" 0), (5, .begin "alice")]
  | 2 => [(4, .delete "alice" 0)]
  | _ => []

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy (config : Config) : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .delete _ file => do
      match (← DbM.liftQuery (onShelf config)).find? (·.id == file) with
      | some u =>
        let _ ← ShelfDb.uploadsRef.delete (u.owner, file)
        return .deleted
      | none => return .refused
    | cmd => (cmdHandler config).run cmd

def modelReport (handler : Config → CmdHandler ShelfDb ShelfError ShelfCmd) :=
  let app : Service.Setup (Nat × Ask) ShelfDb ShelfError Unit Unit (Db.Outcome ShelfError Said) Unit Empty :=
    { Service.transactions (·.2.run (handler { maxFiles := 1 })) ShelfDb.empty [(1, .begin "alice")] with
      follow := fun x _ => after x.1
      firstId := 0 }
  Check.search (Service.model app)
    [ .always "the shelf holds at most one upload" fun s => s.db.uploads.size ≤ 1,
      .sometimes "the shelf is full" fun s => s.results.any (·.2 == .ok (.begun .full)),
      .sometimes "a file is listed" fun s => s.db.uploads.rows.any (·.size.isSome),
      .always "only its uploader deletes a file" fun s =>
        holds s.db "alice" 0 || !begun s || s.results.any (·.1.1 == 2),
      .sometimes "a file is deleted" fun s => begun s && !holds s.db "alice" 0 ]
    { states_max := 10_000 }

def origin : String := "http://shelf.test"
def alice : Testing.OAuth.User := { subject := "alice" }
def bob : Testing.OAuth.User := { subject := "bob" }

def uploadOf (page : Option Http.Response) : String × List (String × String) := Id.run do
  let some form := between page "<form id=\"upload\"" "</form>" | return ("", [])
  let url := ((form.splitOn "action=\"")[1]?.bind (·.splitOn "\"" |>.head?)).getD ""
  let fields := (form.splitOn "<input type=\"hidden\" name=\"").drop 1 |>.filterMap fun rest =>
    match rest.splitOn "\" value=\"" with
    | name :: value :: _ => some (name, (value.splitOn "\"").headD "")
    | _ => none
  return (url, fields)

def fileOf (page : Option Http.Response) : String :=
  (between page "action=\"/files/" "/uploaded\"").getD ""

def firstLink (page : Option Http.Response) : String :=
  (between page "<li><a href=\"" "\"").getD ""

structure Deployment where
  settings : Settings
  config : Config := {}
  server : Http.ServerConfig
  signIn : OAuth.SignIn.Config

def start (store : Db.Store ShelfDb ShelfError) (d : Deployment) :
    Async (Except (List String) Http.Running) := do
  let signIn ← OAuth.SignIn.start d.signIn
  let opts : Http.RouterOptions ShelfCall ShelfReply := { call := performCall d.settings signIn }
  return .ok (← App.start (writes d.config) (router d.settings d.signIn d.config) store d.server
    (opts := opts))

def deployment (store : Testing.S3.Fake) (creds : SigV4.Credentials)
    (provider : Testing.OAuth.Fake) : Deployment :=
  { settings := { keys := .of (.of "the key of the test, thirty-two bytes or more of it".toUTF8), origin, bucket := store.bucket, creds
                  providers := [⟨"id", by decide⟩], length := ⟨1, 1024, by decide, by decide⟩ }
    server := { port := 0 }
    signIn := {
      providers := [(provider.oidc "id", provider.client origin "id")]
      key := Hmac.Key.of "shelf-test-oauth-key, thirty-two bytes or more of it".toUTF8
      secure := false
      http := { timeout_ms := 5000 } } }

def flow (store : Testing.S3.Fake) (creds : SigV4.Credentials) (provider : Testing.OAuth.Fake) :
    Async (List (String × Bool)) := do
  let d := deployment store creds provider
  let rows ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← rows.declareSchema ShelfDb.schema
    | return [("shelf: schema declared on the store in memory", false)]
  let dbStore := rows.store ShelfDb ShelfError
  let .ok server ← start dbStore d | return [("shelf: it starts on the store in memory", false)]
  let a ← Browser.new server.port origin
  let b ← Browser.new server.port origin
  let signedOut ← a.get []
  let css ← a.get ["style.css"]
  let js ← a.get ["upload.js"]
  let unauthedPost ← a.send Routes.begin () ()
  let _ ← Testing.OAuth.signIn a provider "id" alice
  let _ ← Testing.OAuth.signIn b provider "id" bob
  let shelf ← a.get []
  let badCsrf ← a.send Routes.begin () () [("csrf", "forged")]
  let form ← a.submit shelf ["files"]
  let (url, fields) := uploadOf form
  let posted ← Testing.S3.postForm url fields "twelve bytes".toUTF8
  let file := fileOf form
  let listed ← a.submit form ["files", file, "uploaded"]
  let seenByBob ← b.get []
  let fetched ← Testing.S3.follow (firstLink seenByBob) .get
  let notTheirs ← b.submit seenByBob ["files", file, "delete"]
  let big ← a.submit shelf ["files"]
  let (bigUrl, bigFields) := uploadOf big
  let tooLarge ← Testing.S3.postForm bigUrl bigFields (ByteArray.mk (Array.replicate 2048 0))
  let bigChecked ← a.submit big ["files", fileOf big, "uploaded"]
  server.stop
  let .ok again ← start dbStore d
    | return [("shelf: it starts again on the same store in memory", false)]
  let a := a.at again.port
  let afterRestart ← a.get []
  let deleted ← a.submit afterRestart ["files", file, "delete"]
  let gone ← a.get []
  again.stop
  return [
    ("shelf: signed out, the shelf links the sign-in and rejects unauthenticated POST with 303",
      shows signedOut "href=\"/sign-in/id\"" && shows signedOut "Sign in with id"
        && status unauthedPost == 303),
    ("shelf: GET /style.css and /upload.js serve the stylesheet and the script the pages link",
      status css == 200 && shows signedOut "href=\"/style.css\"" && shows css ".files"
        && status js == 200 && shows signedOut "src=\"/upload.js\"" && shows js "getElementById('uploaded')"),
    ("shelf: a member signed in sees the shelf, and router rejects forged CSRF with 403",
      shows shelf "Upload a file" && status badCsrf == 403),
    ("shelf: the store takes the file the form posts", status posted == 204),
    ("shelf: the store held it, so it is listed", status listed == 303),
    ("shelf: another member sees it, and the link gets its bytes",
      file != "" && shows seenByBob s!"File {file}" && shows seenByBob "12 bytes"
        && (fetched.map (·.body) == some "twelve bytes".toUTF8)),
    ("shelf: another member's delete is refused", status notTheirs == 403),
    ("shelf: the store refuses a file over the policy's size",
      Testing.S3.code tooLarge == "EntityTooLarge"),
    ("shelf: a file the store does not hold is not listed", status bigChecked == 409),
    ("shelf: the shelf is in the store: after a restart it is as it was",
      shows afterRestart s!"File {file}" && !shows afterRestart s!"File {fileOf big}"),
    ("shelf: its uploader deletes it", status deleted == 303 && !shows gone s!"File {file}") ]

def live : Async (List (String × Bool)) := do
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "shelf: the flow end to end" .openssl
  let creds : SigV4.Credentials := { accessKeyId := "AKIDTUTORIAL", secretAccessKey := ⟨"secret"⟩ }
  let store ← Testing.S3.Fake.start creds
  let provider ← Testing.OAuth.Fake.start
  try flow store creds provider
  finally
    store.stop
    provider.stop

def migrationsDeclared : Bool :=
  let made := migrations.foldl (fun s m => m.schema s) []
  made.length == ShelfDb.schema.length && ShelfDb.schema.all made.contains

/-- What `main` builds when started with `args` and no `LANES_ORIGIN`, with Google configured. -/
def bootOf (args : List String) (extra : Environment.Vars := [])
    (server : Http.ServerConfig := App.serverConfig) : Except String Boot :=
  let vars : Environment.Vars :=
    extra ++ [ ("SHELF_SESSION_KEY", "shelf-test-session-key, thirty-two bytes or more"),
      ("SHELF_OAUTH_KEY", "shelf-test-oauth-key, thirty-two bytes or more of it"),
      ("AWS_SECRET_ACCESS_KEY", "secret"),
      ("GOOGLE_CLIENT_ID", "id"), ("GOOGLE_CLIENT_SECRET", "secret") ]
  match Environment.read setup vars with
  | .ok s => s.boot server args
  | .error ps => .error ("; ".intercalate (ps.map (·.render)))

/-- Whether every part of `boot` that names an origin names `origin`. -/
def bootAt (origin : String) (boot : Except String Boot) : Bool :=
  match boot with
  | .ok b => b.settings.origin == origin && !b.signIn.providers.isEmpty
      && b.signIn.providers.all (·.2.redirect == s!"{origin}/sign-in/google/callback")
      && b.signIn.secure == Http.Origin.isSecure origin
  | .error _ => false

def bootTests : List (String × Bool) :=
  [ ("shelf: started on port 9000 it redirects sign-ins to port 9000, as it serves",
      bootAt "http://127.0.0.1:9000" (bootOf ["--memory", "9000"])
        && bootAt "http://127.0.0.1:8080" (bootOf ["--memory"])
        && bootAt "http://127.0.0.1:7000" (bootOf ["--memory"] [] { App.serverConfig with port := 7000 })),
    ("shelf: LANES_ORIGIN is the origin of the redirects, the settings and the cookies' Secure",
      bootAt "https://shelf.example" (bootOf ["9000"] [("LANES_ORIGIN", "https://shelf.example")])),
    ("shelf: a session key shorter than 32 bytes is refused without being shown",
      match bootOf [] [("SHELF_SESSION_KEY", "dev-session")] with
      | .error why => why == "SHELF_SESSION_KEY: shorter than 32 bytes (a secret, not shown)"
      | .ok _ => false),
    ("shelf: a client id without its secret, or a secret without its id, is refused, naming the one unset",
      let half (v : String × String) (unset : String) := match bootOf [] [v] with
        | .error why => why == s!"{unset}: set with {v.1}, or neither"
        | .ok _ => false
      half ("GITHUB_CLIENT_ID", "id") "GITHUB_CLIENT_SECRET"
        && half ("GITHUB_CLIENT_SECRET", "secret") "GITHUB_CLIENT_ID"),
    ("shelf: with neither key set, each is named unset and no clash is said",
      match Environment.read setup [("AWS_SECRET_ACCESS_KEY", "secret")] with
      | .error ps => ps.map (·.render) == ["SHELF_SESSION_KEY is not set", "SHELF_OAUTH_KEY is not set"]
      | .ok _ => false),
    ("shelf: an OAuth key the same as the session key is refused without either being shown",
      let same := "shelf-test-session-key, thirty-two bytes or more"
      match bootOf [] [("SHELF_OAUTH_KEY", same)] with
      | .error why => why == "SHELF_OAUTH_KEY: the same as SHELF_SESSION_KEY: they must differ"
      | .ok _ => false),
    ("shelf: a provider whose name is no path segment is refused, and one with both variables is read",
      let read (name : String) :=
        Environment.read (client? { Oidc.Google.provider with name } "P")
          [("P_CLIENT_ID", "id"), ("P_CLIENT_SECRET", "secret")]
      (match read "a/b" with
        | .error ps => ps.any (·.render.startsWith "P_CLIENT_ID: ")
        | .ok _ => false)
        && (match read "google" with
          | .ok (some c) => c.name.text == "google" && c.id == "id"
          | _ => false)),
    ("shelf: an upload whose drawn id is taken is answered 503, to try again",
      (refused .idTaken).status == 503) ]

end Shelf.Tests

open Lanes.Testing Shelf.Tests in
def main (args : List String) : IO UInt32 := do
  let fixed := modelReport Shelf.cmdHandler
  let seeded := modelReport buggy
  let liveResults ← live.block
  report args <|
    [ ← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]
    , Result.check "shelf: model check passes (bounded uploads, owner-only delete)" fixed
    ] ++ Result.tests (
      [ ("shelf: seeded cross-user delete bug is caught by the model checker", !seeded.passed)
      , ("shelf: pinned migrations produce ShelfDb.schema", migrationsDeclared)
      ] ++ bootTests ++ liveResults)
