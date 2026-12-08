/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Testing
import LanesTests.Shelf.Web
import Lanes.Services.S3.Testing

/-!
The shelf over HTTP, against the test kit's fake identity provider and fake S3, on the store in
memory, driven by its browser, then started again on the same store.
-/

namespace Shelf.EndToEnd

open Lanes Lanes.Http Lanes.Testing Std.Async

def origin : String := "http://shelf.test"

def alice : Testing.OAuth.User := { subject := "alice" }
def bob : Testing.OAuth.User := { subject := "bob" }

/-- Where a page's upload form posts, and its hidden fields, in order. -/
def uploadOf (page : Option Http.Response) : String × List (String × String) := Id.run do
  let some form := between page "<form id=\"upload\"" "</form>" | return ("", [])
  let url := ((form.splitOn "action=\"")[1]?.bind (·.splitOn "\"" |>.head?)).getD ""
  let fields := (form.splitOn "<input type=\"hidden\" name=\"").drop 1 |>.filterMap fun rest =>
    match rest.splitOn "\" value=\"" with
    | name :: value :: _ => some (name, (value.splitOn "\"").headD "")
    | _ => none
  return (url, fields)

/-- The id of the upload a page's form finishes: the store gave it, so the test reads it. -/
def fileOf (page : Option Http.Response) : String :=
  (between page "action=\"/files/" "/uploaded\"").getD ""

/-- The link of the first file on a page of the shelf. -/
def firstLink (page : Option Http.Response) : String :=
  (between page "<li><a href=\"" "\"").getD ""

def deployment (store : Testing.S3.Fake) (creds : SigV4.Credentials)
    (provider : Testing.OAuth.Fake) : Deployment :=
  { settings := { keys := .of (.of "the key of the test".toUTF8), origin, bucket := store.bucket, creds
                  providers := ["id"], length := ⟨1, 1024, by decide, by decide⟩ }
    server := { port := 0 }
    signIn := {
      providers := [(provider.oidc "id", provider.client origin "id")]
      key := Hmac.Key.of "shelf-test-oauth-key".toUTF8
      claimUsed := fun _ _ => pure true
      secure := false
      http := { timeout_ms := 5000 } } }

def flow (store : Testing.S3.Fake) (creds : SigV4.Credentials) (provider : Testing.OAuth.Fake) :
    Async (List (String × Bool)) := do
  let d := deployment store creds provider
  let rows ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok () ← rows.declareSchema ShelfDb.schema
    | return [("shelf: schema declared on the store in memory", false)]
  let store := rows.store ShelfDb String
  let .ok server ← start store d | return [("shelf: it starts on the store in memory", false)]
  let a ← Browser.new server.port origin
  let b ← Browser.new server.port origin
  let signedOut ← a.get []
  let _ ← Testing.OAuth.signIn a provider "id" alice
  let _ ← Testing.OAuth.signIn b provider "id" bob
  let shelf ← a.get []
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
  let forged ← a.post ["files", fileOf big, "uploaded"] [("csrf", (field big "csrf").getD "")]
    (headers := [(storedHeader, "2048")])
  server.stop
  let .ok again ← start store d
    | return [("shelf: it starts again on the same store in memory", false)]
  let a := a.at again.port
  let afterRestart ← a.get []
  let deleted ← a.submit afterRestart ["files", file, "delete"]
  let gone ← a.get []
  again.stop
  return [
    ("shelf: signed out, the shelf offers the sign-in", shows signedOut "Sign in with id"),
    ("shelf: a member signed in sees the shelf", shows shelf "Upload a file"),
    ("shelf: the store takes the file the form posts", status posted == 204),
    ("shelf: the store held it, so it is listed", status listed == 303),
    ("shelf: another member sees it, and the link gets its bytes",
      file != "" && shows seenByBob s!"File {file}" && shows seenByBob "12 bytes"
        && (fetched.map (·.body) == some "twelve bytes".toUTF8)),
    ("shelf: another member's delete is refused", status notTheirs == 403),
    ("shelf: the store refuses a file over the policy's size",
      Testing.S3.code tooLarge == "EntityTooLarge"),
    ("shelf: a file the store does not hold is not listed, whatever the browser says",
      status bigChecked == 409 && status forged == 409),
    ("shelf: the shelf is in the store: after a restart it is as it was",
      shows afterRestart s!"File {file}" && !shows afterRestart s!"File {fileOf big}"),
    ("shelf: its uploader deletes it", status deleted == 303 && !shows gone s!"File {file}") ]

def live : Async (List (String × Bool)) := do
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "shelf: the flow end to end" .openssl
  let creds : SigV4.Credentials := { accessKeyId := "AKIDTUTORIAL", secretAccessKey := ⟨"secret"⟩ }
  let store ← Testing.S3.Fake.start creds
  let provider ← Testing.OAuth.Fake.start
  let results ← try flow store creds provider
    finally
      store.stop
      provider.stop
  return results

end Shelf.EndToEnd
