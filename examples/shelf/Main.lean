import Shelf.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`shelf [--memory] [port]`. Serves the file shelf with OAuth/OIDC sign-in and direct-to-S3
presigned uploads, running `migrations` and verifying `ShelfDb.schema` before listening.
-/

open Lanes Shelf

structure Setup where
  env : App.EnvConfig
  sessionKey : Secret
  oauthKey : Secret
  s3Bucket : String
  s3Region : String
  s3Host : String
  s3AccessKey : String
  s3SecretKey : Secret

open Environment in
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let sessionKey ← secret "SHELF_SESSION_KEY"
    (doc := "HMAC signing key for session cookies and CSRF tokens.")
  let oauthKey ← secret "SHELF_OAUTH_KEY"
    (doc := "HMAC signing key for OAuth callback state cookies.")
  let s3Bucket ← get "S3_BUCKET" "shelf" (doc := "S3 bucket name for uploaded files.")
  let s3Region ← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing.")
  let s3Host ← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")
  let s3AccessKey ← get "AWS_ACCESS_KEY_ID" "dev" (doc := "S3 access key ID.")
  let s3SecretKey ← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")
  return { env, sessionKey, oauthKey, s3Bucket, s3Region, s3Host, s3AccessKey, s3SecretKey }

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "shelf"
  let origin := s.env.origin.getD "http://127.0.0.1:8080"
  let bucket : S3.Bucket := { name := s.s3Bucket, region := s.s3Region, endpoint := { host := s.s3Host } }
  let creds : SigV4.Credentials := { accessKeyId := s.s3AccessKey, secretAccessKey := s.s3SecretKey }
  let signInCfg : OAuth.SignIn.Config :=
    { providers := []
      key := Hmac.Key.of s.oauthKey.reveal.toUTF8
      secure := origin.startsWith "https:" }
  let signIn ← OAuth.SignIn.start signInCfg
  let settings : Settings :=
    { keys := .of (.of s.sessionKey.reveal.toUTF8)
      origin
      bucket
      creds
      providers := [] }
  App.run
    { name := "shelf"
      migrations
      spec := spec {}
      router := fun origin => router { settings with origin } signInCfg {}
      call := performCall settings signIn
      stores := [Postgres.App.store, Sqlite.App.store]
      env := some s.env }
    args
