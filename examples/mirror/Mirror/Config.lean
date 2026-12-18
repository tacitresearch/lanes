import Lanes
import Lanes.Services.S3

/-!
# Mirror configuration

What `mirror` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`), and the bucket it serves and the credentials it reads it with. The memory each
instance keeps, its breaker and its cache, is fixed in the program (`Web.breakerConfig`,
`Web.cacheConfig`), since it is the application's `Mem.Of`.
-/

namespace Mirror

open Lanes

/-- What `mirror` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  /-- The bucket the files are read from. -/
  bucket : S3.Bucket
  creds : SigV4.Credentials

open Environment in
/-- The reader of `Setup`: `mirror --env-example` prints the variables it reads. The mirror has no
store, so it reads no `DATABASE_URL` and no `LANES_LIVE_KEY` (`App.Uses.server`). -/
def setup : Reader Setup := do
  let env ← App.envReader .server
  return {
    env
    bucket := {
      name := (← need "S3_BUCKET" (doc := "S3 bucket the files are read from."))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← need "AWS_ACCESS_KEY_ID" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) } }

end Mirror
