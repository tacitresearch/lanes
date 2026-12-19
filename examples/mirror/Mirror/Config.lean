import Lanes
import Lanes.Services.S3

/-!
# Mirror configuration

What `mirror` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`), the bucket it serves and the credentials it reads it with, and the config of the
memory each instance keeps, its breaker and its cache (`MemConfig`, `memConfig` when unset).
-/

namespace Mirror

open Lanes

/-- What an instance's memory is configured with: when the breaker in front of the bucket opens,
and how many files the cache keeps and for how long. -/
structure MemConfig where
  breaker : Mem.Breaker.Config
  cache : Mem.Cache.Config
  deriving DecidableEq, Repr

/-- The config when the environment sets none (`Setup.memory`): the breaker opens after 3 calls in
a row the bucket did not answer, until 10 s after the last one's deadline; the cache keeps at most
64 files, the newest put, each for at most 30 s after it was read. -/
def memConfig : MemConfig :=
  { breaker := { failures := 3, open_ms := 10_000 }, cache := { capacity := 64, ttl_ms := 30_000 } }

/-- What `mirror` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  /-- The bucket the files are read from. -/
  bucket : S3.Bucket
  creds : SigV4.Credentials
  /-- The config of each instance's memory: its breaker and its cache. -/
  memory : MemConfig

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
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) }
    memory := {
      breaker := {
        failures := (← get "MIRROR_BREAKER_FAILURES" memConfig.breaker.failures
          (doc := "Calls in a row the bucket does not answer that open an instance's breaker.")
          (rules := [.within 1 100]))
        open_ms := (← get "MIRROR_BREAKER_OPEN_MS" memConfig.breaker.open_ms
          (doc := "How long an instance's breaker stays open after the last call's deadline, in ms.")
          (rules := [.within 1 600_000])) }
      cache := {
        capacity := (← get "MIRROR_CACHE_FILES" memConfig.cache.capacity
          (doc := "Most files an instance's cache keeps (each at most 64 KiB; 0 keeps none).")
          (rules := [.atMost 4096]))
        ttl_ms := (← get "MIRROR_CACHE_TTL_MS" memConfig.cache.ttl_ms
          (doc := "How long an instance's cache serves a file after it was read, in ms.")
          (rules := [.atMost 3_600_000])) } } }

end Mirror
