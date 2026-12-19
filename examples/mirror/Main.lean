import Mirror.Serve

/-!
`mirror [port]`: serves the files of `S3_BUCKET` at `/f/<name>`, with no database
(`Db.Choice.none`: no `--memory` and no `DATABASE_URL`). `mirror --env-example` prints the
variables it reads.
-/

open Lanes Mirror

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "mirror" args
  App.run (Serve.app s) args
