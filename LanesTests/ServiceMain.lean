/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.All

/-!
`lake exe lanesServiceOracle [--record] [oracle…]`: Lanes's service oracles (`oracles/README.md`)
against the services `LANES_MOTO` and `LANES_POSTGRES` name; each fails
when its variable is not set. `oracles/moto/run.sh` and `oracles/postgres/run.sh` start a
service, run them and stop it.
-/

def main (args : List String) : IO UInt32 :=
  LanesTests.Oracle.Service.main "lanesServiceOracle" "." LanesTests.Oracle.Service.oracles args
