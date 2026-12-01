/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.All
import Tests.Oracle.Run

/-!
`lake exe lanesOracle [--cases N] [--seed S] [--record] [--shard I/N] [package…]`: Lanes's pure oracles
(`oracles/README.md`) against their references, which it builds or sets up first.
`--shard I/N` runs the `I`th of the `N` groups of `Tests.Oracle.shards`, from 1.
-/

def main (args : List String) : IO UInt32 :=
  Tests.Oracle.main "lanesOracle" "." Tests.Oracle.shards args
