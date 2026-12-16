/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# `lanes_gate`

One-line axiom gate for proved declarations:

```lean
lanes_gate [MyApp.inv_preserved, MyApp.router_safe]
```

Checks that each listed identifier is written as its exact fully qualified declaration name
(preventing namespace shadowing or relative-name drift with `lanesReach`/`lanes lint`) and
resolves to a declaration whose transitive axiom dependencies lie entirely within Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Any `sorry`, custom axiom, or
compiler-trusted axiom (`Lean.ofReduceBool`, `Lean.trustCompiler`) fails elaboration with the
declaration name, the disallowed axioms, and the full actual axiom list.
-/

public section

/-- Verify that each listed declaration is written by its exact fully qualified name and depends
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
syntax (name := lanesGateCmd) "lanes_gate" "[" ident,+,? "]" : command

end

public meta section

namespace Lanes.Proof.Gate

open Lean Elab Command

/-- Lean's three standard foundational axioms permitted in axiom gates. -/
def standardAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def formatNames (names : Array Name) : String :=
  "[" ++ ", ".intercalate (names.toList.map toString) ++ "]"

@[command_elab lanesGateCmd]
def elabLanesGate : CommandElab := fun stx => do
  let `(lanesGateCmd| lanes_gate [ $[$ids:ident],* ]) := stx
    | throwUnsupportedSyntax
  for id in ids do
    try
      let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let written := id.getId
      let resolved := Lean.privateToUserName name
      if resolved != written then
        logErrorAt id m!"lanes_gate: `{written}` resolved to `{resolved}`; write the fully qualified declaration name `{resolved}`"
      else
        let axioms ← Lean.collectAxioms name
        let disallowed := axioms.filter fun ax => !standardAxioms.contains ax
        unless disallowed.isEmpty do
          logErrorAt id m!"lanes_gate: `{resolved}` depends on disallowed axiom(s): {formatNames disallowed} (actual axioms: {formatNames axioms})"
    catch e =>
      logException e

end Lanes.Proof.Gate

end
