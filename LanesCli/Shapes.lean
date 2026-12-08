/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Seams

/-!
`shapes`: the names of shapes the v0.1 cleanup deletes (issue #942) may only become fewer. Each
name is counted across the tree, so moving code between files changes nothing.
-/

namespace Lanes.Cli.Shapes

def identifiers : List String :=
  ["BgCmd", "bgManager", "poolRunners", "Session.exec", "serveDispatch", "Cores.Behind",
    "Cores.Dispatch", "Place.lost", "Behind.turn", "Model.Outside", "ofOutside", "RouteEff.lower",
    "Loopback.evalEff", "Program.perform", "WsAction", "Effect.Router"]

/-- Whether a file, by its path from the root, is counted. -/
def inScope (relative : String) : Bool :=
  relative == "Lanes.lean" || relative.startsWith "Lanes/" || relative.startsWith "LanesTests/"
    || relative.startsWith "examples/"

/-- A character that continues a name on its left or its right; a `.` before a dotted name is a
namespace, and one after it a field. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!' || c.toNat > 127

/-- The lines, from 1, of each whole occurrence of `name` in `text`, once per occurrence. -/
def occurrences (name text : String) : List Nat := Id.run do
  let mut found := #[]
  for (line, k) in (text.splitOn "\n").zipIdx do
    let pieces := line.splitOn name
    for (piece, j) in pieces.zipIdx do
      if j + 1 == pieces.length then continue
      let before := piece.back
      let after := (pieces[j + 1]?.getD "").front
      let leftOk := piece.isEmpty || !nameChar before
      let rightOk := (pieces[j + 1]?.getD "").isEmpty || !nameChar after
      if leftOk && rightOk then found := found.push (k + 1)
  return found.toList

/-- `name count` lines: the occurrences each name may have across the tree. `lanes lint --fix`
lowers a count, drops a name at zero, and never raises one; it reaches zero before v0.1. -/
def baselinePath : String := "LanesCli/shapes-baseline.txt"

end Lanes.Cli.Shapes
