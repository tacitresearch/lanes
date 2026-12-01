/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Footprint

/-! # Versions: the commits a read saw, as a snapshot of commit ids, and a query's answer with the spans it read -/

@[expose] public section

namespace Lanes.Db

/-- The commits a read saw: every commit below `xmin`, and those below `xmax` not in `xip`. -/
structure Version where
  xmin : Nat
  xmax : Nat
  /-- In progress when the read began, each between `xmin` and `xmax`. -/
  xip : List Nat := []
  deriving DecidableEq, Repr, Hashable

namespace Version

/-- After the commits numbered 1 to `n`, one after another, as a store in one process numbers them. -/
def ofCount (n : Nat) : Version := { xmin := n + 1, xmax := n + 1 }

def sees (v : Version) (k : Nat) : Bool := k < v.xmax && (k < v.xmin || !v.xip.contains k)

/-- Whether `v` saw every commit `w` saw. Commits between the two `xmax` must all be in progress for
`w`, so there are at most as many as `w.xip` holds. -/
def atLeast (v w : Version) : Bool :=
  (w.xmax ≤ v.xmax || (w.xmin ≤ v.xmax && w.xmax - v.xmax ≤ w.xip.length &&
      (List.range (w.xmax - v.xmax)).all fun i => w.xip.contains (v.xmax + i)))
    && v.xip.all (!w.sees ·)

end Version

def Span.table : Span → String
  | .key t _ | .range t _ => t

/-- The query, answering also the spans it read. -/
def Query.withReads {α : Type} : Query α → Query (α × List Span)
  | .pure a => .pure (a, [])
  | .abort why => .abort why
  | .read r k => .read r fun x => (fun (a, spans) => (a, r.span :: spans)) <$> (k x).withReads

end Lanes.Db
