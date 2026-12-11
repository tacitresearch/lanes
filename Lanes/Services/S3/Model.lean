/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Basic
public import Lanes.Outside.ObjectStore

/-! Projection of S3 `Op` and `Answer` into the `Lanes.Outside.ObjectStore` model. -/

@[expose] public section

namespace Lanes.S3

/-- The request `op` is in `Lanes.Outside.ObjectStore`'s model, for the operations it has: a
conditional put, ranged get, and listing are not in it. -/
def Op.modelled : Op → Option (Outside.ObjectStore.Request String ByteArray)
  | .put key body _ false => some (.put key.val body)
  | .get key none => some (.get key.val)
  | .head key false => some (.head key.val)
  | .delete key => some (.delete key.val)
  | _ => none

def Answer.modelled : Answer → Option (Outside.ObjectStore.Answer ByteArray)
  | .stored _ => some .stored
  | .object _ body => some (.found body)
  | .found _ => some .present
  | .missing => some .missing
  | .deleted => some .deleted
  | .refused .. | .unreadable => some .refused
  | _ => none

end Lanes.S3
