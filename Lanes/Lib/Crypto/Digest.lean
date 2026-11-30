/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Digits

/-! The SHA-256 of a text in lowercase hex: what a store records of each migration it ran (`Db.Migration.plan`). -/

@[expose] public section

namespace Lanes

def Sha256.hexOf (text : String) : String := Bytes.hex (Sha256.hash text.toUTF8)

end Lanes
