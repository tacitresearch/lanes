/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
Extensible `simp` attributes for `db_wp` weakest-precondition unfolding (`@[db_wp_simps]`) and `db_frame` table-map framing (`@[db_frame_simps]`).

Use it to teach `db_wp` a lemma about an application's own operation: tag it `@[db_wp_simps]`.
Instead of: unfolding `DbM` or a library operation by hand in a proof.
-/

public section

register_simp_attr db_wp_simps

register_simp_attr db_frame_simps
