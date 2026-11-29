/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres

/-! One attempt of a transaction on a connection, as a value: where it is, and what it does
when the reply to what it sent arrives. It is `Postgres.Typed.attempt` and `operations`
(`Lanes/Services/Postgres/IO/Db.lean`) with the wait between two round trips taken out: the
transaction's continuation is kept in `Stage.op`, and `Stage.next` resumes it. -/

namespace PerCore

open Lanes Lanes.Db Lanes.Postgres

/-- What an attempt waits for. -/
inductive Stage (A : Type) where
  /-- The reply to the statement of `o`, which `k` takes. -/
  | op (o : Op) (k : o.Ret → Txn A)
  /-- The reply to `COMMIT`, of a transaction that answered `a`. -/
  | commit (a : A)
  /-- The reply to `ROLLBACK`, of an attempt that ended so. -/
  | rollback (ended : Attempt A)

inductive Next (A : Type) where
  | send (request : Request) (stage : Stage A)
  | done (attempt : Attempt A)

namespace Stage

variable {A : Type}

/-- An attempt that did not commit: one on a connection still open is rolled back. -/
def stopped (ended : Attempt A) : Next A :=
  match ended with
  | .dropped => .done .dropped
  | ended => .send .rollback (.rollback ended)

/-- What is left of the transaction is sent an operation at a time, then `COMMIT`. -/
def advance : Txn A → Next A
  | .pure a => .send .commit (.commit a)
  | .abort why => stopped (.aborted why)
  | .op o k =>
    if o.valid then .send (.statement (Sql.statement o)) (.op o k)
    else stopped (.aborted s!"an operation on {o.table.name} that the schema does not admit")

def next : Stage A → Reply → Next A
  | .op o k, reply =>
    match Sql.reply o reply with
    | .ok ret => advance (k ret)
    | .error ended => stopped ended
  | .commit a, reply => .done (Sql.committed a reply)
  | .rollback ended, _ => .done ended

end Stage

end PerCore
