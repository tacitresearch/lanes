import Lanes.Semantics
import Chat.Domain

/-! Proofs that need the proof layer. Nothing executable imports this file. -/

namespace Chat

open Lanes Lanes.Db

/-- A line said leaves the numbered lines, which the page's live route reads, as they were: it is
shown only once the sequencer numbers it. -/
theorem say_unseen (c : Handler.Ctx 1) (line : Line) (db : Db) :
    (handler.txnAt c (.say line)).wp
      (fun _ db' => db'.rows messages.numberedTable.name = db.rows messages.numberedTable.name) db := by
  simp only [handler, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_pure]
  exact messages.wp_insert_other_table c { id := c.id 0, body := line.val } (by decide) db

end Chat
