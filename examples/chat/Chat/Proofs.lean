import Lanes.Semantics
import Chat.Chat

/-! Proofs that need the proof layer. Nothing executable imports this file. -/

namespace Chat

open Lanes Lanes.Db

/-- A line said leaves the numbered lines, which the page's live route reads, as they were: it is
shown only once the sequencer numbers it. -/
theorem say_unseen (c : Handler.Ctx 1) (line : Line) (db : Db) :
    (handler.txnAt c (.say line)).wp
      (fun _ db' => db'.rows messages.numberedTable.name = db.rows messages.numberedTable.name) db := by
  txn_wp [handler, Sequenced.insert]
  split
  · trivial
  · intro b db' happ
    split
    · rw [Op.rows_apply _ happ]
      split
      · next hc => exact absurd hc.2 (by simp [Op.table, Sequenced.numberedTable, Sequenced.staged, Sequenced.stagedTable, messages, lines])
      · rfl
    · trivial

end Chat
