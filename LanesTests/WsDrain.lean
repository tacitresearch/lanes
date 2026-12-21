/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proof.Gate
import Lanes.Web.Http.WsTopic

namespace LanesTests.WsDrain

open Lanes.Http.WsTopic

private theorem lookup_upsert (key : TopicKey) (t : ChangeTopic)
    (ts : List (TopicKey × ChangeTopic)) :
    (ChangeHub.mk (ChangeHub.upsertTopic key t ts)).topic? key = some t := by
  unfold ChangeHub.topic?
  induction ts with
  | nil => simp [ChangeHub.upsertTopic]
  | cons head tail ih =>
    rcases head with ⟨k, old⟩
    by_cases same : k = key
    · simp [ChangeHub.upsertTopic, same]
    · simp [ChangeHub.upsertTopic, same, ih]

/-- A poll consumes the entire queue once. Keeping the subscribers but clearing the queue
lets the server stop polling until another announcement arrives. -/
theorem drain_once (h : ChangeHub) (key : TopicKey) (t : ChangeTopic)
    (present : h.topic? key = some t) :
    let (next, taken) := h.drain key
    taken = t.queue ∧ next.topic? key = some { t with queue := .empty } := by
  simp [ChangeHub.drain, present, ChangeQueue.drain, ChangeQueue.empty, lookup_upsert]

end LanesTests.WsDrain

lanes_gate [LanesTests.WsDrain.drain_once]
