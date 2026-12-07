/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Outside/`. -/

-- Lanes.Outside.Basic
/-- info: 'Lanes.Model.Outside.after_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.after_invariant

/-- info: 'Lanes.Outside.after_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.after_both

/-- info: 'Lanes.Model.Outside.run_induction' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.run_induction

-- Lanes.Outside.Rpc
/-- info: 'Lanes.Rpc.allow_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Rpc.allow_answer

/-- info: 'Lanes.Rpc.server_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Rpc.server_invariant

/-- info: 'Lanes.Rpc.answered_le_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Rpc.answered_le_called

/-- info: 'Lanes.Rpc.outside_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Rpc.outside_read

-- Lanes.Outside.Idempotent
/-- info: 'Lanes.Idempotent.keys_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.keys_nodup

/-- info: 'Lanes.Idempotent.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.at_most_once

/-- info: 'Lanes.Idempotent.Holds.at_most_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.Holds.at_most_once

/-- info: 'Lanes.Idempotent.slotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.slotted

/-- info: 'Lanes.Idempotent.Slotted.read' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Idempotent.Slotted.read

/-- info: 'Lanes.Idempotent.answer_repeat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Idempotent.answer_repeat

-- Lanes.Outside.ObjectStore
/-- info: 'Lanes.ObjectStore.read_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.ObjectStore.read_sent

/-- info: 'Lanes.ObjectStore.held_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.ObjectStore.held_sent

-- Lanes.Outside.Events
/-- info: 'Lanes.Events.deliveries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Events.deliveries_le

-- Lanes.Outside.Effects.Basic
/-- info: 'Lanes.Effects.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.at_most_once

/-- info: 'Lanes.Effects.Lifecycle.reaches_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Lifecycle.reaches_terminal

/-- info: 'Lanes.Effects.sound_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.sound_after

/-- info: 'Lanes.Effects.Sound.allow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.allow

/-- info: 'Lanes.Effects.Sound.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.observe

/-- info: 'Lanes.Effects.Sound.shows_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.shows_reply

/-- info: 'Lanes.Effects.Sound.shows_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.shows_report

/-- info: 'Lanes.Effects.allow_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.allow_requests

/-- info: 'Lanes.Effects.observe_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.observe_routes

-- Lanes.Outside.Clock
/-- info: 'Lanes.Clock.outside_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Clock.outside_ge

/-- info: 'Lanes.Clock.wall_latest_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Clock.wall_latest_le

/-- info: 'Lanes.Clock.wall_back_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Clock.wall_back_le

-- Lanes.Outside.PubSub

/-- info: 'Lanes.PubSub.delivered_sent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.delivered_sent

/-- info: 'Lanes.PubSub.opening_answered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.opening_answered

/-- info: 'Lanes.PubSub.deliverable_shrinks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.deliverable_shrinks

/-- info: 'Lanes.PubSub.receive_deliverable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.receive_deliverable

-- Lanes.Outside.Cache
/-- info: 'Lanes.Cache.fill_unleased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cache.fill_unleased

/-- info: 'Lanes.Cache.read_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cache.read_sent

-- Lanes.Lib.Environment
/-- info: 'Lanes.Environment.Reader.run_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_bind

/-- info: 'Lanes.Environment.Reader.run_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_congr

/-- info: 'Lanes.Environment.secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.secret_problems

/-- info: 'Lanes.Environment.field_secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.field_secret_problems
