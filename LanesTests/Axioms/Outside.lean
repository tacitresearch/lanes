/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Outside/`. -/

-- Lanes.Outside.Idempotent
/-- info: 'Lanes.Idempotent.holds_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.holds_receive

/-- info: 'Lanes.Idempotent.holds_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.holds_answer

/-- info: 'Lanes.Idempotent.Holds.at_most_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.Holds.at_most_once

/-- info: 'Lanes.Idempotent.slotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Idempotent.slotted

/-- info: 'Lanes.Idempotent.Slotted.read' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Idempotent.Slotted.read

/-- info: 'Lanes.Idempotent.answer_repeat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Idempotent.answer_repeat

-- Lanes.Outside.ObjectStore
/-- info: 'Lanes.ObjectStore.sound_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.ObjectStore.sound_receive

/-- info: 'Lanes.ObjectStore.sound_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.ObjectStore.sound_answer

/-- info: 'Lanes.ObjectStore.held_receive' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.ObjectStore.held_receive

/-- info: 'Lanes.ObjectStore.held_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.ObjectStore.held_answer

-- Lanes.Outside.Events
/-- info: 'Lanes.Events.deliveries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Events.deliveries_le

-- Lanes.Outside.Effects.Basic
/-- info: 'Lanes.Effects.Lifecycle.reaches_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Lifecycle.reaches_terminal

/-- info: 'Lanes.Effects.Sound.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.receive

/-- info: 'Lanes.Effects.Sound.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.answer

/-- info: 'Lanes.Effects.Sound.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.event

/-- info: 'Lanes.Effects.Sound.shows_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.shows_answer

/-- info: 'Lanes.Effects.Sound.shows_event' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Effects.Sound.shows_event

-- Lanes.Outside.PubSub
/-- info: 'Lanes.PubSub.opening_answered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.opening_answered

/-- info: 'Lanes.PubSub.deliverable_shrinks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.deliverable_shrinks

/-- info: 'Lanes.PubSub.receive_deliverable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PubSub.receive_deliverable

-- Lanes.Outside.Cache
/-- info: 'Lanes.Cache.fill_unleased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cache.fill_unleased

-- Lanes.Lib.Environment
/-- info: 'Lanes.Environment.Reader.run_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_bind

/-- info: 'Lanes.Environment.Reader.run_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_congr

/-- info: 'Lanes.Environment.secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.secret_problems

/-- info: 'Lanes.Environment.field_secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.field_secret_problems
