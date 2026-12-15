/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Outside/`. -/

-- Lanes.Outside.Idempotent
/-- info: 'Lanes.Outside.Idempotent.holds_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.holds_receive

/-- info: 'Lanes.Outside.Idempotent.holds_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.holds_answer

/-- info: 'Lanes.Outside.Idempotent.Holds.at_most_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Holds.at_most_once

/-- info: 'Lanes.Outside.Idempotent.slotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.slotted

/-- info: 'Lanes.Outside.Idempotent.Slotted.read' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Slotted.read

/-- info: 'Lanes.Outside.Idempotent.answer_repeat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.answer_repeat

/-- info: 'Lanes.Outside.Idempotent.serverWithExpiry_holds_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.serverWithExpiry_holds_receive

/-- info: 'Lanes.Outside.Idempotent.serverWithExpiry_holds_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.serverWithExpiry_holds_inner

/-- info: 'Lanes.Outside.Idempotent.expire_allows_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.expire_allows_duplicate

/-- info: 'Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_receive

/-- info: 'Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_answer

/-- info: 'Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_expire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_expire

/-- info: 'Lanes.Outside.Idempotent.HoldsFor.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.HoldsFor.at_most_once

/-- info: 'Lanes.Outside.Idempotent.Timed.at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Timed.at_most_once

/-- info: 'Lanes.Outside.Idempotent.Timed.guard_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Timed.guard_at_most_once

/-- info: 'Lanes.Outside.Idempotent.Timed.kept_of_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Timed.kept_of_sent

/-- info: 'Lanes.Outside.Idempotent.Timed.attempt_executes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Timed.attempt_executes

/-- info: 'Lanes.Outside.Idempotent.Timed.can_execute_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Idempotent.Timed.can_execute_once

-- Lanes.Outside.ObjectStore
/-- info: 'Lanes.Outside.ObjectStore.sound_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.ObjectStore.sound_receive

/-- info: 'Lanes.Outside.ObjectStore.sound_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.ObjectStore.sound_answer

/-- info: 'Lanes.Outside.ObjectStore.held_receive' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Outside.ObjectStore.held_receive

/-- info: 'Lanes.Outside.ObjectStore.held_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.ObjectStore.held_answer

-- Lanes.Outside.Events
/-- info: 'Lanes.Outside.Events.deliveries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Events.deliveries_le

-- Lanes.Outside.Effects.Basic
/-- info: 'Lanes.Outside.Resource.Lifecycle.reaches_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Lifecycle.reaches_terminal

/-- info: 'Lanes.Outside.Resource.Sound.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Sound.receive

/-- info: 'Lanes.Outside.Resource.Sound.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Sound.answer

/-- info: 'Lanes.Outside.Resource.Sound.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Sound.event

/-- info: 'Lanes.Outside.Resource.Sound.shows_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Sound.shows_answer

/-- info: 'Lanes.Outside.Resource.Sound.shows_event' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Outside.Resource.Sound.shows_event

-- Lanes.Outside.PubSub
/-- info: 'Lanes.Outside.PubSub.opening_answered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.PubSub.opening_answered

/-- info: 'Lanes.Outside.PubSub.deliverable_shrinks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.PubSub.deliverable_shrinks

/-- info: 'Lanes.Outside.PubSub.receive_deliverable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.PubSub.receive_deliverable

-- Lanes.Lib.Environment
/-- info: 'Lanes.Environment.Reader.run_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_bind

/-- info: 'Lanes.Environment.Reader.run_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.run_congr

/-- info: 'Lanes.Environment.secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.secret_problems

/-- info: 'Lanes.Environment.field_secret_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.field_secret_problems

/-- info: 'Lanes.Environment.Rule.parseWith_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Rule.parseWith_holds

/-- info: 'Lanes.Environment.field_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.field_rules

/-- info: 'Lanes.Environment.get_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.get_rules

/-- info: 'Lanes.Environment.need_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.need_rules

/-- info: 'Lanes.Environment.distinct_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.distinct_problems

/-- info: 'Lanes.Environment.clashes_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.clashes_eq_nil

/-- info: 'Lanes.Environment.pairOrNeither_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.pairOrNeither_ok

-- Lanes.Lib.Dotenv
/-- info: 'Lanes.Environment.Dotenv.unescape_escape' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Environment.Dotenv.unescape_escape

/-- info: 'Lanes.Environment.Dotenv.parseLine_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Dotenv.parseLine_line

/-- info: 'Lanes.Environment.Dotenv.get_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Dotenv.get_append

/-- info: 'Lanes.Environment.key?_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.key?_problems

/-- info: 'Lanes.Environment.key_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.key_problems

/-- info: 'Lanes.Environment.secretBytes?_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.secretBytes?_problems

/-- info: 'Lanes.Environment.secretBytes_problems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.secretBytes_problems

/-- info: 'Lanes.Environment.Reader.problems_eq_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Environment.Reader.problems_eq_nil_iff

/-- info: 'Lanes.Hmac.Key.of?_eq_some_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Hmac.Key.of?_eq_some_iff

/-- info: 'Lanes.Hmac.Key.of?_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hmac.Key.of?_eq_none_iff

-- Lanes.Outside.Mail
/-- info: 'Lanes.Outside.Mail.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Mail.sound_run

/-- info: 'Lanes.Outside.Mail.delivered_was_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Mail.delivered_was_sent

/-- info: 'Lanes.Outside.Mail.rejected_disjoint_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Mail.rejected_disjoint_delivered

/-- info: 'Lanes.Outside.Mail.at_most_once_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Mail.at_most_once_queued

/-- info: 'Lanes.Outside.Mail.deliveries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Outside.Mail.deliveries_le
