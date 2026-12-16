/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Outside/`. -/

-- Lanes.Outside.Idempotent
lanes_gate [
  Lanes.Outside.Idempotent.holds_receive,
  Lanes.Outside.Idempotent.holds_answer,
  Lanes.Outside.Idempotent.Holds.at_most_once,
  Lanes.Outside.Idempotent.slotted,
  Lanes.Outside.Idempotent.Slotted.read,
  Lanes.Outside.Idempotent.answer_repeat,
  Lanes.Outside.Idempotent.serverWithExpiry_holds_receive,
  Lanes.Outside.Idempotent.serverWithExpiry_holds_inner,
  Lanes.Outside.Idempotent.expire_allows_duplicate,
  Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_receive,
  Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_answer,
  Lanes.Outside.Idempotent.serverWithExpiry_holdsFor_expire,
  Lanes.Outside.Idempotent.HoldsFor.at_most_once,
  Lanes.Outside.Idempotent.Timed.at_most_once,
  Lanes.Outside.Idempotent.Timed.guard_at_most_once,
  Lanes.Outside.Idempotent.Timed.kept_of_sent,
  Lanes.Outside.Idempotent.Timed.attempt_executes,
  Lanes.Outside.Idempotent.Timed.can_execute_once
]

-- Lanes.Outside.ObjectStore
lanes_gate [
  Lanes.Outside.ObjectStore.sound_receive,
  Lanes.Outside.ObjectStore.sound_answer,
  Lanes.Outside.ObjectStore.held_receive,
  Lanes.Outside.ObjectStore.held_answer
]

-- Lanes.Outside.Events
lanes_gate [Lanes.Outside.Events.deliveries_le]

-- Lanes.Outside.Effects.Basic
lanes_gate [
  Lanes.Outside.Resource.Lifecycle.reaches_terminal,
  Lanes.Outside.Resource.Sound.receive,
  Lanes.Outside.Resource.Sound.answer,
  Lanes.Outside.Resource.Sound.event,
  Lanes.Outside.Resource.Sound.shows_answer,
  Lanes.Outside.Resource.Sound.shows_event
]

-- Lanes.Outside.PubSub
lanes_gate [
  Lanes.Outside.PubSub.opening_answered,
  Lanes.Outside.PubSub.deliverable_shrinks,
  Lanes.Outside.PubSub.receive_deliverable
]

-- Lanes.Lib.Environment
lanes_gate [
  Lanes.Environment.Reader.run_bind,
  Lanes.Environment.Reader.run_congr,
  Lanes.Environment.secret_problems,
  Lanes.Environment.field_secret_problems,
  Lanes.Environment.Rule.parseWith_holds,
  Lanes.Environment.field_rules,
  Lanes.Environment.get_rules,
  Lanes.Environment.need_rules,
  Lanes.Environment.distinct_problems,
  Lanes.Environment.clashes_eq_nil,
  Lanes.Environment.pairOrNeither_ok
]

-- Lanes.Lib.Dotenv
lanes_gate [
  Lanes.Environment.Dotenv.unescape_escape,
  Lanes.Environment.Dotenv.parseLine_line,
  Lanes.Environment.Dotenv.get_append,
  Lanes.Environment.key?_problems,
  Lanes.Environment.key_problems,
  Lanes.Environment.secretBytes?_problems,
  Lanes.Environment.secretBytes_problems,
  Lanes.Environment.Reader.problems_eq_nil_iff,
  Lanes.Hmac.Key.of?_eq_some_iff,
  Lanes.Hmac.Key.of?_eq_none_iff
]

-- Lanes.Outside.Mail
lanes_gate [
  Lanes.Outside.Mail.sound_run,
  Lanes.Outside.Mail.delivered_was_sent,
  Lanes.Outside.Mail.rejected_disjoint_delivered,
  Lanes.Outside.Mail.at_most_once_queued,
  Lanes.Outside.Mail.deliveries_le
]
