import Proofs.Domain

/-!
The axiom gate (rule 5.5): each headline theorem depends only on Lean's three standard axioms.
If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Chat.say_unseen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_unseen
