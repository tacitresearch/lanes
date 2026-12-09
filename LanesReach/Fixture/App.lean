module

/-! A served library with a function its replacement left behind (`LanesReach/Main.lean`, `--fixture`). -/

@[expose] public section

namespace LanesReach.Fixture

structure State where
  count : Nat

/-- What ran before `stepTyped` replaced it. -/
def step (s : State) (n : Nat) : State := { count := s.count + n }

def stepTyped (s : State) (n : Fin 10) : State := { count := s.count + n.val }

/-- A reference semantics that never runs; `runSql` does. -/
def run (s : State) : Nat := s.count

def runSql (s : State) : Nat := s.count + 0

def Small (s : State) : Prop := s.count < 100

/-- Nothing names it. -/
def forgotten (n : Nat) : Nat := n + 1

def loop (s : State) : Nat → State
  | 0 => s
  | n + 1 => loop (stepTyped s 1) n

def sent (n : Nat) : Nat := n * 2

/-- The server does not call it; the application, `LanesReach/Fixture/Site.lean`, does. -/
def client (n : Nat) : Nat := sent n

def behindPartial (n : Nat) : Nat := n

private def pump (n : Nat) : Nat := Id.run do
  let mut k := n
  repeat
    if k == 0 then return behindPartial 0
    k := k - 1
  return 0

@[no_expose] def hiddenStep (n : Nat) : Nat := pump n

def serve (n : Nat) : Nat := runSql (loop ⟨hiddenStep 0⟩ n)

end LanesReach.Fixture
