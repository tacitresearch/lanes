/-! A served program with a function its replacement left behind (`LanesReach/Main.lean`, `--fixture`). -/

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

def serve (n : Nat) : Nat := runSql (loop ⟨0⟩ n)

end LanesReach.Fixture
