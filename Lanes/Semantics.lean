module

public import Lanes
public import Lanes.Proofs
public import Lanes.Model
public import Lanes.Check

/-!
The Lanes proof layer: the unified verification kernel (`Lanes.Model`), model checker
(`Lanes.Check`), and framework soundness theorems (`Lanes.Proofs`). Import this in proof files;
executable application code imports `Lanes` alone.
-/
