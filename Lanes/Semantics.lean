module

public import Lanes
public import Lanes.Proofs
public import Lanes.Model
public import Lanes.Check
public import Lanes.Db.JobsContract

/-!
The Lanes proof layer: the unified verification kernel (`Lanes.Model`), model checker
(`Lanes.Check`), framework soundness theorems (`Lanes.Proofs`), and the jobs liveness contract
(`Lanes.Db.JobsContract`). Import this in proof files; executable application code imports `Lanes`
alone.
-/
