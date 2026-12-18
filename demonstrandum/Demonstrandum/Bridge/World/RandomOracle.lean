module

public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# One operation at a random oracle port
-/

namespace Demonstrandum.Ideal.Port

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey} {X Y : Type}

/-- The entire cache transition, including a possible hit. -/
theorem answer [DecidableEq X] [SampleableType Y] (port : Port I keys X Y)
    (op : {o : Operation I // within keys o = true}) (cache : (X →ₒ Y).QueryCache) :
    (port.world.handler op).run cache =
      (fun result => (cast (port.project op).property result.1, result.2)) <$>
        ((X →ₒ Y).randomOracle (port.project op).val).run cache := by
  simp [Port.world, Port.lens, Lens.world, map_eq_bind_pure_comp, simulateQ_bind,
    StateT.run_bind]
  rfl

end

end Demonstrandum.Ideal.Port
