module

import Demonstrandum.Semantics.Exits
import Demonstrandum.Security.Spec.World
import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-! The probability library's rule for two handlers applies to two worlds of one interface,
under a process with exits: the exits are taken out first, then the rule is the library's,
unchanged. -/

namespace DemonstrandumTests.Security.Coupling

open Demonstrandum Quod.Datum OracleSpec OracleComp
open OracleComp.ProgramLogic.Relational

example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (provides : List OperationKey)
    (left right : World I provides) (relation : left.State → right.State → Prop) {α : Type}
    (process : ProcessOver I provides α)
    (perOperation : ∀ (operation : (restrict I (within provides)).Domain) (first : left.State)
      (second : right.State), relation first second →
        RelTriple ((left.handler operation).run first) ((right.handler operation).run second)
          (fun one other => one.1 = other.1 ∧ relation one.2 other.2))
    (first : left.State) (second : right.State) (start : relation first second) :
    RelTriple ((simulateQ (withExits left.handler) process).run.run first)
      ((simulateQ (withExits right.handler) process).run.run second)
      (fun one other => one.1 = other.1 ∧ relation one.2 other.2) := by
  rw [withExits_factor left.handler, withExits_factor right.handler]
  exact relTriple_simulateQ_run left.handler right.handler relation _ perOperation first second
    start

end DemonstrandumTests.Security.Coupling
