module

public import Demonstrandum.Statement.Registry
public import Demonstrandum.Bridge.Safety
import Demonstrandum.Semantics.Checked.Reads

/-!
# What the coverage of a goal fixes

A model covers a goal only where the generated programs are code that it runs at the scheme's
naturals: checked, at as many naturals as they take, with their operations among its services.
So, where the generated verifier reads the world's table rightly (`Execution.readsRightly`: it
makes no handle, or its operations hold no query of a kind), no run of it at values that read
at its parameters ends with a fault, and the generated prover, where the goal runs it and it
reads the table rightly, never faults and gives a value of its result type: the player owes no
proof of access, and the honest prover none of its result. Coverage does not fix the condition:
it keeps the model's own services off the operations of a kind, but it routes the code's
queries of a kind to the table, and a verifier that runs a stage under a package that makes
handles of a kind may also ask the world's table at another. A covered goal also has a game
whose player type is inhabited at every budget: no bound holds because no player exists.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {scheme : CheckedScheme} {position : Fin scheme.goals.length}
  {deployments : Deployments}

/-- A run of code that the model runs at the naturals and that reads the world's table rightly,
at values that read at its parameters and hold no handle, ends with a value of its result type
or a verdict. -/
theorem Model.valid_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) (initial : m.world.State)
    {final : m.world.State} {result : Except Ending (Val m.interpretation.carrier)}
    (hit : (result, final) ∈ support ((m.runs code naturals args).run initial)) :
    Execution.ValidResult (Reads m.interpretation (code.signature.result.eval naturals [] []))
      result := by
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at runs
  exact Execution.validResult_of_check m.services initial statement code runs.1.1 rightly
    naturals args runs.1.2 types plain runs.2 hit

/-- No run of code that the model runs at the naturals and that reads the world's table rightly
ends with a fault. -/
theorem Model.no_fault_of_runsCode (m : Model v) {statement : Bool} {naturals : List Nat}
    {code : Resolved} (runs : m.runsCode statement naturals code = true)
    (rightly : Execution.readsRightly code = true)
    (args : List (Val m.interpretation.carrier))
    (types : ReadsAll m.interpretation (parametersAt code naturals) args)
    (plain : Val.anyHoldsHandle args = false) (initial final : m.world.State) :
    (.error .fault, final) ∉ support ((m.runs code naturals args).run initial) :=
  fun hit => m.valid_of_runsCode runs rightly args types plain initial hit rfl

/-- The parts of the coverage of a goal that the laws below read. -/
private theorem parts_of_covers (m : Model v)
    (covered : m.covers deployments scheme position = true) :
    (scheme.verifier v deployments).any (m.runsCode false scheme.naturals) = true ∧
      (scheme.inputs v deployments).isSome = true ∧
      (scheme.goals[position].property != Property.completeness ||
        ((scheme.proverInputs v deployments).isSome &&
          (scheme.prover v deployments).any (m.runsCode false scheme.naturals))) = true := by
  simp only [Model.covers, Bool.and_eq_true] at covered
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, verifying⟩, _⟩, _⟩, inputs⟩, proving⟩, _⟩, _⟩, _⟩, _⟩ := covered
  exact ⟨verifying, inputs, proving⟩

/-- **The verifier of a covered goal does not fault**: the generated verifier is code that the
model runs, so where it reads the world's table rightly, no run of it at values that read at
its parameters and hold no handle ends with a fault, in any state of the world. -/
theorem Model.verifier_safe_of_covered (m : Model v)
    (covered : m.covers deployments scheme position = true) :
    ∃ verify, scheme.verifier v deployments = some verify ∧
      (Execution.readsRightly verify = true → ∀ (args : List (Val m.interpretation.carrier)),
        ReadsAll m.interpretation (parametersAt verify scheme.naturals) args →
        Val.anyHoldsHandle args = false → ∀ initial final : m.world.State,
        (.error .fault, final) ∉ support ((m.runs verify scheme.naturals args).run initial)) := by
  obtain ⟨verifying, -, -⟩ := parts_of_covers m covered
  obtain ⟨verify, generated, runs⟩ := (Option.any_eq_true _ _).mp verifying
  exact ⟨verify, generated, fun rightly args types plain initial final =>
    m.no_fault_of_runsCode runs rightly args types plain initial final⟩

/-- **The prover of a covered goal of completeness does not fault**: the generated prover is
code that the model runs, so where it reads the world's table rightly, a run of it at values
that read at its parameters and hold no handle ends with a value of its result type or a
verdict. -/
theorem Model.honest_safe_of_covered (m : Model v)
    (covered : m.covers deployments scheme position = true)
    (complete : scheme.goals[position].property = Property.completeness) :
    ∃ prove, scheme.prover v deployments = some prove ∧
      (Execution.readsRightly prove = true → ∀ (args : List (Val m.interpretation.carrier)),
        ReadsAll m.interpretation (parametersAt prove scheme.naturals) args →
        Val.anyHoldsHandle args = false → ∀ (initial next : m.world.State)
          (result : Except Ending (Val m.interpretation.carrier)),
        (result, next) ∈ support ((m.runs prove scheme.naturals args).run initial) →
        Execution.ValidResult
          (Reads m.interpretation (prove.signature.result.eval scheme.naturals [] [])) result) := by
  obtain ⟨-, -, proving⟩ := parts_of_covers m covered
  rw [complete] at proving
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at proving
  obtain ⟨prove, generated, runs⟩ := (Option.any_eq_true _ _).mp proving.2
  exact ⟨prove, generated, fun rightly args types plain initial next result hit =>
    m.valid_of_runsCode runs rightly args types plain initial hit⟩

end

end Demonstrandum
