module

public import Demonstrandum.Statement.GoalStatement

/-!
# The parts of the registry at work

The registry gives its two parts at their keys. A reduction that names the identity part builds
a solver of its problem from a player of a game of the problem's face, so a goal with a
reduction is not false by construction: its solvers exist where the model has the problem and
the faces agree. The straight-line part, which is marked as applying at every extractor's face, builds,
from every player of a prover, the extractor that calls the code part once on the universal
forms of the tag, the claim and the proof and reads what the call gives at the witness type.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary}

theorem genericParts_identity : genericParts GenericPart.identityKey = some .identity := rfl

theorem genericParts_straightLine :
    genericParts GenericPart.straightLineKey = some .straightLine := rfl

/-- The identity part from a face to itself is the identity. -/
theorem GenericPart.identity_generic (face : Face) (Value : Type) :
    GenericPart.identity.generic (Value := Value) face face =
      some (Generic.identity face Value) := by
  unfold GenericPart.identity
  exact dite_eq_left_of_eq_true (eq_true rfl)

/-- A reduction that names the identity part, to a problem of the model whose face is the
game's, builds a solver of that problem. -/
theorem Model.solve_identity (model : Model vocabulary) (naturals : List Nat) (game : Game)
    (budget : Budget) (player : game.Player) (reduction : Reduction Resolved) {problem : Game}
    (found : model.problem reduction.problem = some problem)
    (identity : reduction.construction.generic = GenericPart.identityKey)
    (same : game.face = problem.face) :
    ∃ solver : Solver, model.solve naturals game budget player reduction = some solver ∧
      solver.problem = problem := by
  have built : GenericPart.identity.generic (Value := Val model.interpretation.carrier)
      game.face problem.face =
      some (cast (congrArg (Generic game.face · _) same) (Generic.identity game.face _)) := by
    unfold GenericPart.identity
    exact dite_eq_left_of_eq_true (eq_true same)
  unfold Model.solve
  rw [found, identity, genericParts_identity]
  dsimp only
  rw [built]
  exact ⟨_, rfl, rfl⟩

/-- The straight-line part gives the straight-line generic part at every face of an extractor. -/
theorem GenericPart.straightLine_generic (source : Face) {Index : Type}
    (oracles : OracleSpec.{0, 0} Index) (Value : Type)
    (classes : List (Key × (Index → Bool))) :
    GenericPart.straightLine.generic (Value := Value) source (Face.extracting oracles Value classes) =
      some (Generic.straightLine source oracles Value classes) := by
  unfold GenericPart.straightLine
  exact dite_eq_left_of_eq_true (eq_true rfl)

/-- The straight-line part builds, from every player of the prover's face, the extractor that
calls the code part once on the universal forms of the tag, the claim and the proof, with no run
of the player, and reads what the call gives at the witness type. -/
theorem Model.extractor_straightLine (model : Model vocabulary) (naturals : List Nat)
    (claim proof witness : GroundTy) (code : Resolved) (budget : Budget) :
    model.extractor naturals claim proof witness code .straightLine rfl budget =
      fun _ => model.readExtractor claim proof witness
        fun values => model.call code naturals model.universalFace.oracles values := by
  funext player
  unfold Model.extractor
  simp only [Model.universalFace, GenericPart.straightLine_generic, Option.get_some]
  congr 1
  funext values
  simp only [Generic.build, Generic.composed, composedRun, Generic.straightLine]
  erw [simulateQ_spec_query]

/-- The identity part is within the counts of a construction that allows one run and no call
at least. -/
theorem Constructed.within_identity (naturals : List Nat) (budget : Budget)
    (constructed : Constructed Resolved)
    (identity : constructed.generic = GenericPart.identityKey)
    (runs : ∃ count, countAt naturals budget constructed.runs = some count ∧ 1 ≤ count)
    (calls : ∃ count, countAt naturals budget constructed.calls = some count) :
    constructed.within naturals budget := by
  obtain ⟨runs, found, enough⟩ := runs
  obtain ⟨calls, counted⟩ := calls
  refine ⟨.identity, by rw [identity]; rfl, ⟨runs, found, enough⟩, calls, counted, ?_⟩
  exact Nat.zero_le _

end

end Demonstrandum
