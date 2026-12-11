module

public import Demonstrandum.Security.GoalStatement
import Demonstrandum.Security.Worlds
public import DemonstrandumTests.Security.EqualRatioSound

/-!
The statement of the goal of completeness of the scheme in code, closed: in the model whose
`challenge` is a random oracle, the honest prover's proof of a related claim is accepted by
the verifier, with the error zero. The prover and the verifier ask the challenge at the same
claim and commitment, so the verifier reads the coin that the prover was answered.
-/

namespace DemonstrandumTests.Security.EqualRatioComplete

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Security.EqualRatioScheme DemonstrandumTests.Security.EqualRatioSound

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

local notation "I" => interpretation F

/-- The game of completeness of the scheme's prover and verifier and the goal's relation in
the model. -/
noncomputable def game (size : Nat) : Game :=
  (model F).complete (scheme size).verify (scheme size).prove complete.relation
    (scheme size).naturals claimG fieldG

/-- The theory's game of completeness at the scheme and its goal is that game. -/
theorem plays (size : Nat) :
    completeness (model F) (scheme size) complete = some (game F size) := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have proves : parametersAt (scheme size).prove (scheme size).naturals =
      [.bytes, claimG, fieldG] := rfl
  have relates : parametersAt complete.relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [completeness, verifies, proves, relates]
  split
  · rfl
  · next wrong => exact absurd ⟨trivial, trivial, trivial, rfl⟩ wrong

/-- No player wins the game: the honest prover's proof of a related claim is accepted. -/
theorem advantage_eq_zero (size : Nat) (player : (game F size).Player) :
    (game F size).advantage player = 0 :=
  sorry

/-- **The scheme is complete**: the statement of its goal of completeness, in the model. -/
theorem complete_holds :
    GoalStatement (model F) (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩ :=
  goalStatement_of_route (model F) (scheme (Fintype.card F)) ⟨1, Nat.one_lt_two⟩
    (game := completeness (model F))
    (by simp [scheme, complete, property])
    (plays F _)
    (Route.ofBounded (error := fun _ => 0) fun _ player _ => le_of_eq (advantage_eq_zero F _ player))
    (fun _ => rfl) (fun _ => .nil)
    fun budget _ _ => ⟨0, by simp [scheme, complete, errorAt, NatExpr.eval?], le_rfl⟩

end

end DemonstrandumTests.Security.EqualRatioComplete
