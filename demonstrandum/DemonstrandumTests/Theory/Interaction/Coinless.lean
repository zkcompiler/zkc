module

import Demonstrandum.Theory.Interaction.Coinless
import Demonstrandum.Theory.Line.Verifier

/-! A hearing with no coin, as the control of a record. The verifier hears one proof and
decides, as a scheme whose verifier's randomness is drawn by a setup and kept behind an
encoding does; some proof is accepted at the claim outside the relation, as a simulator with a
trapdoor gives. No round-by-round record of soundness exists for it at any error: its
soundness is a route to a problem, not a record. -/

namespace DemonstrandumTests.Theory.Interaction.Coinless

open Demonstrandum

/-- One coin type, a bit. -/
abbrev Bits : Unit → Type := fun _ => Bool

/-- The verifier hears a proof and accepts the proof 42 at every claim. -/
def oneProof : Interaction Nat Unit Bits Bool Nat Unit where
  hearing := fun _ => .hear fun proof => .done proof
  accepts := fun _ proof _ => proof = 42

/-- The claim `true` is in the relation, and `false` is not. -/
def holdsTrue (claim : Bool) (_ : Unit) : Prop := claim = true

-- The proof 42 is accepted at the claim `false`, along a path with no coin.
example : (oneProof.hearing false).advance [.heard 42] = some (.done 42) := rfl
example : oneProof.accepts false 42 () := rfl
example : Path.NoCoin ([.heard 42] : Path Nat Unit Bits) := fun _ member =>
  ⟨42, by simpa using member⟩

/-- No record of soundness exists at any error: the record would give a witness of `false`. -/
theorem no_record (error : Bool → Path Nat Unit Bits → ENNReal) :
    IsEmpty (RoundByRound oneProof holdsTrue (fun _ (_ : Unit) => True)
      (Backward.unit Nat Unit Bits Bool) error) := by
  refine ⟨fun record => ?_⟩
  obtain ⟨_, bad⟩ := record.coinless_perfect false [.heard 42] 42 () () rfl
    (fun step member => ⟨42, by simpa using member⟩) rfl trivial
  exact Bool.false_ne_true bad

end DemonstrandumTests.Theory.Interaction.Coinless
