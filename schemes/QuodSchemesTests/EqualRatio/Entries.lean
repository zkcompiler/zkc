module

import QuodSchemes.EqualRatio.Code
import Demonstrandum.Semantics.Checked.Law

/-!
The checked verifier with its slot filled, the prover, the possible games
and the correspondence of their arguments.
-/

namespace QuodSchemesTests.EqualRatio.Entries

open Demonstrandum Quod.Datum QuodSchemes.EqualRatio

-- The code of the scheme is checked code.
example : [linkedVerify, linkedProve, linkedRelation].all (·.checked vocabulary) = true := by decide +kernel

variable (I : Interpretation vocabulary)

-- The verifier of the scheme, with its check filled in, at every proof that reads at the
-- proof's type: no fault, and no operation beside the challenge.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedVerify.signature.parameters) values) :
    Safe I (keyed I linkedVerify.signature.interface.keys)
      (Reads I (linkedVerify.signature.result.eval [] [] []))
      (meaning I linkedVerify [] values) :=
  meaning_safe I false linkedVerify (by decide +kernel) [] values rfl typed

-- The prover of the scheme.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedProve.signature.parameters) values) :
    Safe I (keyed I linkedProve.signature.interface.keys)
      (Reads I (linkedProve.signature.result.eval [] [] []))
      (meaning I linkedProve [] values) :=
  meaning_safe I false linkedProve (by decide +kernel) [] values rfl typed

-- What a player of the game gives is of that type.
example (F : Type) [Field F] [DecidableEq F] : ElAll (interpretation F).carrier [.bytes, claimG, proofG] =
    (ByteArray × (F × F × F × F × Unit) × ((F × F × Unit) × F × Unit) × Unit) := rfl

variable (m : Model vocabulary) (size : Nat)

-- The theory has a game for soundness and for completeness, and none for a property whose
-- game is not built: a goal that names one claims what is false.
example : property m Property.soundness = some (soundness m) := by
  simp [property, Property.soundness, Property.completeness]

example : property m Property.completeness = some (completeness m) := by
  simp [property]

example : property m Property.knowledge = none := by
  simp [property, Property.soundness, Property.completeness, Property.knowledge]

example : property m Property.zeroKnowledge = none := by
  simp [property, Property.soundness, Property.completeness, Property.zeroKnowledge]

-- The entries and the relation take what the games ask for.
example : parametersAt linkedVerify [] = [.bytes, claimG, proofG] := rfl
example : parametersAt linkedProve [] = [.bytes, claimG, fieldG] := rfl
example : parametersAt linkedRelation [] = [claimG, fieldG] := rfl

-- So both games exist at the scheme, at any model of the vocabulary.
example : (soundness m (scheme size) (goal size)).isSome = true := rfl

example : (completeness m (scheme size) (goal size)).isSome = true := rfl

-- A scheme whose verifier takes no tag has no game of soundness, and neither has a goal
-- whose relation is of another claim than the verifier's.
example : soundness m { scheme size with verify := linkedRelation } (goal size) = none := rfl

example : soundness m (scheme size) { goal size with relation := linkedProve } = none := rfl

end QuodSchemesTests.EqualRatio.Entries
