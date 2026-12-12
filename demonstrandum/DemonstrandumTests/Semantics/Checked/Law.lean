module

import Demonstrandum.Semantics.Checked.Law
import DemonstrandumTests.Statement.EqualRatioScheme

/-! The law of checked code, on the code of a scheme: the verifier of the equal-ratio scheme,
with its slot filled, and the prover; and on a loop whose rounds read two sequences. Each is
checked by computation, and the law gives that its meaning never ends with a fault, stays
within the interface of its signature, and gives a value of its result type. The
interpreter's tests apply the law to a body under a package. -/

namespace DemonstrandumTests.Semantics.Checked.Law

open Demonstrandum Quod.Datum

section EqualRatio

open DemonstrandumTests.Statement.EqualRatioScheme

variable (I : Interpretation DemonstrandumTests.Statement.EqualRatioScheme.vocabulary)

-- The verifier of the scheme, with its check filled in, at every proof that reads at the
-- proof's type: no fault, and no operation beside the challenge.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedVerify.signature.parameters) values) :
    Safe I (keyed I linkedVerify.signature.interface.keys)
      (Reads I (linkedVerify.signature.result.eval [] [] []))
      (meaning I linkedVerify [] values) :=
  meaning_safe I false linkedVerify (by decide +kernel) (by decide +kernel) [] values rfl typed

-- The prover of the scheme.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedProve.signature.parameters) values) :
    Safe I (keyed I linkedProve.signature.interface.keys)
      (Reads I (linkedProve.signature.result.eval [] [] []))
      (meaning I linkedProve [] values) :=
  meaning_safe I false linkedProve (by decide +kernel) (by decide +kernel) [] values rfl typed

-- Code that the check refuses is outside the law: a body that gives a position with nothing
-- in scope is refused, and its meaning ends with a fault, so it is not safe.
def nothingInScope : Resolved :=
  .mk { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := [], slots := [],
        packages := [], signature := ⟨0, [], .bool, ⟨[], []⟩⟩, body := .mk [] 0 }
    0 [] [] [] []

example : nothingInScope.checked false = false := by decide +kernel

example : ¬ Safe I (keyed I nothingInScope.signature.interface.keys)
    (Reads I (nothingInScope.signature.result.eval [] [] [])) (meaning I nothingInScope [] []) :=
  fun safe => safe rfl

end EqualRatio

section Rounds

/-- No declaration but the core's. -/
abbrev roundsVocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation roundsVocabulary)

/-- A row of a round: the rounds done, the rounds after, the item of the first sequence and the
item of the second. The item of the first sequence is below one more than its position, and
so is the third entry of the row at its position. -/
def row : Ty := .tuple [.nat, .nat, .bounded ((Size.index 0).add (.literal 1)), .bool]

/-- A loop over two sequences at once, as many items as the natural says: the first of
naturals each below one more than its position, the second of Booleans. Each round gives its
row and hands the state on. In a round, value 0 is the state, value 1 the item of the
Booleans and value 2 the item of the naturals, at its type at the round. -/
def both : Def where
  vocabulary := roundsVocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.bounded ((Size.index 0).add (.literal 1))) (.parameter 0),
      .sequence .bool (.parameter 0), .bool],
    .tuple [.bool, .sequence row (.parameter 0)], ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.bool, .sequence row (.parameter 0)]) (.parameter 0) .bool 0 [2, 1] row
      (.mk [
        .compute .nat (.natural (.index 0)),
        .compute .nat (.natural (.index 1)),
        .compute row (.tuple [1, 0, 4, 3]),
        .compute (.tuple [.bool, row]) (.tuple [3, 0])] 0)] 0

/-- The loop in hand, with nothing linked. -/
def linkedBoth : Resolved := .mk both 0 [] [] [] []

example : linkedBoth.checked = true := by decide +kernel

-- At every number of rounds, and at two sequences of that many items and a state that read at
-- the parameters' types: no fault, no operation, and the pair of the last state and the rows.
example (rounds : Nat) (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [rounds] [] [] linkedBoth.signature.parameters) values) :
    Safe I (keyed I linkedBoth.signature.interface.keys)
      (Reads I (linkedBoth.signature.result.eval [rounds] [] []))
      (meaning I linkedBoth [rounds] values) :=
  meaning_safe I false linkedBoth (by decide +kernel) (by decide +kernel) [rounds] values rfl
    typed

end Rounds

end DemonstrandumTests.Semantics.Checked.Law
