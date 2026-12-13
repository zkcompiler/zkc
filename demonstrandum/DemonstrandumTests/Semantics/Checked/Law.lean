module

import Demonstrandum.Semantics.Checked.Law

/-! Checked execution on a loop over two sequences, and the failure of an
unbound position without the scope check. -/

namespace DemonstrandumTests.Semantics.Checked.Law

open Demonstrandum Quod.Datum

section Scope

variable (I : Interpretation ⟨[], [], [], []⟩)

-- Code that the check refuses is outside the law: a body that gives a position with nothing
-- in scope is refused, and its meaning ends with a fault, so it is not safe.
def nothingInScope : Resolved :=
  .mk { vocabulary := ⟨[], [], [], []⟩, families := [], interfaces := [], slots := [],
        packages := [], signature := ⟨0, [], .bool, ⟨[], []⟩⟩, body := .mk [] 0 }
    0 [] [] [] []

example : nothingInScope.checked ⟨[], [], [], []⟩ false = false := by decide +kernel

example : ¬ Safe I (keyed I nothingInScope.signature.interface.keys)
    (Reads I (nothingInScope.signature.result.eval [] [] [])) (meaning I nothingInScope [] []) :=
  fun safe => safe rfl

end Scope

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

example : linkedBoth.checked roundsVocabulary = true := by decide +kernel

-- At every number of rounds, and at two sequences of that many items and a state that read at
-- the parameters' types: no fault, no operation, and the pair of the last state and the rows.
example (rounds : Nat) (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [rounds] [] [] linkedBoth.signature.parameters) values) :
    Safe I (keyed I linkedBoth.signature.interface.keys)
      (Reads I (linkedBoth.signature.result.eval [rounds] [] []))
      (meaning I linkedBoth [rounds] values) :=
  meaning_safe I false linkedBoth (by decide +kernel) [rounds] values rfl
    typed

end Rounds

end DemonstrandumTests.Semantics.Checked.Law
