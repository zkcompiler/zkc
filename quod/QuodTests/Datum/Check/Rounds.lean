module

import Quod.Datum.Check.Code

/-!
The rounds of a loop read the sequences that it is over, round by round, with no function and
no condition: in a round the item of each has the type that its sequence writes for it, at
the round's two naturals. Three definitions that the check accepts: a round of a sum check,
in which a table halves at the round's challenge; the folds of a proximity test with a literal
schedule of widths; a walk of a Merkle path. Beside them, definitions that differ from one of
them in one thing and that the check refuses.
-/

namespace QuodTests.Datum.Check.Rounds

open Quod.Datum

/-- A primitive type of field elements, which is a coin type. -/
def field : Ty := .primitive key% "field"

/-- A primitive type of digests. -/
def digest : Ty := .primitive key% "digest"

/-- The empty tuple. -/
def unit : Ty := .tuple []

/-- A table of two to `exponent` field elements. -/
def table (exponent : Size) : Ty := .sequence field (Size.two exponent)

/-- The fold of a table of `2 ^ (m + 1)` items at a challenge into one of `2 ^ m`; the digest
of two digests and a bit; the fold of a codeword of `2 ^ (m + w)` items at a challenge into
one of `2 ^ m`, of naturals `w` and `m`; a position below `2 ^ (m + 1)` as a position below
`2 ^ m` and a bit. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "digest", false⟩]
  functions := [
    ⟨key% "table.fold", ⟨1, []⟩, [table ((Size.parameter 0).add (.literal 1)), field],
      table (.parameter 0), false, false⟩,
    ⟨key% "digest.pair", ⟨0, []⟩, [digest, digest, .bool], digest, false, false⟩,
    ⟨key% "codeword.fold", ⟨2, []⟩,
      [table ((Size.parameter 1).add (.parameter 0)), field], table (.parameter 1), false, false⟩,
    ⟨key% "position.halve", ⟨1, []⟩,
      [.bounded (Size.two ((Size.parameter 0).add (.literal 1)))],
      .tuple [.bounded (Size.two (.parameter 0)), .bool], false, false⟩]
  operations := []
  kinds := []

example : vocabulary.check = .ok () := by decide +kernel

/-- A definition over the vocabulary of one natural, of its parameters and result, whose body
is the statements and the value at `last`. -/
def definition (parameters : List Ty) (result : Ty) (statements : List Statement)
    (last : Nat := 0) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, parameters, result, ⟨[], []⟩⟩
  body := .mk statements last

/-! ## A round of a sum check

The natural is the number of rounds. The parameters are the table of two to that many items
and the challenges, one for each round. The state is the table with the rounds left: in a
round it is given the table of two to one more than the rounds after, and it folds that table
at the round's challenge into the table of two to the rounds after. -/

/-- The table with the rounds left, the second public natural of a round. -/
def tableState : Ty := table (.index 1)

/-- The loop of the sum check from a table and a sequence of challenges of type `challenges`,
over the positions `over`, with the round `round`. -/
def sumcheck (challenges : Ty) (over : List Nat) (round : Body) : Def :=
  definition [table (.parameter 0), challenges] (table (.literal 0))
    [.loop (.tuple [table (.literal 0), .sequence unit (.parameter 0)]) (.parameter 0)
        tableState 1 over unit round,
     .compute (table (.literal 0)) (.project 0 0)]

/-- One challenge for each round. -/
def challenges : Ty := .sequence field (.parameter 0)

/-- A round: value 0 is the table that the round is given and value 1 the round's challenge,
the item of the sequence that the loop is over. -/
def fold : Body := .mk [
  .compute (table (.index 1)) (.function key% "table.fold" ⟨[.index 1], []⟩ [0, 1]),
  .compute unit (.tuple []),
  .compute (.tuple [table (.index 1), unit]) (.tuple [1, 0])] 0

example : (sumcheck challenges [0] fold).check = .ok () := rfl

/-- A round that gives the table that it is given, at the type that it has there, as the next
state: it is the table of one more round. -/
def unfolded : Body := .mk [
  .compute unit (.tuple []),
  .compute (.tuple [table ((Size.index 1).add (.literal 1)), unit]) (.tuple [1, 0])] 0

example : (sumcheck challenges [0] unfolded).check = .error (.type "round") := rfl

/-- A round that writes the table that it is given at the type of the next state. -/
def relabelled : Body := .mk [
  .compute unit (.tuple []),
  .compute (.tuple [table (.index 1), unit]) (.tuple [1, 0])] 0

example : (sumcheck challenges [0] relabelled).check = .error (.type "tuple") := rfl

/-- A round that reads its challenge by `sequence.get` at the round's two naturals, the
rounds done and the rounds after, from the sequence of challenges around the loop; the loop
is over no sequence, so value 1 is that sequence. -/
def foldByPosition : Body := .mk [
  .compute field (.function Core.sequenceGet.key ⟨[.index 0, .index 1], [field]⟩ [1]),
  .compute (table (.index 1)) (.function key% "table.fold" ⟨[.index 1], []⟩ [1, 0]),
  .compute unit (.tuple []),
  .compute (.tuple [table (.index 1), unit]) (.tuple [1, 0])] 0

-- The read is refused. At the round's two naturals `sequence.get` takes a sequence of one more
-- item than the rounds done and the rounds after together, and the sequence of challenges is
-- written with the bound. The two are equal at every round, but the check compares sizes as
-- data and knows no equation between the bound and the two naturals.
example : (sumcheck challenges [] foldByPosition).check = .error (.type "arguments") := rfl

/-! ## The folds of a proximity test with a schedule

The natural is the size of the last codeword; there are four rounds. The fold of the round
with `after` rounds after it has the width that a literal table gives at `after`, and the
codeword with `left` rounds left has two to the size of the last codeword and the widths of the
rounds left. -/

/-- The widths of the folds, from the last round to the first. -/
def schedule : List Nat := [3, 0, 2, 1]

/-- The width of the fold of the round with `after` rounds after it. -/
def width (after : Size) : Size := Size.select schedule after

/-- The sum of the widths of the last `rounds` rounds. -/
def widths (rounds : Size) : Size := Size.sum (width (.index 0)) rounds

/-- The codeword with `left` rounds left. -/
def codeword (left : Size) : Ty := table ((Size.parameter 0).add (widths left))

/-- The folds of a codeword at challenges of type `challenges`. -/
def proximity (challenges : Ty) : Def :=
  definition [codeword (.literal 4), challenges] (codeword (.literal 0))
    [.loop (.tuple [codeword (.literal 0), .sequence unit (.literal 4)]) (.literal 4)
        (codeword (.index 1)) 1 [0] unit
        (.mk [
          .compute (codeword (.index 1))
            (.function key% "codeword.fold"
              ⟨[width (.index 1), (Size.parameter 0).add (widths (.index 1))], []⟩ [0, 1]),
          .compute unit (.tuple []),
          .compute (.tuple [codeword (.index 1), unit]) (.tuple [1, 0])] 0),
     .compute (codeword (.literal 0)) (.project 0 0)]

example : (proximity (.sequence field (.literal 4))).check = .ok () := rfl

-- The codeword that the folds start from has two to six more items than the last.
example : codeword (.literal 4) = table ((Size.parameter 0).add (.literal 6)) := by
  decide +kernel

-- A sequence that the loop is over has as many items as the loop has rounds.
example : (proximity (.sequence field (.literal 3))).check = .error (.type "over") := rfl

/-! ## A walk of a Merkle path

The natural is the depth of the tree. The parameters are the leaf, its position and the
siblings, one for each level. The state is the node and its position: with `left` levels
left the position is below `2 ^ left`. Each round halves the position, and pairs the node
with the round's sibling in the order that the bit says. -/

/-- The node and its position, with the rounds left. -/
def walkState : Ty := .tuple [digest, .bounded (Size.two (.index 1))]

/-- The walk over the positions `over`, which reads the position from the state that a round
is given at the type `position`. -/
def walk (over : List Nat) (position : Ty) : Def :=
  definition [digest, .bounded (Size.two (.parameter 0)), .sequence digest (.parameter 0)] digest
    [.compute (walkState.atRound (.literal 0) (.parameter 0)) (.tuple [2, 1]),
     .loop (.tuple [walkState.atRound (.parameter 0) (.literal 0), .sequence unit (.parameter 0)])
        (.parameter 0) walkState 0 over unit
        (.mk [
          .compute digest (.project 0 0),
          .compute position (.project 1 1),
          .compute (.tuple [.bounded (Size.two (.index 1)), .bool])
            (.function key% "position.halve" ⟨[.index 1], []⟩ [0]),
          .compute (.bounded (Size.two (.index 1))) (.project 0 0),
          .compute .bool (.project 1 1),
          .compute digest (.function key% "digest.pair" ⟨[], []⟩ [4, 6, 0]),
          .compute walkState (.tuple [0, 2]),
          .compute unit (.tuple []),
          .compute (.tuple [walkState, unit]) (.tuple [1, 0])] 0),
     .compute (walkState.atRound (.parameter 0) (.literal 0)) (.project 0 0),
     .compute digest (.project 0 0)]

/-- The position in the state that a round is given: below two to one more than the rounds
after it. -/
def givenPosition : Ty := .bounded (Size.two ((Size.index 1).add (.literal 1)))

example : (walk [1] givenPosition).check = .ok () := rfl

-- The position of the leaf, which is a natural and holds no sequence, and a position out of
-- scope.
example : (walk [2] givenPosition).check = .error (.type "over") := rfl
example : (walk [9] givenPosition).check = .error (.type "over") := rfl

-- The position in the state that a round is given, read at the type of the next state's.
example : (walk [1] (.bounded (Size.two (.index 1)))).check = .error (.type "part") := rfl

end QuodTests.Datum.Check.Rounds
