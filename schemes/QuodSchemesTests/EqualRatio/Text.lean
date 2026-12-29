module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.EqualRatio.Datum
meta import QuodSchemesTests.Support.Units
import QuodSchemes.EqualRatio.Spec
import QuodSchemesTests.Support.Units

/-!
# The equal ratio as a text

`equal_ratio.quod` says the protocol, its two checks and the relation, and `just data` writes
`QuodSchemes.EqualRatio.Datum` from it. The kernel finds that the text gives the values of that
module, each under its name. The statement and the proofs of the scheme speak of these values, so
they are about what the text says. The text says no scheme: the goals are stated in
`QuodSchemes.EqualRatio.Spec`.

Then one passage of the text is changed at a time, and each test says which of the values that the
text gives are those of the module.
-/

namespace QuodSchemesTests.EqualRatio.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.EqualRatio

file_gives_data "../../QuodSchemes/EqualRatio/equal_ratio.quod" textUnits textRecords
  QuodSchemes.EqualRatio

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the check of a response, the check of a
proof, the protocol without the checks that it calls, and the relation. -/
def agrees (text : List Nat) : Option (List Bool × Bool × Bool) :=
  valueOf (fun made => (List.zipWith (· == ·) (made.definitions.map (·.code))
      [some check.code, some check_proof.code],
    made.protocols.map (·.code) == [Proving.description],
    made.relations.map (·.definition.code) == [some SameRatio.code]))
    (elaborateWith textUnits text textRecords)

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/EqualRatio/equal_ratio.quod" $old $new)

example : agrees (changed% "module equal_ratio" "module another") =
    some ([true, true], true, true) := by kernel_rfl

/-- With a check that asks the first equation alone. -/
example : agrees (changed% "bool::and(z * g == a + c * u, z * h == b + c * v)"
    "z * g == a + c * u") = some ([false, true], true, true) := by kernel_rfl

/-- With a check of a proof that does not read the coin that it asks. -/
example : agrees (changed% "return check(claim, commitment, c, proof.1)"
    "return check(claim, commitment, proof.1, proof.1)") =
    some ([true, false], true, true) := by kernel_rfl

/-- With the challenge and the witness of the response in the other order. -/
example : agrees (changed% "k + c * x" "k + x * c") =
    some ([true, true], false, true) := by kernel_rfl

/-- With a response that takes the multiple of the witness away from the nonce. -/
example : agrees (changed% "k + c * x" "k - c * x") =
    some ([true, true], false, true) := by kernel_rfl

/-- With a relation of the first pair alone. -/
example : agrees (changed% "bool::and(u == first, v == second)" "u == first") =
    some ([true, true], true, false) := by kernel_rfl

/-- The challenge is asked at a claim and a commitment, in this order. -/
example : refusedIn (elaborateWith textUnits) .type .argument (characters% "use arithmetic 1
use hash 1

def drawn(claim: (field, field, field, field), commitment: (field, field)) -> field:
    c <- ask challenge(¶commitment, claim)
    return c
") = true := by
  kernel_rfl

/-- A power of an element is refused: no unit in use gives the field one. -/
example : refusedIn (elaborateWith textUnits · textRecords) .type .operator
    (characters% "use arithmetic 1

def response(k: field, c: field, x: field) -> field: k ¶^ c * x
") = true := by
  kernel_rfl

end QuodSchemesTests.EqualRatio.Text
