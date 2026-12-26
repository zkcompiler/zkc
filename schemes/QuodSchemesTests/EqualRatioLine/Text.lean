module

public import QuodTests.Support.PrintedText
meta import QuodLibrary.Catalogue.Datum
meta import QuodSchemes.EqualRatioLine.Datum
meta import QuodSchemesTests.Support.Units
import QuodLibrary.Catalogue.Datum
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatioLine.Spec
import QuodSchemesTests.Support.Units

/-!
# The equal ratio over the line as a text

`equal_ratio_line.quod` says the protocol, the check that it calls, the relation, and the scheme
with its deployment and its goals, and `just data` writes `QuodSchemes.EqualRatioLine.Datum` from
it. The kernel finds that the text gives the values of that module, each under its name. The
statement and the proofs of the scheme speak of these values, so they are about what the text says.

The text has the numbers of one deployment, and the scheme is stated and proved at others. A text
with other numbers says the scheme that is stated there.

A text in which one passage is changed gives other values: of the check, of the protocol, of the
relation, of what is chosen of the deployment, or of the goals.
-/

namespace QuodSchemesTests.EqualRatioLine.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.EqualRatioLine

file_gives_data "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod" textUnits
  QuodLibrary.records QuodSchemes.EqualRatioLine

/-- What a text gives, read beside the units of the texts and these records, seen through a
function. -/
def seen {α : Type} (records : List UnitRecord) (read : Module → α) (text : List Nat) :
    Option α :=
  valueOf read (elaborateWith textUnits text records)

/-- The check and the relation are those of `QuodSchemes.EqualRatio`, where the challenge is an
operation that the prover asks, over the vocabulary of this text. -/
example : check.code = { QuodSchemes.EqualRatio.check with
      vocabulary := equal_ratio_line.vocabulary } ∧
    SameRatio.code = { QuodSchemes.EqualRatio.relation with
      vocabulary := equal_ratio_line.vocabulary } := by
  decide +kernel

/-! ## Another deployment -/

/-- The text with a scheme more, of the same protocol: over the integers modulo `2 ^ 31 - 1`, each
in four bytes, at a slot of 8 bytes. -/
def longer : List Nat :=
  (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod") ++ characters% "
scheme Narrow of Exchange:
    relation = SameRatio
    deployment = line(purpose = \"\\x04\", format = 0):
        line = transport 1 (slot = 8, hash = \"sha2-256.mgf1\")
        arithmetic = arithmetic 1 (modulus = 2147483647, bytes = 4)
    goal soundness <= (line::queries + 1) * (4294967297 / 4294967296 * (1 / 2147483647))
    goal completeness <= 0
"

/-- **At other numbers a text says the scheme that is stated there**: its stages, its relation, what
it chooses of the deployment, and its goals. -/
example : seen QuodLibrary.records (·.schemes.map fun made =>
      (made.stages, made.relation, made.deployment, made.goals)) longer =
    some [
      (Line.stages, Line.relation, Line.choices, Line.goals),
      ((scheme 8 (2 ^ 31 - 1)).stages, (scheme 8 (2 ^ 31 - 1)).relation,
        choices 8 (2 ^ 31 - 1) 4, (scheme 8 (2 ^ 31 - 1)).goals)] := by
  kernel_rfl

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the check, the protocol, the relation, what
is chosen of the deployment, and the bounds of the goals. -/
def agrees (text : List Nat) (records : List UnitRecord := QuodLibrary.records) :
    Option (Bool × Bool × Bool × Bool × Bool) :=
  seen records (fun made => (made.definitions.map (·.code) == [some check.code],
    made.protocols.map (·.code) == [Exchange.description],
    made.schemes.map (·.relation) == [Line.relation],
    made.schemes.map (·.deployment) == [Line.choices],
    made.schemes.map (·.goals.map (·.error)) == [Line.goals.map (·.error)])) text

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod" $old $new)

example : agrees (changed% "module equal_ratio_line" "module another") =
    some (true, true, true, true, true) := by kernel_rfl

/-- With a check that asks the first equation alone. -/
example : agrees (changed% "bool::and(z * g == a + c * u, z * h == b + c * v)"
    "z * g == a + c * u") = some (false, true, true, true, true) := by kernel_rfl

/-- With the coin drawn before the commitment is said, with a coin of the verifier in the place of
the prover's nonce, and with a response that does not read the coin. -/
example : agrees (changed% "    commitment <- send (r * g, r * h) to V
    c <- draw field from V to P
" "    c <- draw field from V to P
    commitment <- send (r * g, r * h) to V
") = some (true, false, true, true, true) := by kernel_rfl

example : agrees (changed% "r @P <- sample field" "r <- draw field from V to P") =
    some (true, false, true, true, true) := by kernel_rfl

example : agrees (changed% "send r + c * x to V" "send r + x to V") =
    some (true, false, true, true, true) := by kernel_rfl

/-- With a relation of the first pair alone. -/
example : agrees (changed% "bool::and(u == first, v == second)" "u == first") =
    some (true, true, false, true, true) := by kernel_rfl

/-- With another purpose, another slot, another modulus, and elements of another number of bytes. -/
example : agrees (changed% "purpose = \"\\x04\"" "purpose = \"\\x05\"") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "slot = 64" "slot = 65") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "2003956564819949,\n" "2003956564819951,\n") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "bytes = 32" "bytes = 33") =
    some (true, true, true, false, true) := by kernel_rfl

/-- With a bound that does not count the one coin of the verifier, and with the one goal alone. -/
example : agrees (changed% "(line::queries + 1)" "line::queries") =
    some (true, true, true, true, false) := by kernel_rfl

example : agrees (changed% "    goal completeness <= 0\n" "") =
    some (true, true, true, true, false) := by kernel_rfl

/-- The records of the library, with these operators in that of the field. -/
def operating (operators : List (UnitOperator × Key)) : List UnitRecord :=
  QuodLibrary.records.map fun record =>
    if record.name = QuodLibrary.Arithmetic.declarations.name then { record with operators }
    else record

/-- **A text does not say what the operators of a unit are.** The record of the unit says it: beside
one in which the functions under `+` and `*` are exchanged, the same text gives another check,
another protocol and another relation. -/
example : agrees (file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod")
      (operating [(.plus, key% "field.mul"), (.times, key% "field.add")]) =
    some (false, false, false, true, true) := by kernel_rfl

/-- Beside one that lacks an operator, a text that writes it is refused at it. -/
example : refusedIn (elaborateWith textUnits · (operating [(.times, key% "field.mul")]))
    .type .operator (characters% "use arithmetic 1

def response(r: field, c: field, x: field) -> field: r ¶+ c * x
") = true := by kernel_rfl

end QuodSchemesTests.EqualRatioLine.Text
