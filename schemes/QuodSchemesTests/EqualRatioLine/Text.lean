module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.EqualRatioLine.Datum
meta import QuodSchemesTests.Support.Units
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

file_gives_data "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod" textUnits textRecords
  QuodSchemes.EqualRatioLine

/-- What a text gives, read beside the units of the texts and these records, seen through a
function. -/
def seen {α : Type} (records : List UnitRecord) (read : Module → α) (text : List Nat) :
    Option α :=
  valueOf read (elaborateWith textUnits text records)

/-- The check and the relation are the code of those of `QuodSchemes.EqualRatio`, whose text uses a
unit more: there the challenge is an operation that the prover asks. Code declares what it mentions,
so what else its text uses does not show in it. -/
example : check.code = QuodSchemes.EqualRatio.check.code ∧
    SameRatio.code = QuodSchemes.EqualRatio.SameRatio.code ∧
    QuodSchemes.EqualRatio.equal_ratio.vocabulary ≠ equal_ratio_line.vocabulary := by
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
example : seen textRecords (·.schemes.map (·.toScheme)) longer =
    some [Line.scheme, {
      stages := (scheme 8 (2 ^ 31 - 1)).stages
      relation := (scheme 8 (2 ^ 31 - 1)).relation
      choices := choices 8 (2 ^ 31 - 1) 4
      numbers := []
      goals := (scheme 8 (2 ^ 31 - 1)).goals }] := by
  kernel_rfl

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the check, the protocol, the relation, what
is chosen of the deployment, and the bounds of the goals. -/
def agrees (text : List Nat) (records : List UnitRecord := textRecords) :
    Option (Bool × Bool × Bool × Bool × Bool) :=
  seen records (fun made => (made.definitions.map (·.code) == [some check.code],
    made.protocols.map (·.code) == [Exchange.description],
    made.schemes.map (·.relation) == [Line.relation],
    made.schemes.map (·.choices) == [Line.choices],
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

/-- The records of the texts, with these operators in that of the field. -/
def operating (operators : List (UnitOperator × Key)) : List UnitRecord :=
  textRecords.map fun record =>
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

/-! ## The second version of the arithmetic -/

/-- **At the second version of the arithmetic the text says the same check, the same protocol and
the same relation**, and another deployment. Code names the functions that it calls, and no unit
that has them. -/
example : agrees (changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod"
    "use arithmetic 1" "use arithmetic 2" "= arithmetic 1 (" "= arithmetic 2 (") =
    some (true, true, true, false, true) := by kernel_rfl

/-- The deployment of a text has the version that the text uses. -/
example : refusedText (elaborateWith textUnits · textRecords) .scheme
    (.twoVersions key% "arithmetic" 1 2) (changed% "= arithmetic 1 (" "= ¶arithmetic 2 (") =
    true := by kernel_rfl

/-- What a text writes with the difference of two elements and with the element of a natural. -/
def written : List Nat := characters% "
def rest(z: field, g: field, c: field, u: field) -> field: z * g - c * u

def twice(x: field) -> field: field::of(2) * x
"

open QuodLibrary.Arithmetic (field) in
/-- **The second version has a function for each**: `field.sub` takes the second from the first, and
`field.of` takes a natural. The unit `group` has the difference under the same name. A text may use
the two units, and says the same there. -/
example : [characters% "module written\nuse arithmetic 2\n",
      characters% "module written\nuse arithmetic 2\nuse group 1\n"].map (fun head =>
        seen textRecords (·.definitions.map (·.code.map (·.body))) (head ++ written)) =
    List.replicate 2 (some [
      some (.mk [.compute field (.function key% "field.mul" ⟨[], []⟩ [3, 2]),
        .compute field (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
        .compute field (.function key% "field.sub" ⟨[], []⟩ [1, 0])] 0),
      some (.mk [.compute .nat (.natural (.literal 2)),
        .compute field (.function key% "field.of" ⟨[], []⟩ [0]),
        .compute field (.function key% "field.mul" ⟨[], []⟩ [0, 2])] 0)]) := by kernel_rfl

/-- **`field::of` takes any value of the type `nat`** that a text has: a parameter, a static natural
or the index of a loop, beside a number. A static natural takes a size, so a definition over one
gives the element of a size. -/
example : seen textRecords (·.definitions.length) (characters% "module written
use arithmetic 2

def lifted(x: nat) -> field: field::of(x)

def element<n: nat>() -> field: field::of(n)

def next<n: nat>() -> field: element<n + 1>()

def large() -> field: element<2 ^ 300>()

def product<n: nat>() -> field:
    mut y = field::of(1)
    for i in 0..n:
        y := y * field::of(i)
    return y
") = some 5 := by kernel_rfl

/-- **No unit has an operator on two values of the type `nat`**, so a text that writes one there is
refused. -/
example : [characters% "use arithmetic 2
def previous<n: nat>() -> field: field::of(n ¶- 1)
", characters% "use arithmetic 2
def next(x: nat) -> field: field::of(x ¶+ 1)
", characters% "use arithmetic 2
def large() -> field: field::of(2 ¶^ 300)
"].map (refusedIn (elaborateWith textUnits · textRecords) .type .operator) =
    [true, true, true] := by kernel_rfl

/-- The first version has neither. At the second a number is no element of the field either. -/
example : refusedIn (elaborateWith textUnits · textRecords) .type .operator
      (characters% "use arithmetic 1

def rest(x: field, y: field) -> field: x ¶- y
") = true ∧
    refusedIn (elaborateWith textUnits · textRecords) .name (.unknown .function)
      (characters% "use arithmetic 1

def two() -> field: ¶field::of(2)
") = true ∧
    refusedIn (elaborateWith textUnits · textRecords) .type .operator
      (characters% "use arithmetic 2

def twice(x: field) -> field: 2 ¶* x
") = true := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

/-- A text uses one of the two. -/
example : refusedIn (elaborateWith textUnits · textRecords) .tree .twice
    (characters% "use arithmetic 1
use ¶arithmetic 2
") = true := by kernel_rfl

end QuodSchemesTests.EqualRatioLine.Text
