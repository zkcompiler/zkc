module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.Schnorr.Datum
meta import QuodSchemesTests.Support.Units
import QuodSchemes.Schnorr.Spec
import QuodSchemesTests.Support.Units

/-!
# The signature of Schnorr as a text

`schnorr.quod` says the generation of a key, the signing of a message, the definitions and the
relation, with the operators of the field and of the group, and `just data` writes
`QuodSchemes.Schnorr.Datum` from it. The kernel finds that the text gives the values of that module,
each under its name. The text says no scheme: that the first protocol is the setup of the second,
and the goal, are stated in `QuodSchemes.Schnorr.Spec`.

Then one passage of the text is changed at a time, and each test says which of the values that the
text gives are those of the module.

The operators of a unit are those of its record. Beside a record of the group in which its two
functions are exchanged the text is refused, and so is a text with the group beside records without
it. Beside one of the arithmetic in which the sum and the difference are exchanged it gives other
values.

Last is what a text writes with the functions of the arithmetic that no operator stands for, and
what it may not write with an operator.
-/

namespace QuodSchemesTests.Schnorr.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.Schnorr

file_gives_data "../../QuodSchemes/Schnorr/schnorr.quod" textUnits textRecords QuodSchemes.Schnorr

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the check of a response, the check of a
signature and the extraction, the two protocols without the checks that they call, and the
relation. -/
def agrees (text : List Nat) (records := textRecords) : Option (List Bool × List Bool × Bool) :=
  valueOf (fun made => (List.zipWith (· == ·) (made.definitions.map (·.code))
      [some check.code, some check_signature.code, some extract.code],
    List.zipWith (· == ·) (made.protocols.map (·.code))
      [KeyGeneration.description, Signing.description],
    made.relations.map (·.definition.code) == [some KeyPair.code]))
    (elaborateWith textUnits text records)

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/Schnorr/schnorr.quod" $old $new)

example : agrees (changed% "module schnorr" "module another") =
    some ([true, true, true], [true, true], true) := by kernel_rfl

/-- With a check that leaves the commitment out. -/
example : agrees (changed% "== commitment + c * key" "== c * key") =
    some ([false, true, true], [true, true], true) := by kernel_rfl

/-- With the extraction of the difference of the challenges over that of the responses. -/
example : agrees (changed% "(z - w) * field::inv(c - d)" "(c - d) * field::inv(z - w)") =
    some ([true, true, false], [true, true], true) := by kernel_rfl

/-- With a generation of a key that says the key of twice the secret. -/
example : agrees (changed% "send x * group::generator()" "send (x + x) * group::generator()") =
    some ([true, true, true], [false, true], true) := by kernel_rfl

/-- With the challenge asked at the key, and not at the commitment. -/
example : agrees (changed% "ask message::challenge(commitment, claim.1)"
    "ask message::challenge(claim.0, claim.1)") =
    some ([true, true, true], [true, false], true) := by kernel_rfl

/-- With a relation that holds where the key is the generator, whatever the secret is. -/
example : agrees (changed% "return key == x * group::generator()"
    "return key == group::generator()") =
    some ([true, true, true], [true, true], false) := by kernel_rfl

/-! ## The operators of the units -/

/-- **A text of a scheme writes the operators of the group.** `just data` and `just path` read a
text beside these units and these records. -/
example : valueOf (·.definitions.length) (elaborateWith textUnits (characters% "module m
use arithmetic 1
use group 1

def multiple(x: field, g: group) -> group: x * g
") textRecords) = some 1 := by
  kernel_rfl

/-- Beside the records of the library alone the group has no operators. -/
example : refusedIn (elaborateWith textUnits · QuodLibrary.records) .type .operator
    (characters% "use arithmetic 1
use group 1

def multiple(x: field, g: group) -> group: x ¶* g
") = true := by
  kernel_rfl

/-- A multiple is of an element of the group by a value of the field, in this order. -/
example : refusedIn (elaborateWith textUnits · textRecords) .type .operator
    (characters% "use arithmetic 1
use group 1

def image(x: field) -> group: group::generator() ¶* x
") = true := by
  kernel_rfl

/-- The records of the texts, with these operators in that of a unit. -/
def operating (unit : UnitName) (operators : List (UnitOperator × Key)) : List UnitRecord :=
  textRecords.map fun record => if record.name = unit then { record with operators } else record

/-- **Where the two functions of the group are exchanged, the text is refused**, at the first
multiple that it writes. -/
example : refusedText (elaborateWith textUnits · (operating group.name
      [(.plus, key% "group.scale"), (.times, key% "group.add")]))
    .type .operator (changed% "z * group::generator() ==" "z ¶* group::generator() ==") = true := by
  kernel_rfl

/-- **Where the sum and the difference of the arithmetic are exchanged**, the text gives another
extraction and another signing of a message. -/
example : agrees (file_characters% "../../QuodSchemes/Schnorr/schnorr.quod")
      (operating QuodLibrary.Arithmetic.record.name
        [(.plus, key% "field.sub"), (.minus, key% "field.add"), (.times, key% "field.mul")]) =
    some ([true, true, false], [true, false], true) := by kernel_rfl

/-! ## The other functions of the arithmetic -/

/-- What a text writes with the difference of two elements, with the inverse of one and with the
element of a natural. -/
def written : List Nat := characters% "module written
use arithmetic 1

def rest(z: field, g: field, c: field, u: field) -> field: z * g - c * u

def quotient(x: field, y: field) -> field: x * field::inv(y)

def twice(x: field) -> field: field::of(2) * x
"

open QuodLibrary.Arithmetic (field) in
/-- **The unit has a function for each**: `field.sub` takes the second from the first, `field.inv`
takes one element, and `field.of` takes a natural. -/
example : valueOf (·.definitions.map (·.code.map (·.body)))
      (elaborateWith textUnits written textRecords) = some [
    some (.mk [.compute field (.function key% "field.mul" ⟨[], []⟩ [3, 2]),
      .compute field (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
      .compute field (.function key% "field.sub" ⟨[], []⟩ [1, 0])] 0),
    some (.mk [.compute field (.function key% "field.inv" ⟨[], []⟩ [0]),
      .compute field (.function key% "field.mul" ⟨[], []⟩ [2, 0])] 0),
    some (.mk [.compute .nat (.natural (.literal 2)),
      .compute field (.function key% "field.of" ⟨[], []⟩ [0]),
      .compute field (.function key% "field.mul" ⟨[], []⟩ [0, 2])] 0)] := by kernel_rfl

/-- **`field::of` takes any value of the type `nat`** that a text has: a parameter, a static natural
or the index of a loop, beside a number, and what the core's functions give of two of these. A
static natural takes a size, so a definition over one gives the element of a size, which a
difference in a loop is too. Whether an element has an inverse is asked by an equality. -/
example : valueOf (·.definitions.length) (elaborateWith textUnits (characters% "module written
use arithmetic 1

def lifted(x: nat) -> field: field::of(x)

def following(x: nat) -> field: field::of(nat::add(x, 1))

def squared(x: nat) -> field: field::of(nat::mul(x, x))

def element<n: nat>() -> field: field::of(n)

def next<n: nat>() -> field: element<n + 1>()

def large() -> field: element<2 ^ 300>()

def product<n: nat>() -> field:
    mut y = field::of(1)
    for i in 0..n:
        y := y * field::of(i)
    return y

def left<n: nat>() -> field:
    mut y = field::of(0)
    for i in 0..n:
        y := y + element<n - i - 1>()
    return y

def invertible(x: field) -> bool: x * field::inv(x) == field::of(1)
") textRecords) = some 9 := by kernel_rfl

/-- **No unit has an operator on two values of the type `nat`**, so a text that writes one there is
refused. A number is no element of the field either. -/
example : [characters% "use arithmetic 1
def previous<n: nat>() -> field: field::of(n ¶- 1)
", characters% "use arithmetic 1
def next(x: nat) -> field: field::of(x ¶+ 1)
", characters% "use arithmetic 1
def large() -> field: field::of(2 ¶^ 300)
", characters% "use arithmetic 1
def twice(x: field) -> field: 2 ¶* x
"].map (refusedIn (elaborateWith textUnits · textRecords) .type .operator) =
    [true, true, true, true] := by kernel_rfl

/-- The core has no function for their difference. -/
example : refusedIn (elaborateWith textUnits · textRecords) .name (.unknown .function)
    (characters% "use arithmetic 1
def previous(x: nat) -> field: field::of(¶nat::sub(x, 1))
") = true := by kernel_rfl

/-- **The unit has no operator for the inverse, and none for a power.** -/
example : [characters% "use arithmetic 1
def quotient(x: field, y: field) -> field: x ¶/ y
", characters% "use arithmetic 1
def response(k: field, c: field, x: field) -> field: k ¶^ c * x
"].map (refusedIn (elaborateWith textUnits · textRecords) .type .operator) = [true, true] := by
  kernel_rfl

end QuodSchemesTests.Schnorr.Text
