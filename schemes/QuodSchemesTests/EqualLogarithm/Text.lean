module

public import QuodTests.Support.PrintedText
meta import QuodSchemes.EqualLogarithm.Datum
meta import QuodSchemesTests.Support.Units
import QuodSchemes.EqualLogarithm.Datum
import QuodSchemesTests.Support.Units

/-!
# The equality of two logarithms as a text

`equal_logarithm.quod` says the protocol, the check that it calls, the relation, and the scheme with
its deployment and its goals, and `just data` writes `QuodSchemes.EqualLogarithm.Datum` from it. The
kernel finds that the text gives the values of that module, each under its name.

The group of the deployment is said by two numbers, and nobody reads the longer one digit by digit.
So the kernel computes what is so of them: the unit takes them, the order is `2 ^ 256 - 189`, and it
divides the modulus less one. That the order is a prime is proved in
`QuodLibrary.Arithmetic.Primes`. That the modulus is one is proved nowhere, and no theorem of the
scheme asks it.

A text in which one passage is changed gives other values: of the check, of the protocol, of the
relation, of what is chosen of the deployment, or of the goals.
-/

namespace QuodSchemesTests.EqualLogarithm.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.EqualLogarithm

file_gives_data "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod" textUnits textRecords
  QuodSchemes.EqualLogarithm

/-! ## The group of the deployment -/

/-- The numbers of the use of the group: the modulus, the order, the bytes of an element and those
of a scalar. -/
def numbers : List Nat := Line.choices.uses.flatMap (·.arguments)

/-- Whether four numbers are a modulus, an order that divides it less one, and as many bytes as the
two need. -/
def fits : List Nat → Bool
  | [modulus, order, bytes, scalarBytes] =>
    modulus % order == 1 && modulus.log2 / 8 + 1 == bytes && order.log2 / 8 + 1 == scalarBytes
  | _ => false

example : (QuodLibrary.PrimeGroup.record.declares key% "group" numbers 0).isSome = true ∧
    numbers[1]? = some (2 ^ 256 - 189) ∧ fits numbers = true := by decide +kernel

/-- With one digit of the modulus changed the order does not divide it less one. -/
example : (numbers.head?.map fun modulus => fits ((modulus + 10) :: numbers.tail)) =
    some false := by decide +kernel

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the check, the protocol, the relation, what
is chosen of the deployment, and the bounds of the goals. -/
def agrees (text : List Nat) : Option (Bool × Bool × Bool × Bool × Bool) :=
  valueOf (fun made => (made.definitions.map (·.code) == [some check.code],
    made.protocols.map (·.code) == [Exchange.description],
    made.schemes.map (·.relation) == [Line.relation],
    made.schemes.map (·.choices) == [Line.choices],
    made.schemes.map (·.goals.map (·.error)) == [Line.goals.map (·.error)]))
    (elaborateWith textUnits text textRecords)

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/EqualLogarithm/equal_logarithm.quod" $old $new)

example : agrees (changed% "module equal_logarithm" "module another") =
    some (true, true, true, true, true) := by kernel_rfl

/-- With a check that asks the first equation alone. -/
example : agrees (changed% "bool::and(z * g == a + c * u, z * h == b + c * v)"
    "z * g == a + c * u") = some (false, true, true, true, true) := by kernel_rfl

/-- With the coin drawn before the commitment is said, and with a response that does not read the
coin. -/
example : agrees (changed% "    commitment <- send (r * g, r * h) to V
    c <- draw field from V to P
" "    c <- draw field from V to P
    commitment <- send (r * g, r * h) to V
") = some (true, false, true, true, true) := by kernel_rfl

example : agrees (changed% "send r + c * x to V" "send r + x to V") =
    some (true, false, true, true, true) := by kernel_rfl

/-- With a relation of the first pair alone. -/
example : agrees (changed% "bool::and(u == x * g, v == x * h)" "u == x * g") =
    some (true, true, false, true, true) := by kernel_rfl

/-- With another order of the group, and with another purpose of the line. -/
example : agrees (changed% "order = 11579" "order = 21579") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "purpose = \"\\x05\"" "purpose = \"\\x06\"") =
    some (true, true, true, false, true) := by kernel_rfl

/-- With a bound that does not count the one coin of the verifier. -/
example : agrees (changed% "(line::queries + 1)" "line::queries") =
    some (true, true, true, true, false) := by kernel_rfl

end QuodSchemesTests.EqualLogarithm.Text
