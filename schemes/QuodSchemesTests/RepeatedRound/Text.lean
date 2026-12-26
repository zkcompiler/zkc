module

public import QuodTests.Support.PrintedText
meta import QuodLibrary.Catalogue.Datum
meta import QuodSchemes.RepeatedRound.Datum
meta import QuodSchemesTests.Support.Units
import QuodLibrary.Catalogue.Datum
import QuodSchemes.RepeatedRound.Datum
import QuodSchemesTests.Support.Units

/-!
# The repeated round as a text

`repeated_round.quod` says the two protocols, the definitions that they call, the relation, and the
scheme with its deployment and its goals, and `just data` writes `QuodSchemes.RepeatedRound.Datum`
from it. The kernel finds that the text gives the values of that module, each under its name. The
statement and the proofs of the scheme speak of these values, so they are about what the text says.

A text in which one line is changed gives other values: of the definitions, of the protocols, of the
relation, of what is chosen of the deployment, or of the goals.
-/

namespace QuodSchemesTests.RepeatedRound.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.RepeatedRound

file_gives_data "../../QuodSchemes/RepeatedRound/repeated_round.quod" textUnits QuodLibrary.records
  QuodSchemes.RepeatedRound

/-- What a text gives, read beside the units of the texts and the records of the library, seen
through a function. -/
def seen {α : Type} (read : Module → α) (text : List Nat) : Option α :=
  valueOf read (elaborateWith textUnits text QuodLibrary.records)

/-- The naturals at which the scheme is stated: the count of rounds and the top value, in this
order. -/
example : seen (·.schemes.flatMap (·.naturals))
      (file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod") =
    some [key% "count", key% "top"] := by
  kernel_rfl

/-! ## Texts of other schemes -/

/-- Which of these a text gives as the module has them: the code of the definitions, the
descriptions of the protocols, the relation, what is chosen of the deployment, and the bounds of the
goals. -/
def agrees : List Nat → Option (Bool × Bool × Bool × Bool × Bool) :=
  seen fun made => (made.definitions.map (·.code) == [some passes.code, some holds.code],
    made.protocols.map (·.code) == [Round.description, Repeated.description],
    made.schemes.map (·.relation) == [Rounds.relation],
    made.schemes.map (·.deployment) == [Rounds.choices],
    made.schemes.map (·.goals.map (·.error)) == [Rounds.goals.map (·.error)])

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod" $old $new)

example : agrees (changed% "module repeated_round" "module another") =
    some (true, true, true, true, true) := by kernel_rfl

/-- With a round that compares the value drawn with itself, and with a last check that asks for a
false claim. The protocols call these definitions by name. -/
example : agrees (changed% "format::write<0, index<top + 1>>(said)"
    "format::write<0, index<top + 1>>(drawn)") = some (false, true, true, true, true) := by
  kernel_rfl

example : agrees (changed% "-> bool: claim" "-> bool: not claim") =
    some (false, true, true, true, true) := by kernel_rfl

/-- With a round more, and with a check of the claim that the loop starts with and not of the one
that it ends with. -/
example : agrees (changed% "for i in 0..count:" "for i in 0..count + 1:") =
    some (true, false, true, true, true) := by kernel_rfl

example : agrees (changed% "guard @V holds(running)" "guard @V holds(claim)") =
    some (true, false, true, true, true) := by kernel_rfl

/-- With another relation. -/
example : agrees (changed% "of Repeated: claim" "of Repeated: not claim") =
    some (true, true, false, true, true) := by kernel_rfl

/-- With another purpose, another format, another slot and another function for the hash. -/
example : agrees (changed% "purpose = \"\\x02\"" "purpose = \"\\x03\"") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "format = 0" "format = 1") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "slot = 1" "slot = 2") =
    some (true, true, true, false, true) := by kernel_rfl

example : agrees (changed% "sha2-256.mgf1" "sha2-256") =
    some (true, true, true, false, true) := by kernel_rfl

/-- With a bound that does not count the rounds, and with the one goal alone. -/
example : agrees (changed% "(line::queries + count)" "line::queries") =
    some (true, true, true, true, false) := by kernel_rfl

example : agrees (changed% "    goal completeness <= 0\n" "") =
    some (true, true, true, true, false) := by kernel_rfl

/-! ## A use beside the transport -/

/-- What the uses beside the transport give their units, where the text has this line after that of
the transport. -/
local macro "beside% " line:str : term => do
  let last := "        line = transport 1 (slot = 1, hash = \"sha2-256.mgf1\")\n"
  `(elaborateWith textUnits (changed% $(Lean.quote last) $(Lean.quote (last ++ line.getString)))
    QuodLibrary.records)

/-- **A text names the numbers of a unit as its record does**, in the record's order: of a field the
modulus and the bytes of an element. -/
example : valueOf (·.schemes.map (·.deployment.uses.map (·.arguments)))
      (beside% "        field = arithmetic 1 (modulus = 257, bytes = 2)\n") =
    some [[[257, 2]]] := by kernel_rfl

example : (match beside% "        field = arithmetic 1 (bytes = 2, modulus = 257)\n" with
    | .error refusal => refusal.rule = .setting key% "modulus" false
    | .ok _ => false) = true := by kernel_rfl

end QuodSchemesTests.RepeatedRound.Text
