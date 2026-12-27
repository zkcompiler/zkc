module

public import QuodTests.Support.PrintedText
public meta import QuodTests.Support.SourceText
meta import QuodTests.Frontend.Units
import QuodTests.Frontend.Units

/-!
# The names of the data of a text

The kernel compares the values of a module under the names that the text has. So a module with every
value of a text, two of them under the name of each other, is refused: two kinds of oracle message,
two definitions, the numbers that the goals of two schemes read, and the two schemes. All else in
each of these modules is right. Of a definition whose body is left out the kernel finds that the
text gives no code, and of one that calls it that it is not whole.

Two schemes may have a part alike. The record of each is written with the names of its own parts,
and it cannot leave out the numbers that its goals read.
-/

namespace QuodTests.Cli.Names

open Quod.Printer Quod.Frontend QuodTests.Frontend

/-- Two kinds, two definitions of one signature, two that are not whole, and two schemes with one
goal, whose bound reads another number in each. -/
@[expose] public def characters : List Nat := characters% "module names
use arithmetic 1

kind entries = sequence::item<4, nat>
kind words = sequence::item<2, nat>

def once(x: field) -> field: x
def square(x: field) -> field: x * x
def low(x: field) -> field = given
def high(x: field) -> field: low(x) + x

protocol Say roles(P, public V)(claim: bool @all, x: field @P):
    a <- send x to V
    guard @V claim

relation Any of Say: claim

scheme Narrow of Say:
    relation = Any
    deployment = transcript(format = 0)
    goal soundness <= 1 / size<bool>

scheme Wide of Say:
    relation = Any
    deployment = transcript(format = 0)
    goal soundness <= 1 / size<field>
"

printed_text (Units.reading characters)

/-! ## Two names in the place of each other -/

exchanged_data (Units.reading characters) Kinds [(`entries.kind, `words.kind)]
exchanged_data (Units.reading characters) Definitions
  [(`once.code, `square.code), (`once.linked, `square.linked)]

/-- The two schemes have the same goals, so their numbers alone tell them apart. -/
example : Printed.Narrow.goals = Printed.Wide.goals := by kernel_rfl

exchanged_data (Units.reading characters) Numbers [(`Narrow.numbers, `Wide.numbers)]
exchanged_data (Units.reading characters) Schemes [(`Narrow.scheme, `Wide.scheme)]

/-! ## The record of a scheme -/

-- The two schemes have each part alike but the numbers.
#guard ["Narrow", "Wide"].all fun name =>
  (QuodTests.Printer.sourceOf (Units.reading characters)).contains s!"
def {name}.scheme : Scheme where
  stages := {name}.stages
  relation := {name}.relation
  choices := {name}.choices
  numbers := {name}.numbers
  goals := {name}.goals
"

/-- error: Fields missing: `numbers` -/
#guard_msgs in
example : Quod.Datum.Scheme where
  stages := Printed.Wide.stages
  relation := Printed.Wide.relation
  choices := Printed.Wide.choices
  goals := Printed.Wide.goals

end QuodTests.Cli.Names
