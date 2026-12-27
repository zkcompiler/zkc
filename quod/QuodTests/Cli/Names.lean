module

public import QuodTests.Support.PrintedText
public meta import QuodTests.Support.SourceText
meta import QuodTests.Frontend.Units
import QuodTests.Frontend.Units

/-!
# The names of the data of a text

The kernel compares the values of a module under the names that the text has. So a module with every
value of a text, two of them under the name of each other, is refused: two definitions, the numbers
that the goals of two schemes read, and the two schemes. Of a definition whose body is left out the
kernel finds that the text gives no code, and of one that calls it that it is not whole.
-/

namespace QuodTests.Cli.Names

open Quod.Printer Quod.Frontend QuodTests.Frontend

/-- Two definitions of one signature, two that are not whole, and two schemes with one goal, whose
bound reads another number in each. -/
@[expose] public def characters : List Nat := characters% "module names
use arithmetic 1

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

/-- The module of what a text gives, in which the two names of each pair stand in the place of each
other. -/
public meta def exchanged (space : Lean.Name) (pairs : List (Lean.Name × Lean.Name))
    (read : Except Refusal Module) : String :=
  match read with
  | .error refusal => refusal.shown
  | .ok made => ({ made.source space [] with
      declarations := made.data.map fun one => { one with
        name := ((pairs ++ pairs.map (·.swap)).lookup one.name).getD one.name } } : Source).text

printed_module (exchanged `Exchanged [(`once.code, `square.code), (`once.linked, `square.linked)]
  (Units.reading characters))
refuses_data (Units.reading characters) Exchanged

namespace Goals

printed_module (exchanged `Renumbered [(`Narrow.numbers, `Wide.numbers)] (Units.reading characters))
refuses_data (Units.reading characters) Renumbered

/-- The two schemes have the same goals, so their numbers alone tell them apart. -/
example : Printed.Narrow.goals = Printed.Wide.goals := by kernel_rfl

/-- Each scheme is right in this module, so what is refused is the name of a part of it. -/
example : (Renumbered.Narrow.scheme, Renumbered.Wide.scheme) =
    (Printed.Narrow.scheme, Printed.Wide.scheme) := by kernel_rfl

end Goals

namespace Schemes

printed_module (exchanged `Exchanged [(`Narrow.scheme, `Wide.scheme)] (Units.reading characters))
refuses_data (Units.reading characters) Exchanged

/-- Each part has its value in this module, so what is refused is the name of a scheme. -/
example : (Exchanged.Narrow.numbers, Exchanged.Wide.numbers) =
    (Printed.Narrow.numbers, Printed.Wide.numbers) := by kernel_rfl

end Schemes

end QuodTests.Cli.Names
