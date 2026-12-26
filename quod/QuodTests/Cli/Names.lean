module

public import QuodTests.Support.PrintedText
public meta import QuodTests.Support.SourceText
meta import QuodTests.Frontend.Units
import QuodTests.Frontend.Units

/-!
# The names of the data of a text

The kernel compares the values of a module under the names that the text has. So a module with every
value of a text, two of them under the name of each other, is refused. Of a definition whose body is
left out the kernel finds that the text gives no code, and of one that calls it that it is not
whole.
-/

namespace QuodTests.Cli.Names

open Quod.Printer Quod.Frontend QuodTests.Frontend

/-- Two definitions of one signature, and two that are not whole. -/
@[expose] public def characters : List Nat := characters% "module names
use arithmetic 1

def once(x: field) -> field: x
def square(x: field) -> field: x * x
def low(x: field) -> field = given
def high(x: field) -> field: low(x) + x
"

printed_text (elaborateWith Units.units characters)

/-- The module of what a text gives, in which `once` and `square` have the name of each other. -/
public meta def exchanged (read : Except Refusal Module) : String :=
  match read with
  | .error refusal => refusal.shown
  | .ok made => ({ made.source `Exchanged [] with
      declarations := made.data.map fun one => { one with
        name := match one.name with
          | .str `once part => .str `square part
          | .str `square part => .str `once part
          | name => name } } : Source).text

printed_module (exchanged (elaborateWith Units.units characters))
refuses_data (elaborateWith Units.units characters) Exchanged

end QuodTests.Cli.Names
