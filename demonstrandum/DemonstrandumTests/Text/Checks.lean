module

public import QuodTests.Support.PrintedText
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Text.Meaning
import DemonstrandumTests.Text.Forms
import DemonstrandumTests.Text.Passages
import QuodTests.Support.KernelRfl
import QuodTests.Support.TextLines
meta import DemonstrandumTests.Text.Forms

/-!
# Who computes what a check asks

A check that applies a definition of the text has arguments, and each side computes them. The
verifier alone applies the definition. Where the check is an expression the verifier computes all of
it. So where a function has no value at a claim, a prover stops at a check of the first kind, and at
one of the second it goes on. The text says so as the code does it.
-/

namespace DemonstrandumTests.Text.Checks

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open Forms (units records)

/-- Two protocols with one check, spelled in two ways, between two messages. -/
def characters : List Nat := characters% "module checks

use arithmetic 1
use inverse 1

def near(x: field, y: field, z: field) -> bool: x * y == z

protocol Applied roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V near(field::inv(h), a, h)
    b <- send x to V

protocol Written roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V field::inv(h) * a == h
    b <- send x to V
"

printed_text (elaborateWith units characters records)

/-- The code of the text, by what it is of. -/
def lines : List Line := [
  ⟨.definition key% "near", Printed.near.linked⟩,
  ⟨.live key% "Applied" [key% "P"],
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Applied" [key% "P", key% "V"],
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Applied", Printed.Applied.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Applied",
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary .decide⟩,
  ⟨.live key% "Written" [key% "P"],
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Written" [key% "P", key% "V"],
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Written", Printed.Written.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Written",
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary .decide⟩]

theorem code_as_said : Says Printed.checks.vocabulary records characters lines := by
  text_says

theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

/-! ## Runs -/

/-- The function in the place of the inverse. It has no value at zero. -/
def inverse (x : Nat) : Option Nat := if x = 0 then none else some (x + 5)

/-- The sum, the inverse and the product. -/
def functions : FunctionMeanings (fun _ => Nat) Printed.checks.vocabulary.functions :=
  (.total fun _ values => weighted 1 2 values.1 values.2.1,
    .guarded rfl fun _ values => inverse values.1,
    .total fun _ values => weighted 3 5 values.1 values.2.1, ())

theorem checked : Printed.checks.vocabulary.check = .ok () := by kernel_rfl

/-- How many messages the prover of a protocol sends at this claim, and how its run ends where it
ends without a value. -/
def sends (protocol : Key) (claim : Nat) : Option (Nat × Option Ending) := do
  let line ← lines.find? (·.subject = .live protocol [key% "P"])
  let (ended, asked) ← seenOf checked functions (← line.code) [0, 1]
    [.primitive key% "field" claim, .primitive key% "field" 7]
  return (asked.length, ended.getLeft?)

/-- **A check can stop the prover.** At the claim zero an argument of `near` has no value, and the
second message of `Applied` is not sent. That of `Written` is. -/
example : sends key% "Applied" 0 = some (1, some .stop) ∧
    sends key% "Written" 0 = some (2, none) := by
  constructor <;> kernel_rfl

/-- At another claim both are sent. -/
example : sends key% "Applied" 1 = some (2, none) ∧ sends key% "Written" 1 = some (2, none) := by
  constructor <;> kernel_rfl

end DemonstrandumTests.Text.Checks
