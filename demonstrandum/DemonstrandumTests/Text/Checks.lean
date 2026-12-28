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
verifier alone applies the definition. Where the check is another expression the verifier computes
all of it, also where it applies a function of a unit. So where a function has no value at a claim,
a prover stops at a check that has it in an argument of a definition, and at another one it goes on.
The text says so as the code does it.
-/

namespace DemonstrandumTests.Text.Checks

open Quod.Datum Quod.Frontend QuodTests.Frontend Demonstrandum Demonstrandum.Text
open Forms (units records)

/-- Protocols with a check between two messages: a definition that is applied, the same in brackets,
one that computes what may have no value, an expression, and a function of the language that is
applied. -/
def characters : List Nat := characters% "module checks

use arithmetic 1
use inverse 1

def near(x: field, y: field, z: field) -> bool: x * y == z

def fixed(x: field) -> bool: field::inv(x) == x

protocol Applied roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V near(field::inv(h), a, h)
    b <- send x to V

protocol Bracketed roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V (near(field::inv(h), a, h))
    b <- send x to V

protocol Within roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V fixed(h)
    b <- send x to V

protocol Written roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V field::inv(h) * a == h
    b <- send x to V

protocol Called roles(P, public V)(h: field @all, x: field @P):
    a <- send x to V
    guard @V data::eq<field>(field::inv(h), a)
    b <- send x to V
"

printed_text (elaborateWith units characters records)

/-- The code of the text, by what it is of. -/
def lines : List Line := [
  ⟨.definition key% "near", Printed.near.linked⟩,
  ⟨.definition key% "fixed", Printed.fixed.linked⟩,
  ⟨.live key% "Applied" [key% "P"],
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Applied" [key% "P", key% "V"],
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Applied", Printed.Applied.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Applied",
    Printed.Applied.linked.roleProgram? Printed.checks.vocabulary .decide⟩,
  ⟨.live key% "Bracketed" [key% "P"],
    Printed.Bracketed.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Bracketed" [key% "P", key% "V"],
    Printed.Bracketed.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Bracketed", Printed.Bracketed.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Bracketed",
    Printed.Bracketed.linked.roleProgram? Printed.checks.vocabulary .decide⟩,
  ⟨.live key% "Within" [key% "P"],
    Printed.Within.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Within" [key% "P", key% "V"],
    Printed.Within.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Within", Printed.Within.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Within",
    Printed.Within.linked.roleProgram? Printed.checks.vocabulary .decide⟩,
  ⟨.live key% "Written" [key% "P"],
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Written" [key% "P", key% "V"],
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Written", Printed.Written.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Written",
    Printed.Written.linked.roleProgram? Printed.checks.vocabulary .decide⟩,
  ⟨.live key% "Called" [key% "P"],
    Printed.Called.linked.roleProgram? Printed.checks.vocabulary (.live [0])⟩,
  ⟨.live key% "Called" [key% "P", key% "V"],
    Printed.Called.linked.roleProgram? Printed.checks.vocabulary (.live [0, 1])⟩,
  ⟨.heard key% "Called", Printed.Called.linked.hearer? Printed.checks.vocabulary⟩,
  ⟨.decision key% "Called",
    Printed.Called.linked.roleProgram? Printed.checks.vocabulary .decide⟩]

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
second message of `Applied` is not sent, nor is that of `Bracketed`. -/
example : ∀ protocol ∈ [key% "Applied", key% "Bracketed"],
    sends protocol 0 = some (1, some .stop) := by
  each_member kernel_rfl

/-- Where the verifier alone computes what has no value there, both are sent. -/
example : ∀ protocol ∈ [key% "Within", key% "Written", key% "Called"],
    sends protocol 0 = some (2, none) := by
  each_member kernel_rfl

/-- At another claim both are sent. -/
example : ∀ protocol ∈ [key% "Applied", key% "Bracketed", key% "Within", key% "Written",
    key% "Called"], sends protocol 1 = some (2, none) := by
  each_member kernel_rfl

end DemonstrandumTests.Text.Checks
