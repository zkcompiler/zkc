module

import Demonstrandum.Semantics.Spec.Eval
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Description.Packing
import QuodTests.Description.Calls

/-!
# Two public operands of a decision

Two public operands have the same type after a call. Both decisions check. Test their
meanings on independent claim and message bits to detect capture of the old operand.
-/

namespace DemonstrandumTests.Semantics.Checked.Description

open Quod.Datum QuodTests.Description.Calls Demonstrandum

def model : Interpretation words where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => inferInstance
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  functions := ()

def reading (position : Nat) : Option Resolved := do
  let parent ← (decision (readAfterCall position)).toOption
  let child ← (decision sendBit).toOption
  let code := Resolved.mk parent 0 [] [] [(.mk child 0 [] [] [] [], [])] []
  guard (code.checked words)
  return code

def replay (position : Nat) (claim message : Bool) :=
  (reading position).map fun code =>
    meaning model code [] [.bool claim, .tuple [.tuple [.bool message]]]

example (claim message : Bool) : replay 2 claim message = some (pure (.bool message)) := by
  cases claim <;> cases message <;> kernel_rfl

example (claim message : Bool) : replay 3 claim message = some (pure (.bool claim)) := by
  cases claim <;> cases message <;> kernel_rfl

end DemonstrandumTests.Semantics.Checked.Description
