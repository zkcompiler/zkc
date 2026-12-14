module

import Demonstrandum.Semantics.Checked.Description
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Spec.Eval
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Description.Packing
import Quod.Store.Programs
import QuodTests.Description.Calls

/-!
# Checked programs and their origins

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

/-! Recover the effect bounds directly from the public batch interface. In particular
nothing requires the caller to provide a separate definition and prove that it came
from the same instance. -/

section Installation

variable {v : Vocabulary} (I : Interpretation v) {g : Store} {entry : Digest}
  {root : ResolvedDescription} {prover verifier decide : Resolved}
  (installed : g.programsFor v entry Description.sides = some (root, [prover, verifier, decide]))
  (sizes : List Nat) (args : List (Val I.carrier))

include installed

example (publicCoin : root.source.publicCoin = true)
    (count : sizes.length = verifier.signature.naturals)
    (inputs : ReadsAll I (groundAll sizes [] [] verifier.signature.parameters) args) :
    Safe I (fun op => Core.heardOrDrawn op.declaration.key = true)
      (Reads I (verifier.signature.result.eval sizes [] [])) (meaning I verifier sizes args) := by
  obtain ⟨_, _, _, reads⟩ := Store.programsFor_iff.mp installed
  have selected : root.program? v (.live root.source.signature.verifiers) = some verifier :=
    (reads.atPosition 1).symm
  obtain ⟨built, checked⟩ := ResolvedDescription.program_origin selected
  exact publicVerifier_safe I checked publicCoin built sizes args count inputs

example (publicCoin : root.source.publicCoin = true)
    (count : sizes.length = decide.signature.naturals)
    (inputs : ReadsAll I (groundAll sizes [] [] decide.signature.parameters) args) :
    Safe I (fun op => InterfaceBound.queries.admits op.declaration.key = true)
      (Reads I (decide.signature.result.eval sizes [] [])) (meaning I decide sizes args) := by
  obtain ⟨_, _, _, reads⟩ := Store.programsFor_iff.mp installed
  have selected : root.program? v .decide = some decide := (reads.atPosition 2).symm
  obtain ⟨built, checked⟩ := ResolvedDescription.program_origin selected
  exact publicDecision_safe I checked publicCoin built sizes args count inputs

-- Even without the public-coin predicate the decision can never communicate.
example (count : sizes.length = decide.signature.naturals)
    (inputs : ReadsAll I (groundAll sizes [] [] decide.signature.parameters) args) :
    Safe I (fun op => Core.isInteraction op.declaration.key = false)
      (Reads I (decide.signature.result.eval sizes [] [])) (meaning I decide sizes args) := by
  obtain ⟨_, _, valid, reads⟩ := Store.programsFor_iff.mp installed
  have selected : root.program? v .decide = some decide := (reads.atPosition 2).symm
  obtain ⟨built, checked⟩ := ResolvedDescription.program_origin selected
  exact decision_local I checked (ResolvedDescription.typed_of_checked valid) built
    sizes args count inputs

end Installation

end DemonstrandumTests.Semantics.Checked.Description
