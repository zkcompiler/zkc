module

import Demonstrandum.Bridge.Program.Restrict
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Least
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import Quod.Datum.Equality
import QuodTests.Description.Role

/-!
# The meaning under the least vocabulary

A definition that runs a body under a package, whose fillers declare an operation that they do
not mention: its meaning is computed with the least vocabularies and is the meaning of the code
as it was written. Then the laws, there and at the programs of the three-move protocol. The law
needs the check, and of it that the interpretation's vocabulary holds the headers: under a
smaller one a definition ends with a fault, and with its least vocabulary it runs.
-/

namespace DemonstrandumTests.Semantics.Least

open Demonstrandum Quod.Datum
open QuodTests.Description.Thread (vocabulary)
open QuodTests.Description.Role

/-! ## Code in hand -/

/-- No type and no function; the one operation is answered by the package. -/
def asked : Interpretation asking where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()

/-- The constant that the package answers with and the one that is called, and the state. -/
def outcome : Val (fun _ => Unit) := .tuple [.tuple [.bool true, .bool true], .bool false]

theorem outerInHand_checked : outerInHand.checked asking = true := by decide +kernel

-- The constants mention no operation, and the definition and the package that ask do.
example : (outer.least.vocabulary, (constant true).least.vocabulary) = (asking, .none) := by
  decide +kernel

example : meaning asked outerInHand [] [] = pure outcome := by kernel_rfl
example : meaning asked outerInHand.least [] [] = pure outcome := by kernel_rfl

example : meaning asked outerInHand.least = meaning asked outerInHand :=
  meaning_least asked outerInHand_checked

/-! ## The premise -/

/-- The interpretation of no declaration. -/
def nothing : Interpretation .none where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()

/-- A constant whose header declares an operation. -/
def declaring : Resolved := .mk (constant true) 0 [] [] [] []

-- The vocabulary of the interpretation does not hold the header, so the code is not checked in it.
example : declaring.checked .none = false := by decide +kernel
example : meaning nothing declaring [] [] = exit .fault := by kernel_rfl
example : meaning nothing declaring.least [] [] = pure (.bool true) := by kernel_rfl

/-! ## The programs of a protocol -/

/-- The verifier of the three-move protocol, from its description and from the least one. -/
def verifiers : Option (Resolved × Resolved) :=
  return (← source.roleProgram? vocabulary verifier,
    ← source.least.roleProgram? vocabulary verifier)

example : (verifiers.map fun (code, least) => decide (code = least)) = some false := by
  decide +kernel

-- At every interpretation the two programs have one meaning, as projection gives them and
-- restricted to what they reach.
example (I : Interpretation vocabulary) :
    (source.least.roleProgram? vocabulary verifier).map (meaning I) =
      (source.roleProgram? vocabulary verifier).map (meaning I) := by
  obtain ⟨code, found⟩ : ∃ code, source.program? vocabulary verifier = some code :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨least, narrowed⟩ : ∃ code, source.least.program? vocabulary verifier = some code :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  unfold ResolvedDescription.roleProgram?
  rw [found, narrowed]
  exact congrArg some ((meaning_restrict I (ResolvedDescription.program_spec.mp narrowed).2).trans
    ((meaning_program_least I found narrowed).trans
      (meaning_restrict I (ResolvedDescription.program_spec.mp found).2).symm))

-- And so has the program with its own least vocabularies, which hold less than the protocol's.
example (I : Interpretation vocabulary) {code : Resolved}
    (found : source.program? vocabulary verifier = some code) :
    meaning I code.least = meaning I code :=
  meaning_least I (ResolvedDescription.program_spec.mp found).2

end DemonstrandumTests.Semantics.Least
