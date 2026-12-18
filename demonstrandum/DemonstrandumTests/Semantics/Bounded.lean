module

import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Spec.Signature
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-!
# The core's functions of positions, applied

At an interpretation of a vocabulary that declares neither, the comparison of a natural with a
position and the conversion of a natural to a position answer by their keys. The controls: a
second argument that is no position below the bound is a fault, a natural at the bound is no
position, and the law of the conversion at a bound says the first case there.
-/

namespace DemonstrandumTests.Semantics.Bounded

open Quod.Datum Demonstrandum

/-- An interpretation of the vocabulary that declares nothing. -/
def model : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

-- Position one below two is the natural one and is not the natural zero.
example : model.apply Core.boundedIs.key ⟨[2], []⟩ [.nat 1, .nat 1] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.boundedIs.key ⟨[2], []⟩ [.nat 0, .nat 1] = .ok (.bool false) := by
  kernel_rfl

-- The control: the natural two is no position below two, so nothing is compared with it.
example : model.apply Core.boundedIs.key ⟨[2], []⟩ [.nat 2, .nat 2] = .error .fault := by
  kernel_rfl

-- The natural two is a position below three, and the natural three is none.
example : model.apply Core.boundedOf.key ⟨[3], []⟩ [.nat 2] = .ok (.inject 1 (.nat 2)) := by
  kernel_rfl
example : model.apply Core.boundedOf.key ⟨[3], []⟩ [.nat 3] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.boundedIs.key ⟨[2], []⟩ [.nat 0, .nat 1] = .ok (.bool false) :=
  model.apply_boundedIs 2 0 ⟨1, by decide⟩
example : model.apply Core.boundedOf.key ⟨[3], []⟩ [.nat 3] = .ok (.inject 0 (.tuple [])) :=
  model.apply_boundedOf 3 3

-- The core's functions, in the order of their keys, begin with the two.
example : Core.vocabulary.functions.map (·.key) =
    [Core.boundedIs.key, Core.boundedOf.key, Core.coinDecode.key, Core.formatRead.key,
      Core.formatWrite.key, Core.sequenceGet.key, Core.sequenceItem.key] := rfl

end DemonstrandumTests.Semantics.Bounded
