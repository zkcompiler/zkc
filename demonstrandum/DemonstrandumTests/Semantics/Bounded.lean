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

-- Position two below three is the natural two.
example : model.apply Core.boundedNatural.key ⟨[3], []⟩ [.nat 2] = .ok (.nat 2) := by
  kernel_rfl

-- The control: the natural three is no position below three, so it is the natural of none.
example : model.apply Core.boundedNatural.key ⟨[3], []⟩ [.nat 3] = .error .fault := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.boundedIs.key ⟨[2], []⟩ [.nat 0, .nat 1] = .ok (.bool false) :=
  model.apply_boundedIs 2 0 ⟨1, by decide⟩
example : model.apply Core.boundedOf.key ⟨[3], []⟩ [.nat 3] = .ok (.inject 0 (.tuple [])) :=
  model.apply_boundedOf 3 3
example : model.apply Core.boundedNatural.key ⟨[3], []⟩ [.nat 2] = .ok (.nat 2) :=
  model.apply_boundedNatural 3 ⟨2, by decide⟩

-- The core's functions, in the order of their keys: a shorter name first, and of two names of
-- one length the one whose bytes are the smaller number.
example : Core.vocabulary.functions.map (·.key) =
    [Core.natLt.key, Core.boolOr.key, Core.dataEq.key, Core.natAdd.key, Core.natMul.key,
      Core.boolAnd.key, Core.boolNot.key, Core.boundedIs.key, Core.boundedOf.key,
      Core.boundedAdd.key, Core.coinDecode.key, Core.formatRead.key, Core.boundedBits.key,
      Core.boundedLeft.key, Core.boundedPair.key, Core.bytesConcat.key, Core.formatWrite.key,
      Core.sequenceGet.key, Core.boundedSplit.key, Core.sequenceItem.key,
      Core.boundedNatural.key, Core.boundedReverse.key, Core.sequenceAppend.key,
      Core.sequenceChunks.key, Core.sequenceUpdate.key] := rfl

end DemonstrandumTests.Semantics.Bounded
