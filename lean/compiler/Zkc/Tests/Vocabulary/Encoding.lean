import Zkc.Vocabulary.Encoding

/-!
The encoder of a package's keys (`Bindings.encoder`), evaluated by the kernel (`decide +kernel`) on closed keys:
the encodings of type keys, row keys and law keys, standard and of a project, written out as
lists, and two distinct keys of each kind with distinct encodings.
-/

namespace Zkc.Vocabulary.EncodingTests

open Zkc.Core
open Zkc.Vocabulary.Project

/-- A package that binds no primitive. -/
def bindings : Bindings := {}

/-- Its encoder. -/
abbrev encoder : VocabEncoder bindings.vocabulary := bindings.encoder

/-! ## Type keys -/

example : encoder.typeKey (.inl (.field .koalaBear)) = [0, 0, 0] := by decide +kernel
example : encoder.typeKey (.inl (.nonzero .koalaBear4)) = [0, 1, 1] := by decide +kernel
example : encoder.typeKey (.inl (.group .gt)) = [0, 2, 2] := by decide +kernel
-- 300 is `[172, 2]` in LEB128.
example : encoder.typeKey (.inr (.natural 300)) = [1, 0, 172, 2] := by decide +kernel
example : encoder.typeKey (.inr (.moduleRef 5)) = [1, 1, 5] := by decide +kernel
example :
    encoder.typeKey (.inr (.type (.nominal "ab") (.cons (.natural 1) .nil))) =
      [1, 2, 7, 2, 97, 98, 1, 0, 1, 0] := by decide +kernel
example :
    encoder.typeKey (.inr (.type (.opaqueMember 3 "é") .nil)) =
      [1, 2, 11, 3, 2, 195, 169, 0] := by decide +kernel

example : encoder.typeKey (.inl (.field .koalaBear)) ≠ encoder.typeKey (.inl (.nonzero .koalaBear)) := by
  decide +kernel
example : encoder.typeKey (.inr (.type .tuple .nil)) ≠ encoder.typeKey (.inr (.type .nat .nil)) := by
  decide +kernel
example : encoder.typeKey (.inl (.field .koalaBear)) ≠ encoder.typeKey (.inr (.natural 0)) := by
  decide +kernel

/-! ## Row keys -/

example : encoder.rowKey (.inl (.field .mul .koalaBear4 .nonzero)) = [0, 0, 2, 1, 1] := by decide +kernel
example : encoder.rowKey (.inl (.group .scale (.group .g1))) = [0, 1, 4, 1, 0] := by decide +kernel
example :
    encoder.rowKey (.inl (.seq .inner (.sized (.atom (.field .bls12381Fr)) 4) (some 8))) =
      [0, 2, 5, 1, 0, 0, 2, 4, 1, 8] := by decide +kernel
example : encoder.rowKey (.inl (.seq .sum (.atom (.field .koalaBear)) none)) = [0, 2, 3, 0, 0, 0, 0] := by
  decide +kernel
example : encoder.rowKey (.inl (.hash (.shake256 64))) = [0, 3, 3, 64] := by decide +kernel
example : encoder.rowKey (.inl .pair) = [0, 4] := by decide +kernel
example :
    encoder.rowKey (.inr ⟨"poseidon", .nil⟩) = [1, 8, 112, 111, 115, 101, 105, 100, 111, 110, 0] := by
  decide +kernel

example :
    encoder.rowKey (.inr ⟨"poseidon", .cons (.type (.nominal "é") .nil) .nil⟩) =
      [1, 8, 112, 111, 115, 101, 105, 100, 111, 110, 1, 2, 7, 2, 195, 169, 0, 0] := by
  decide +kernel

example : encoder.rowKey (.inl (.hash (.shake128 32))) ≠ encoder.rowKey (.inl (.hash (.shake256 32))) := by
  decide +kernel
example :
    encoder.rowKey (.inl (.seq .add (.atom (.field .koalaBear)) none)) ≠
      encoder.rowKey (.inl (.seq .add (.atom (.field .koalaBear)) (some 0))) := by decide +kernel
example : encoder.rowKey (.inr ⟨"a", .nil⟩) ≠ encoder.rowKey (.inr ⟨"b", .nil⟩) := by decide +kernel

/-! ## Law keys -/

example : encoder.lawKey (.uniform (.nominal (.field .koalaBear))) = [0, 7, 2, 0, 0] := by decide +kernel
example : encoder.lawKey (.uniform (.seq .bool (some 2))) = [0, 3, 0, 1, 2] := by decide +kernel
example :
    encoder.lawKey (.uniform (.tuple (.cons .bool (.cons (.fin 256) .nil)))) =
      [0, 4, 1, 0, 1, 2, 128, 2, 0] := by decide +kernel

example :
    encoder.lawKey (.uniform (.nominal (.field .koalaBear))) ≠
      encoder.lawKey (.uniform (.nominal (.nonzero .koalaBear))) := by decide +kernel
example : encoder.lawKey (.uniform (.fin 2)) ≠ encoder.lawKey (.uniform (.fin 3)) := by decide +kernel

/-! ## Injectivity for this package -/

example : encoder.Injective := bindings.encoder_injective

end Zkc.Vocabulary.EncodingTests
