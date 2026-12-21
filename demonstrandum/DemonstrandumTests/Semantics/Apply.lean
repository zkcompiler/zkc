module

import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Types.Size

/-! A typed function at a symbolic length, called as the interpreter calls it: by its key, on
a list of written values. -/

namespace DemonstrandumTests.Semantics.Apply

open Demonstrandum Quod.Datum

def carrier (F : Type) : Carriers := fun key => if key == key% "field" then F else Unit

/-- A table of two to `exponent` field elements. -/
def table (exponent : Size) : Ty := .sequence (.primitive key% "field") (Size.two exponent)

/-- The exponent of the larger table: one more than the natural. -/
def larger : Size := (Size.parameter 0).add (.literal 1)

/-- A table of `2 ^ (m + 1)` field elements folded by a challenge to one of `2 ^ m`. -/
def fold : FunctionDecl :=
  ⟨key% "table.fold", ⟨1, []⟩, [table larger, .primitive key% "field"], table (.parameter 0),
    false, false⟩

def vocabulary : Vocabulary := ⟨[⟨key% "field", false⟩], [fold], [], []⟩

/-- The length of the larger table at a use is two to one more than the use's natural. -/
theorem length_larger (naturals : List Nat) :
    (Size.two larger).eval naturals [] = 2 ^ (naturals.getD 0 0 + 1) := by
  rw [larger, Size.eval_two, Size.eval_add, Size.eval_parameter, Size.eval_literal]

/-- The length of the smaller table at a use is two to the use's natural. -/
theorem length_smaller (naturals : List Nat) :
    (Size.two (.parameter 0)).eval naturals [] = 2 ^ naturals.getD 0 0 := by
  rw [Size.eval_two, Size.eval_parameter]

/-- The library's fold at the lengths that the declared sizes have at the naturals of a use: a
position of a table is the same number at either length. -/
def foldAt {F : Type} (folded : (m : Nat) → (Fin (2 ^ (m + 1)) → F) → F → (Fin (2 ^ m) → F))
    (naturals : List Nat) (entries : Fin ((Size.two larger).eval naturals []) → F)
    (challenge : F) : Fin ((Size.two (.parameter 0)).eval naturals []) → F :=
  fun position =>
    folded (naturals.getD 0 0)
      (fun entry => entries (Fin.cast (length_larger naturals).symm entry)) challenge
      (Fin.cast (length_smaller naturals) position)

/-- The library writes the fold at the reader's types, for every length. -/
def interpretation (F : Type) [Inhabited F] [DecidableEq F]
    (folded : (m : Nat) → (Fin (2 ^ (m + 1)) → F) → F → (Fin (2 ^ m) → F)) :
    Interpretation vocabulary where
  checked := rfl
  equal := fun key => by
    unfold carrier
    split <;> infer_instance
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := carrier F
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(default : F)⟩
    · exact ⟨()⟩
  functions :=
    ((.total fun statics (entries, challenge, ()) => foldAt folded statics.naturals entries challenge :
      FunctionMeaning (carrier F) fold), ())

/-- On the list of the two written arguments, at a symbolic length, the call is the typed
fold, written. The list is a written tuple by definition, so the theorem applies as a term.
It does not apply by rewriting or by simplification: the list is not written as `encodeAll`,
and the typed arguments have their types only after `El` unfolds. How a step of an equation
uses this fact is for `Derive` to settle, with its measurement. -/
example (F : Type) [Inhabited F] [DecidableEq F]
    (folded : (m : Nat) → (Fin (2 ^ (m + 1)) → F) → F → (Fin (2 ^ m) → F)) (m : Nat)
    (entries : El (carrier F) ((table larger).eval [m] [] [])) (challenge : F) :
    (interpretation F folded).apply key% "table.fold" ⟨[m], []⟩
        [encode (carrier F) ((table larger).eval [m] [] []) entries,
         encode (carrier F) (.primitive key% "field") challenge] =
      .ok (encode (carrier F) ((table (.parameter 0)).eval [m] [] [])
        (foldAt folded [m] entries challenge)) :=
  (interpretation F folded).apply_encodeAll key% "table.fold" fold _ rfl ⟨[m], []⟩ rfl
    (entries, challenge, ())

end DemonstrandumTests.Semantics.Apply
