module

import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Signature

/-! A typed function at a symbolic length, called as the interpreter calls it: by its key, on
a list of written values. -/

namespace DemonstrandumTests.Semantics.Apply

open Demonstrandum Quod.Datum

def carrier (F : Type) : Carriers := fun key => if key == key% "field" then F else Unit

/-- A table of `n` field elements folded by a challenge to one of `n / 2`. -/
def fold : FunctionDecl :=
  ⟨key% "table.fold", ⟨1, []⟩,
    [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"],
    .sequence (.primitive key% "field") (.div (.parameter 0) (.literal 2)), false, false⟩

def vocabulary : Vocabulary := ⟨[⟨key% "field", false⟩], [fold], [], []⟩

/-- The library writes the fold at the reader's types, for every length. -/
def interpretation (F : Type) [Inhabited F]
    (folded : (n : Nat) → (Fin n → F) → F → (Fin (n / 2) → F)) : Interpretation vocabulary where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  carrier := carrier F
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(default : F)⟩
    · exact ⟨()⟩
  functions :=
    ((fun statics (table, challenge, ()) => folded (statics.naturals.getD 0 0) table challenge :
      FunctionMeaning (carrier F) fold), ())

/-- On the list of the two written arguments, at a symbolic length, the call is the typed
fold, written. The list is a written tuple by definition, so the theorem applies as a term.
It does not apply by rewriting or by simplification: the list is not written as `encodeAll`,
and the typed arguments have their types only after `El` unfolds. How a step of an equation
uses this fact is for `Derive` to settle, with its measurement. -/
example (F : Type) [Inhabited F] (folded : (n : Nat) → (Fin n → F) → F → (Fin (n / 2) → F))
    (n : Nat) (table : Fin n → F) (challenge : F) :
    (interpretation F folded).apply key% "table.fold" ⟨[n], []⟩
        [encode (carrier F) (.sequence n fun _ => .primitive key% "field") table,
         encode (carrier F) (.primitive key% "field") challenge] =
      .ok (encode (carrier F) (.sequence (n / 2) fun _ => .primitive key% "field")
        (folded n table challenge)) :=
  (interpretation F folded).apply_encodeAll key% "table.fold" fold _ rfl ⟨[n], []⟩
    (table, challenge, ())

end DemonstrandumTests.Semantics.Apply
