module

import Demonstrandum.Semantics.Spec.Value

/-! The typed image of a written type, at symbolic static parameters and at an interpretation
given by keys, is the Lean type that a reader expects, by evaluation in the kernel. -/

namespace DemonstrandumTests.Semantics.Value

open Demonstrandum Quod.Datum

/-- An interpretation's carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key == ⟨"field"⟩ then F else if key == ⟨"group"⟩ then G else Unit

example (F G : Type) : carrier F G ⟨"field"⟩ = F := rfl
example (F G : Type) : carrier F G ⟨"group"⟩ = G := rfl

/-- Layer `i` of `r` layers has `n / 2 ^ i` field elements. -/
def layers : Ty :=
  .sequence (.sequence (.primitive ⟨"field"⟩)
    (.div (.parameter 0) (.pow (.literal 2) (.index 0)))) (.parameter 1)

example (F G : Type) (n r : Nat) :
    El (carrier F G) (layers.eval [n, r] [] []) = ((i : Fin r) → Fin (n / 2 ^ i.val) → F) :=
  rfl

/-- A family parameter stays a parameter. -/
example (F G : Type) (message : List Nat → GroundTy) (r : Nat) :
    El (carrier F G) ((Ty.sequence (.parameter 0 [.index 0]) (.parameter 0)).eval [r] [message] []) =
      ((i : Fin r) → El (carrier F G) (message [i.val])) :=
  rfl

example (F G : Type) :
    El (carrier F G) ((Ty.tuple [.primitive ⟨"group"⟩, .bounded (.literal 5), .handle ⟨"vector"⟩]).eval [] [] []) =
      (G × Fin 5 × Handle ⟨"vector"⟩ × Unit) :=
  rfl

end DemonstrandumTests.Semantics.Value
