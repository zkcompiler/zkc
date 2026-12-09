module

import Demonstrandum.Semantics.Spec.Value

/-! The typed image of a written type, at symbolic static parameters and at an interpretation
given by keys, is the Lean type that a reader expects, by evaluation in the kernel. -/

namespace DemonstrandumTests.Semantics.Value

open Demonstrandum Quod.Datum

/-- An interpretation's carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key == key% "field" then F else if key == key% "group" then G else Unit

example (F G : Type) : carrier F G key% "field" = F := rfl
example (F G : Type) : carrier F G key% "group" = G := rfl

/-- Layer `i` of `r` layers has `n / 2 ^ i` field elements. -/
def layers : Ty :=
  .sequence (.sequence (.primitive key% "field")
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
    El (carrier F G) ((Ty.tuple [.primitive key% "group", .bounded (.literal 5),
        .handle key% "vector" [.literal 8] [.primitive key% "field"]]).eval [] [] []) =
      (G × Fin 5 × Handle key% "vector" [8] × Unit) :=
  rfl

/-- A handle of a kind whose length is written over a round is, at a round, a handle at the
length's value there. -/
example (F G : Type) (n i : Nat) :
    El (carrier F G) ((Ty.handle key% "vector" [.div (.parameter 0) (.pow (.literal 2) (.index 0))]
        [.primitive key% "field"]).eval [n] [] [i]) = Handle key% "vector" [n / 2 ^ i] :=
  rfl

end DemonstrandumTests.Semantics.Value
