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

/-! ## The two forms -/

-- A typed value in the universal form, by evaluation.
example (F G : Type) (element : G) (count : Fin 5) :
    encode (carrier F G) (.tuple [.primitive key% "group", .bounded 5]) (element, count, ()) =
      .tuple [.primitive key% "group" element, .nat count.val] := rfl

example (F G : Type) (scalar : F) :
    encode (carrier F G) (.variant [.tuple [], .primitive key% "field"]) (.inr (.inl scalar)) =
      .inject 1 (.primitive key% "field" scalar) := rfl

-- A value reads at the type whose shape it has, and at no other.
example (F G : Type) (element : G) :
    decode (carrier F G) (.primitive key% "group") (.primitive key% "group" element) =
      some element := rfl
example (F G : Type) (element : G) :
    decode (carrier F G) (.primitive key% "field") (.primitive key% "group" element) = none := rfl
example (F G : Type) :
    decode (carrier F G) (.bounded 5) (.nat 5) = none := rfl
example (F G : Type) (items : List (Val (carrier F G))) :
    decode (carrier F G) (.tuple [.bool]) (.sequence items) = none := rfl
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8]) (.handle name) = some ⟨name⟩ := rfl

-- At a symbolic length nothing evaluates, and the theorem gives the round trip: a table of
-- `n / 2 ^ i` field elements for each of `r` layers, written and read back.
example (F G : Type) (n r : Nat) (table : (i : Fin r) → Fin (n / 2 ^ i.val) → F) :
    decode (carrier F G) (layers.eval [n, r] [] [])
      (encode (carrier F G) (layers.eval [n, r] [] []) table) = some table :=
  decode_encode (carrier F G) (layers.eval [n, r] [] []) table

end DemonstrandumTests.Semantics.Value
