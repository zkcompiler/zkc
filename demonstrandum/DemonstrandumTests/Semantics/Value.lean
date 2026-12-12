module

import Demonstrandum.Semantics.Spec.Value
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Size

/-! The typed image of a written type, at symbolic static parameters and at an interpretation
given by keys, is the Lean type that a reader expects: by evaluation in the kernel, and where a
size is symbolic, by the laws of the values of sizes. -/

namespace DemonstrandumTests.Semantics.Value

open Demonstrandum Quod.Datum

/-- An interpretation's carriers, by key. -/
def carrier (F G : Type) : Carriers := fun key =>
  if key == key% "field" then F else if key == key% "group" then G else Unit

example (F G : Type) : carrier F G key% "field" = F := rfl
example (F G : Type) : carrier F G key% "group" = G := rfl

/-- Two sequences are one ground type where their lengths are equal and their items are, at
each position. -/
theorem sequence_congr {length length' : Nat} {item : Fin length → GroundTy}
    {item' : Fin length' → GroundTy} (same : length = length')
    (items : ∀ (position : Nat) (below : position < length),
      item ⟨position, below⟩ = item' ⟨position, same ▸ below⟩) :
    GroundTy.sequence length item = .sequence length' item' := by
  subst same
  exact congrArg _ (funext fun position => items position.val position.isLt)

/-- The layer with `j` layers after it has `2 ^ (n + j)` field elements, of `r` layers. -/
def layers : Ty :=
  .sequence (.sequence (.primitive key% "field") (Size.two ((Size.parameter 0).add (.index 1))))
    (.parameter 1)

/-- The ground type that a reader expects of the layers: layer `i` of `r` has
`2 ^ (n + (r - i - 1))` field elements. -/
def layersAt (n r : Nat) : GroundTy :=
  .sequence r fun i => .sequence (2 ^ (n + (r - i.val - 1))) fun _ => .primitive key% "field"

/-- The layers at symbolic naturals are the ground type that a reader expects. -/
theorem eval_layers (n r : Nat) : layers.eval [n, r] [] [] = layersAt n r :=
  sequence_congr (Size.eval_parameter _ _ _) fun _ _ =>
    sequence_congr (by
      simp only [Size.eval_two, Size.eval_add, Size.eval_parameter, Size.eval_index]
      rfl) fun _ _ => rfl

example (F G : Type) (n r : Nat) :
    El (carrier F G) (layers.eval [n, r] [] []) =
      ((i : Fin r) → Fin (2 ^ (n + (r - i.val - 1))) → F) := by
  rw [eval_layers]
  rfl

/-- A family parameter stays a parameter. -/
example (F G : Type) (message : List Nat → GroundTy) (r : Nat) :
    El (carrier F G) ((Ty.sequence (.parameter 0 [.index 0]) (.parameter 0)).eval [r] [message] []) =
      ((i : Fin r) → El (carrier F G) (message [i.val])) := by
  have evaluated : (Ty.sequence (.parameter 0 [.index 0]) (.parameter 0)).eval [r] [message] [] =
      .sequence r fun i => message [i.val] :=
    sequence_congr (Size.eval_parameter _ _ _) fun _ _ => by
      show message [(Size.index 0).eval [r] _] = _
      rw [Size.eval_index]
      rfl
  rw [evaluated]
  rfl

example (F G : Type) :
    El (carrier F G) ((Ty.tuple [.primitive key% "group", .bounded (.literal 5),
        .handle key% "vector" [.literal 8] [.primitive key% "field"]]).eval [] [] []) =
      (G × Fin 5 × Handle key% "vector" [8] [.primitive key% "field"] × Unit) :=
  rfl

/-- A handle of a kind whose length is written over a round is, at a round, a handle at the
length's value there. -/
example (F G : Type) (n i : Nat) :
    El (carrier F G) ((Ty.handle key% "vector" [Size.two ((Size.parameter 0).add (.index 0))]
        [.primitive key% "field"]).eval [n] [] [i]) =
      Handle key% "vector" [2 ^ (n + i)] [.primitive key% "field"] := by
  show Handle _ [(Size.two ((Size.parameter 0).add (.index 0))).eval [n] [i]] _ = _
  rw [Size.eval_two, Size.eval_add, Size.eval_parameter, Size.eval_index]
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
example (F G : Type) (items : Array (Val (carrier F G))) :
    decode (carrier F G) (.tuple [.bool]) (.sequence items) = none := rfl
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.primitive key% "field"])
      (.handle key% "vector" [8] [.primitive key% "field"] name) = some ⟨name⟩ := rfl
-- A handle reads at its own kind, naturals and types only: a message of one length is not
-- heard as one of another, nor as one of another kind, nor as one of another type of item.
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.primitive key% "field"])
      (.handle key% "vector" [4] [.primitive key% "field"] name) = none := rfl
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.primitive key% "field"])
      (.handle key% "table" [8] [.primitive key% "field"] name) = none := rfl
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.primitive key% "field"])
      (.handle key% "vector" [8] [.primitive key% "group"] name) = none := rfl
-- The types of a kind are compared as ground types: a sequence of items at each position.
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.sequence 3 fun _ => .bounded 4])
      (.handle key% "vector" [8] [.sequence 3 fun position => .bounded (position.val / 3 + 4)]
        name) = some ⟨name⟩ := rfl
example (F G : Type) (name : Nat) :
    decode (carrier F G) (.handle key% "vector" [8] [.sequence 3 fun _ => .bounded 4])
      (.handle key% "vector" [8] [.sequence 3 fun position => .bounded (position.val + 4)]
        name) = none := rfl

-- Ground types have decidable equality, by the comparison.
example : (GroundTy.sequence 2 fun _ => .tuple [.bool, .nat]) =
    .sequence 2 fun position => .tuple [.bool, if position.val < 5 then .nat else .bytes] := by
  decide
example : GroundTy.handle key% "vector" [8] [.bool] ≠ .handle key% "vector" [8] [.nat] := by
  decide

-- At a symbolic length nothing evaluates, and the theorem gives the round trip: a table of
-- `2 ^ (n + (r - i - 1))` field elements for each layer `i` of `r`, written and read back.
example (F G : Type) (n r : Nat) (table : (i : Fin r) → Fin (2 ^ (n + (r - i.val - 1))) → F) :
    decode (carrier F G) (layers.eval [n, r] [] [])
      (encode (carrier F G) (layers.eval [n, r] [] []) (eval_layers n r ▸ table)) =
      some (eval_layers n r ▸ table) :=
  decode_encode (carrier F G) (layers.eval [n, r] [] []) _

/-! ## Sequences

A sequence is an array of values, read at a type whose items may differ by position. Each
example is evaluated by the kernel. -/

/-- Three naturals, the one at position `i` below `i + 5`. -/
def rising : GroundTy := .sequence 3 fun position => .bounded (position.val + 5)

-- It reads where every position reads, and a position of the result is the item there.
example (F G : Type) :
    (decode (carrier F G) rising (.sequence #[.nat 1, .nat 2, .nat 4])).map
      (fun typed => (typed ⟨1, by decide⟩).val) = some 2 := rfl
example (F G : Type) :
    (decode (carrier F G) rising (.sequence #[.nat 4, .nat 5, .nat 6])).map
      (fun typed => (typed ⟨2, by decide⟩).val) = some 6 := rfl

-- One item out of its own bound, and the whole does not read: 5 is below 6 and not below 5.
example (F G : Type) :
    (decode (carrier F G) rising (.sequence #[.nat 5, .nat 1, .nat 1])).isNone = true := rfl
example (F G : Type) :
    (decode (carrier F G) rising (.sequence #[.nat 1, .nat 5, .nat 1])).isSome = true := rfl

-- Nor does an array of another length.
example (F G : Type) :
    (decode (carrier F G) rising (.sequence #[.nat 1, .nat 2])).isNone = true := rfl

-- A typed sequence is written as the array of its items in order.
example (F G : Type) :
    encode (carrier F G) (.sequence 3 fun _ => .nat) (fun position => position.val + 7) =
      .sequence #[.nat 7, .nat 8, .nat 9] := rfl

/-- A computation at each position gives the positions in order: with a state that counts,
position `i` holds `i`. -/
example : ((collect (m := StateM Nat) 4 (β := fun _ => Nat)
    fun _ => modifyGet fun count => (count, count + 1)).run 0).1 ⟨3, by decide⟩ = 3 := rfl
example : ((collect (m := StateM Nat) 4 (β := fun _ => Nat)
    fun _ => modifyGet fun count => (count, count + 1)).run 0).2 = 4 := rfl

/-! ## A fact at every position

The positions are read by recursion on their number. -/

example : everyPosition 0 (fun _ => false) = true := rfl
example : everyPosition 4 (fun position => decide (position.val < 4)) = true := rfl
example : [0, 1, 2, 3].map (fun missing => everyPosition 4 (fun position =>
    decide (position.val ≠ missing))) = [false, false, false, false] := rfl

end DemonstrandumTests.Semantics.Value
