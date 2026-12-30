module

public import Demonstrandum.Semantics.Checked.Reads

/-!
# Values without lengths

The type of a sequence says its length, and at a size that is not known two ways to write one
length give two types. A *shape* is a type without its sizes, and a value of the shape of a
sequence is a function of all naturals. So a computation of values of shapes meets no length in a
type, and a length is in it only where the computation reads one, as a loop reads its bound.

`Shape.Is` says that a value of the interpreter is such a value, at the lengths that it has.
`Shape.write` writes a value of a shape at a ground type, which says the lengths, and
`Shape.loosen` gives a typed value without its lengths. `Shape.Written` says what code reads of
typed arguments.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A type without its sizes. -/
inductive Shape where
  | bool | nat | bytes
  | primitive (key : Key)
  | sequence (item : Shape)
  | tuple (items : List Shape)

variable (carrier : Carriers)

mutual

/-- The values of a shape. -/
def Shape.Value : Shape → Type
  | .bool => Bool
  | .nat => Nat
  | .bytes => ByteArray
  | .primitive key => carrier key
  | .sequence item => Nat → item.Value
  | .tuple items => Shape.Values items
termination_by structural shape => shape

/-- A value of each of some shapes. -/
def Shape.Values : List Shape → Type
  | [] => Unit
  | shape :: rest => shape.Value × Shape.Values rest
termination_by structural shapes => shapes

end

variable {carrier}

mutual

/-- Whether a value of the interpreter is a value of a shape at some lengths: the items of a
sequence are the values at the places below its length. -/
def Shape.Is : (shape : Shape) → Val carrier → shape.Value carrier → Prop
  | .bool, value, known => value = .bool known
  | .nat, value, known => value = .nat known
  | .bytes, value, known => value = .bytes known
  | .primitive key, value, known => value = .primitive key known
  | .sequence item, value, known => ∃ items : Array (Val carrier), value = .sequence items ∧
      ∀ (place : Nat) (below : place < items.size), item.Is items[place] (known place)
  | .tuple shapes, value, known => ∃ items, value = .tuple items ∧ Shape.AllAre shapes items known
termination_by structural shape => shape

/-- Whether values of the interpreter are values of shapes, one by one. -/
def Shape.AllAre : (shapes : List Shape) → List (Val carrier) → Shape.Values carrier shapes → Prop
  | [], values, _ => values = []
  | shape :: rest, values, known => ∃ first others, values = first :: others ∧
      shape.Is first known.1 ∧ Shape.AllAre rest others known.2
termination_by structural shapes => shapes

end

/-! ## The shape of a type -/

mutual

/-- Whether a written type is of a shape. -/
def Shape.of : Shape → Ty → Bool
  | .bool, .bool => true
  | .nat, .nat => true
  | .nat, .bounded _ => true
  | .bytes, .bytes => true
  | .primitive key, .primitive found => key == found
  | .sequence item, .sequence type _ => item.of type
  | .tuple shapes, .tuple types => Shape.ofAll shapes types
  | _, _ => false
termination_by structural shape => shape

/-- Whether written types are of shapes, one by one. -/
def Shape.ofAll : List Shape → List Ty → Bool
  | [], [] => true
  | shape :: rest, type :: types => shape.of type && Shape.ofAll rest types
  | _, _ => false
termination_by structural shapes => shapes

end

mutual

/-- Whether a ground type is of a shape. -/
def Shape.At : Shape → GroundTy → Prop
  | .bool, .bool => True
  | .nat, .nat => True
  | .nat, .bounded _ => True
  | .bytes, .bytes => True
  | .primitive key, .primitive found => key = found
  | .sequence item, .sequence _ types => ∀ position, item.At (types position)
  | .tuple shapes, .tuple types => Shape.AtAll shapes types
  | _, _ => False
termination_by structural shape => shape

/-- Whether ground types are of shapes, one by one. -/
def Shape.AtAll : List Shape → List GroundTy → Prop
  | [], [] => True
  | shape :: rest, type :: types => shape.At type ∧ Shape.AtAll rest types
  | _, _ => False
termination_by structural shapes => shapes

end

mutual

/-- A value of a shape, written at a ground type of the shape. -/
def Shape.write : (shape : Shape) → GroundTy → shape.Value carrier → Val carrier
  | .bool, _, known => .bool known
  | .nat, _, known => .nat known
  | .bytes, _, known => .bytes known
  | .primitive key, _, known => .primitive key known
  | .sequence item, .sequence length types, known =>
    .sequence (Array.ofFn fun place : Fin length => item.write (types place) (known place))
  | .tuple shapes, .tuple types, known => .tuple (Shape.writeAll shapes types known)
  | _, _, _ => .tuple []
termination_by structural shape => shape

/-- Values of shapes, written at ground types of the shapes. -/
def Shape.writeAll : (shapes : List Shape) → List GroundTy → Shape.Values carrier shapes →
    List (Val carrier)
  | shape :: rest, type :: types, known =>
    shape.write type known.1 :: Shape.writeAll rest types known.2
  | _, _, _ => []
termination_by structural shapes => shapes

end

section
variable (missing : (key : Key) → carrier key)

mutual

/-- A value of each shape, for the places where a typed value has none. -/
def Shape.other : (shape : Shape) → shape.Value carrier
  | .bool => false
  | .nat => (0 : Nat)
  | .bytes => ByteArray.empty
  | .primitive key => missing key
  | .sequence item => fun _ => item.other
  | .tuple shapes => Shape.others shapes
termination_by structural shape => shape

/-- A value of each of some shapes. -/
def Shape.others : (shapes : List Shape) → Shape.Values carrier shapes
  | [] => ()
  | shape :: rest => (shape.other, Shape.others rest)
termination_by structural shapes => shapes

end

mutual

/-- A typed value without its lengths: a sequence has its items at the places below its length. -/
def Shape.loosen : (shape : Shape) → (type : GroundTy) → El carrier type → shape.Value carrier
  | .bool, .bool, value => value
  | .nat, .nat, value => value
  | .nat, .bounded _, value => value.val
  | .bytes, .bytes, value => value
  | .primitive key, .primitive found, value =>
    if same : found = key then same ▸ value else missing key
  | .sequence item, .sequence length types, value => fun place =>
    if below : place < length then item.loosen (types ⟨place, below⟩) (value ⟨place, below⟩)
    else item.other missing
  | .tuple shapes, .tuple types, value => Shape.loosenAll shapes types value
  | shape, _, _ => shape.other missing
termination_by structural shape => shape

/-- Typed values without their lengths. -/
def Shape.loosenAll : (shapes : List Shape) → (types : List GroundTy) → ElAll carrier types →
    Shape.Values carrier shapes
  | shape :: rest, type :: types, values =>
    (shape.loosen type values.1, Shape.loosenAll rest types values.2)
  | shapes, _, _ => Shape.others missing shapes
termination_by structural shapes => shapes

end

end

/-! ## The laws -/

mutual

theorem Shape.at_eval (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (shape : Shape) → (type : Ty) → shape.of type = true → (indices : List Nat) →
      shape.At (type.eval naturals families indices)
  | .bool, type, is, _ => by cases type <;> trivial
  | .nat, type, is, _ => by cases type <;> trivial
  | .bytes, type, is, _ => by cases type <;> trivial
  | .primitive key, type, is, _ => by
    cases type with
    | primitive found => exact beq_iff_eq.mp is
    | _ => cases is
  | .sequence item, type, is, indices => by
    cases type with
    | sequence type length =>
      exact fun position => Shape.at_eval naturals families item type is _
    | _ => cases is
  | .tuple shapes, type, is, indices => by
    cases type with
    | tuple types => exact Shape.atAll_eval naturals families shapes types is indices
    | _ => cases is
termination_by structural shape => shape

theorem Shape.atAll_eval (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (shapes : List Shape) → (types : List Ty) → Shape.ofAll shapes types = true →
      (indices : List Nat) → Shape.AtAll shapes (Ty.evalAll naturals families indices types)
  | [], [], _, _ => trivial
  | [], _ :: _, is, _ => nomatch is
  | _ :: _, [], is, _ => nomatch is
  | shape :: rest, type :: types, is, indices =>
    have both := Bool.and_eq_true_iff.mp is
    ⟨Shape.at_eval naturals families shape type both.1 indices,
      Shape.atAll_eval naturals families rest types both.2 indices⟩
termination_by structural shapes => shapes

end

mutual

/-- **A typed value that is a value of a shape is that value written at its type.** -/
theorem Shape.encode_eq_write : (shape : Shape) → (type : GroundTy) → shape.At type →
    (value : El carrier type) → (known : shape.Value carrier) →
      shape.Is (encode carrier type value) known →
        encode carrier type value = shape.write type known
  | .bool, type, _, _, _, is => is
  | .nat, type, _, _, _, is => is
  | .bytes, type, _, _, _, is => is
  | .primitive key, type, _, _, _, is => is
  | .sequence item, type, fits, value, known, is => by
    cases type with
    | sequence length types =>
      obtain ⟨items, same, each⟩ := is
      obtain rfl := Val.sequence.inj same
      refine congrArg (fun items => Val.sequence (Array.ofFn items)) (funext fun place => ?_)
      have here := each place.val (by rw [Array.size_ofFn]; exact place.isLt)
      rw [Array.getElem_ofFn] at here
      exact Shape.encode_eq_write item (types place) (fits place) (value place) _ here
    | _ => cases fits
  | .tuple shapes, type, fits, value, known, is => by
    cases type with
    | tuple types =>
      obtain ⟨items, same, each⟩ := is
      obtain rfl := Val.tuple.inj same
      exact congrArg Val.tuple (Shape.encodeAll_eq_writeAll shapes types fits value known each)
    | _ => cases fits
termination_by structural shape => shape

theorem Shape.encodeAll_eq_writeAll : (shapes : List Shape) → (types : List GroundTy) →
    Shape.AtAll shapes types → (values : ElAll carrier types) →
      (known : Shape.Values carrier shapes) →
        Shape.AllAre shapes (encodeAll carrier types values) known →
          encodeAll carrier types values = Shape.writeAll shapes types known
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, fits, _, _, _ => nomatch fits
  | _ :: _, [], fits, _, _, _ => nomatch fits
  | shape :: rest, type :: types, fits, values, known, are => by
    obtain ⟨first, others, same, is, are⟩ := are
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact congr (congrArg List.cons
      (Shape.encode_eq_write shape type fits.1 values.1 known.1 is))
      (Shape.encodeAll_eq_writeAll rest types fits.2 values.2 known.2 are)
termination_by structural shapes => shapes

end

mutual

/-- What is written of a value of a shape is that value, at the lengths of the type. -/
theorem Shape.is_write : (shape : Shape) → (type : GroundTy) → shape.At type →
    (known : shape.Value carrier) → shape.Is (shape.write type known) known
  | .bool, _, _, _ => rfl
  | .nat, _, _, _ => rfl
  | .bytes, _, _, _ => rfl
  | .primitive _, _, _, _ => rfl
  | .sequence item, type, fits, known => by
    cases type with
    | sequence length types =>
      refine ⟨_, rfl, fun place below => ?_⟩
      rw [Array.getElem_ofFn]
      exact Shape.is_write item _ (fits _) _
    | _ => cases fits
  | .tuple shapes, type, fits, known => by
    cases type with
    | tuple types => exact ⟨_, rfl, Shape.are_writeAll shapes types fits known⟩
    | _ => cases fits
termination_by structural shape => shape

theorem Shape.are_writeAll : (shapes : List Shape) → (types : List GroundTy) →
    Shape.AtAll shapes types → (known : Shape.Values carrier shapes) →
      Shape.AllAre shapes (Shape.writeAll shapes types known) known
  | [], [], _, _ => rfl
  | [], _ :: _, fits, _ => nomatch fits
  | _ :: _, [], fits, _ => nomatch fits
  | shape :: rest, type :: types, fits, known =>
    ⟨_, _, rfl, Shape.is_write shape type fits.1 known.1,
      Shape.are_writeAll rest types fits.2 known.2⟩
termination_by structural shapes => shapes

end

section
variable (missing : (key : Key) → carrier key)

mutual

/-- A typed value is the value without its lengths, at the lengths of its type. -/
theorem Shape.is_loosen : (shape : Shape) → (type : GroundTy) → shape.At type →
    (value : El carrier type) →
      shape.Is (encode carrier type value) (shape.loosen missing type value)
  | .bool, type, fits, value => by cases type <;> first | rfl | cases fits
  | .nat, type, fits, value => by cases type <;> first | rfl | cases fits
  | .bytes, type, fits, value => by cases type <;> first | rfl | cases fits
  | .primitive key, type, fits, value => by
    cases type with
    | primitive found =>
      obtain rfl : key = found := fits
      exact (congrArg (Val.primitive key) (show (if same : key = key then same ▸ value
        else missing key) = value from dite_eq_left rfl)).symm
    | _ => cases fits
  | .sequence item, type, fits, value => by
    cases type with
    | sequence length types =>
      refine ⟨_, rfl, fun place below => ?_⟩
      have inside : place < length := by rwa [Array.size_ofFn] at below
      rw [Array.getElem_ofFn]
      refine Eq.mpr (congrArg (item.Is _) (dite_eq_left inside)) ?_
      exact Shape.is_loosen item _ (fits _) _
    | _ => cases fits
  | .tuple shapes, type, fits, value => by
    cases type with
    | tuple types => exact ⟨_, rfl, Shape.are_loosenAll shapes types fits value⟩
    | _ => cases fits
termination_by structural shape => shape

theorem Shape.are_loosenAll : (shapes : List Shape) → (types : List GroundTy) →
    Shape.AtAll shapes types → (values : ElAll carrier types) →
      Shape.AllAre shapes (encodeAll carrier types values)
        (Shape.loosenAll missing shapes types values)
  | [], [], _, _ => rfl
  | [], _ :: _, fits, _ => nomatch fits
  | _ :: _, [], fits, _ => nomatch fits
  | shape :: rest, type :: types, fits, values =>
    ⟨_, _, rfl, Shape.is_loosen shape type fits.1 values.1,
      Shape.are_loosenAll rest types fits.2 values.2⟩
termination_by structural shapes => shapes

end

/-- **A typed value is what is written of it without its lengths.** -/
theorem Shape.encode_loosen {shape : Shape} {type : GroundTy} (fits : shape.At type)
    (value : El carrier type) :
    encode carrier type value = shape.write type (shape.loosen missing type value) :=
  Shape.encode_eq_write shape type fits value _ (Shape.is_loosen missing shape type fits value)

/-! ## What code reads of its arguments

A value that everyone holds is a typed value, and code reads it without its lengths. A value that a
prover computes has no lengths, and in scope is what is written of it at its type: code reads the
value itself, whose items past the lengths are what they are. -/

/-- **What code reads of typed arguments**: of each the value without its lengths, or a value
without lengths that the argument is written of. -/
inductive Shape.Written : (shapes : List Shape) → (types : List GroundTy) → ElAll carrier types →
    Shape.Values carrier shapes → Prop
  | nil : Shape.Written [] [] () ()
  | typed {shape : Shape} {type : GroundTy} {shapes : List Shape} {types : List GroundTy}
      {value : El carrier type} {values : ElAll carrier types} {known : Shape.Values carrier shapes}
      (others : Shape.Written shapes types values known) :
      Shape.Written (shape :: shapes) (type :: types) (value, values)
        (shape.loosen missing type value, known)
  | loose {shape : Shape} {type : GroundTy} {shapes : List Shape} {types : List GroundTy}
      {value : El carrier type} {one : shape.Value carrier} {values : ElAll carrier types}
      {known : Shape.Values carrier shapes}
      (same : encode carrier type value = shape.write type one)
      (others : Shape.Written shapes types values known) :
      Shape.Written (shape :: shapes) (type :: types) (value, values) (one, known)

variable {missing}

/-- What is read of typed arguments is what they are. -/
theorem Shape.Written.are {shapes : List Shape} {types : List GroundTy}
    {values : ElAll carrier types} {known : Shape.Values carrier shapes}
    (written : Shape.Written missing shapes types values known) (fits : Shape.AtAll shapes types) :
    Shape.AllAre shapes (encodeAll carrier types values) known := by
  induction written with
  | nil => rfl
  | typed _ others => exact ⟨_, _, rfl, Shape.is_loosen missing _ _ fits.1 _, others fits.2⟩
  | loose same _ others =>
    exact ⟨_, _, rfl, same ▸ Shape.is_write _ _ fits.1 _, others fits.2⟩

end

end

end Demonstrandum
