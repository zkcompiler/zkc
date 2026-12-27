module

public import Quod.Datum.Ty

/-!
# Ground types

`Ty.eval` gives the ground type of a written type at values of the static parameters: a
position out of range is the empty tuple, and its sizes are the values of sizes. A ground
type holds no size: lengths and bounds are numbers, and a sequence holds the type of its item
at each position. The item of a sequence is read at its position and at the number of items
after it, the two public naturals that a sequence binds.

Two ground types are compared position by position (`GroundTy.same`), which is equality: a
value that holds a ground type is read by it, and so is what a statement labels an oracle
message with. Two written types are compared as data, and never at a run. The one exception is
in the reader of a text: where units write the operands of one operator in two ways, their ground
types are compared (`Quod.Frontend.sameValues`).

SKELETON: real.
-/

namespace Quod.Datum

@[expose] public section

/-- A written type at values of the static parameters: lengths and bounds are numbers, and a
sequence holds the type of the item at each position below its length. Two ground types are
equal when they have the same values: what a sequence's item would be beyond its length is no
part of the type. -/
inductive GroundTy where
  | bool
  | nat
  | bounded (bound : Nat)
  | bytes
  | primitive (key : Key)
  | sequence (length : Nat) (item : Fin length → GroundTy)
  | tuple (items : List GroundTy)
  | variant (cases : List GroundTy)
  /-- A handle of a kind at its naturals and its types. What is behind a handle has a type
  that is computed from all three: a message of one kind and one length at two types of item
  is two messages. -/
  | handle (kind : Key) (naturals : List Nat) (types : List GroundTy)

mutual

/-- The ground type of a written type at the natural parameters `naturals`, the family
parameters `families` and the public naturals `indices`. -/
def Ty.eval (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty → GroundTy
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.eval naturals indices)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (length.eval naturals indices)
      (fun position =>
        item.eval naturals families
          (position.val :: (length.eval naturals indices - position.val - 1) :: indices))
  | .tuple items => .tuple (Ty.evalAll naturals families indices items)
  | .variant cases => .variant (Ty.evalAll naturals families indices cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.eval naturals indices)) (Ty.evalAll naturals families indices types)
  | .parameter position arguments =>
    (families.getD position fun _ => .tuple []) (arguments.map (·.eval naturals indices))
termination_by structural type => type

/-- The ground types of a list of written types. -/
def Ty.evalAll (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) : List Ty → List GroundTy
  | [] => []
  | type :: rest =>
    type.eval naturals families indices :: Ty.evalAll naturals families indices rest
termination_by structural types => types

end

/-- The value of a family that is written as the type `body` with its `arity` arguments as the
innermost public naturals, the first argument outermost. -/
def Ty.family (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)
    (body : Ty) : List Nat → GroundTy :=
  fun arguments => body.eval naturals families (arguments.reverse ++ indices)

/-! ## A fact at every position -/

/-- Whether a fact holds at each of the first `count` positions, read from the last of them;
it ends at the first position where it does not hold. -/
def everyPositionBelow {length : Nat} (holds : Fin length → Bool) :
    (count : Nat) → count ≤ length → Bool
  | 0, _ => true
  | count + 1, within =>
    match holds ⟨count, within⟩ with
    | true => everyPositionBelow holds count (Nat.le_of_succ_le within)
    | false => false

/-- Whether a fact holds at every position below a length. Nothing is built to be gone
through: the positions are read by recursion on their number. -/
def everyPosition (length : Nat) (holds : Fin length → Bool) : Bool :=
  everyPositionBelow holds length (Nat.le_refl length)

theorem everyPositionBelow_eq_true {length : Nat} (holds : Fin length → Bool) :
    (count : Nat) → (within : count ≤ length) →
      (everyPositionBelow holds count within = true ↔
        ∀ position : Fin length, position.val < count → holds position = true)
  | 0, _ => by simp [everyPositionBelow]
  | count + 1, within => by
    have rest := everyPositionBelow_eq_true holds count (Nat.le_of_succ_le within)
    unfold everyPositionBelow
    cases last : holds ⟨count, within⟩ with
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      intro all
      exact absurd (all ⟨count, within⟩ (Nat.lt_succ_self count)) (by simp [last])
    | true =>
      simp only [rest]
      constructor
      · intro all position below
        rcases Nat.lt_succ_iff_lt_or_eq.mp below with before | here
        · exact all position before
        · have same : position = ⟨count, within⟩ := Fin.ext here
          rw [same, last]
      · intro all position below
        exact all position (Nat.lt_succ_of_lt below)

/-- The fact holds at every position exactly when it holds at each. -/
theorem everyPosition_eq_true {length : Nat} {holds : Fin length → Bool} :
    everyPosition length holds = true ↔ ∀ position, holds position = true := by
  unfold everyPosition
  rw [everyPositionBelow_eq_true]
  exact ⟨fun all position => all position position.isLt, fun all position _ => all position⟩

/-! ## Equality of ground types

Whether two ground types are the same is computed: a sequence's items are compared at each
position below its length. A value that holds a ground type (a handle holds the types of its
kind) is read by this comparison, and what the theory labels an oracle message with is
compared by it. It goes through a sequence position by position, so it is for the types of a
kind and of a coin, which are small, and for the operands of an operator that two units write in
two ways; where a statement compares two types of the code it runs, it compares them as they are
written. -/

mutual

/-- Whether two ground types are the same. -/
def GroundTy.same : GroundTy → GroundTy → Bool
  | .bool, .bool | .nat, .nat | .bytes, .bytes => true
  | .bounded bound, .bounded other => bound == other
  | .primitive key, .primitive other => key == other
  | .sequence length item, .sequence other items =>
    if size : length = other then
      everyPosition length fun position => (item position).same (items (Fin.cast size position))
    else false
  | .tuple items, .tuple others => GroundTy.sameAll items others
  | .variant cases, .variant others => GroundTy.sameAll cases others
  | .handle kind naturals types, .handle other sizes others =>
    kind == other && naturals == sizes && GroundTy.sameAll types others
  | _, _ => false
termination_by structural type => type

/-- Whether the ground types of two lists are the same, one by one. -/
def GroundTy.sameAll : List GroundTy → List GroundTy → Bool
  | [], [] => true
  | type :: rest, other :: others => type.same other && GroundTy.sameAll rest others
  | _, _ => false
termination_by structural types => types

end

mutual

/-- A ground type is the same as itself. -/
theorem GroundTy.same_self : (type : GroundTy) → type.same type = true
  | .bool | .nat | .bytes => by simp [GroundTy.same]
  | .bounded _ | .primitive _ => by simp [GroundTy.same]
  | .sequence length item => by
    simp only [GroundTy.same, ↓reduceDIte, Fin.cast_refl]
    exact everyPosition_eq_true.mpr fun position => GroundTy.same_self (item position)
  | .tuple items | .variant items => by
    simp only [GroundTy.same]
    exact GroundTy.sameAll_self items
  | .handle _ _ types => by
    simp only [GroundTy.same, beq_self_eq_true, Bool.true_and]
    exact GroundTy.sameAll_self types
termination_by structural type => type

theorem GroundTy.sameAll_self : (types : List GroundTy) → GroundTy.sameAll types types = true
  | [] => by simp [GroundTy.sameAll]
  | type :: rest => by
    simp only [GroundTy.sameAll, Bool.and_eq_true]
    exact ⟨GroundTy.same_self type, GroundTy.sameAll_self rest⟩
termination_by structural types => types

end

mutual

/-- Ground types that are the same are equal. -/
theorem GroundTy.eq_of_same :
    (type other : GroundTy) → type.same other = true → type = other
  | .bool, other, same => by cases other <;> simp_all [GroundTy.same]
  | .nat, other, same => by cases other <;> simp_all [GroundTy.same]
  | .bytes, other, same => by cases other <;> simp_all [GroundTy.same]
  | .bounded _, other, same => by cases other <;> simp_all [GroundTy.same]
  | .primitive _, other, same => by cases other <;> simp_all [GroundTy.same]
  | .sequence length item, .sequence size items, same => by
    simp only [GroundTy.same] at same
    by_cases equal : length = size
    · subst equal
      simp only [↓reduceDIte, Fin.cast_refl] at same
      have each := everyPosition_eq_true.mp same
      congr 1
      funext position
      exact GroundTy.eq_of_same (item position) (items position) (each position)
    · simp [equal] at same
  | .tuple items, .tuple others, same => by
    simp only [GroundTy.same] at same
    rw [GroundTy.eq_of_sameAll items others same]
  | .variant cases, .variant others, same => by
    simp only [GroundTy.same] at same
    rw [GroundTy.eq_of_sameAll cases others same]
  | .handle kind naturals types, .handle other sizes others, same => by
    simp only [GroundTy.same, Bool.and_eq_true, beq_iff_eq] at same
    rw [same.1.1, same.1.2, GroundTy.eq_of_sameAll types others same.2]
  | .sequence _ _, .bool, same | .sequence _ _, .nat, same | .sequence _ _, .bounded _, same
  | .sequence _ _, .bytes, same | .sequence _ _, .primitive _, same
  | .sequence _ _, .tuple _, same | .sequence _ _, .variant _, same
  | .sequence _ _, .handle _ _ _, same
  | .tuple _, .bool, same | .tuple _, .nat, same | .tuple _, .bounded _, same
  | .tuple _, .bytes, same | .tuple _, .primitive _, same | .tuple _, .sequence _ _, same
  | .tuple _, .variant _, same | .tuple _, .handle _ _ _, same
  | .variant _, .bool, same | .variant _, .nat, same | .variant _, .bounded _, same
  | .variant _, .bytes, same | .variant _, .primitive _, same | .variant _, .sequence _ _, same
  | .variant _, .tuple _, same | .variant _, .handle _ _ _, same
  | .handle _ _ _, .bool, same | .handle _ _ _, .nat, same | .handle _ _ _, .bounded _, same
  | .handle _ _ _, .bytes, same | .handle _ _ _, .primitive _, same
  | .handle _ _ _, .sequence _ _, same | .handle _ _ _, .tuple _, same
  | .handle _ _ _, .variant _, same => by simp [GroundTy.same] at same
termination_by structural type => type

theorem GroundTy.eq_of_sameAll :
    (types others : List GroundTy) → GroundTy.sameAll types others = true → types = others
  | [], [], _ => rfl
  | type :: rest, other :: others, same => by
    simp only [GroundTy.sameAll, Bool.and_eq_true] at same
    rw [GroundTy.eq_of_same type other same.1, GroundTy.eq_of_sameAll rest others same.2]
  | [], _ :: _, same | _ :: _, [], same => by simp [GroundTy.sameAll] at same
termination_by structural types => types

end

/-- Ground types are the same exactly when they are equal. -/
theorem GroundTy.same_eq_true {type other : GroundTy} : type.same other = true ↔ type = other :=
  ⟨GroundTy.eq_of_same type other, fun equal => equal ▸ GroundTy.same_self type⟩

/-- Whether two ground types are equal is decided by comparing them. -/
instance : DecidableEq GroundTy := fun _ _ => decidable_of_iff _ GroundTy.same_eq_true

end

end Quod.Datum
