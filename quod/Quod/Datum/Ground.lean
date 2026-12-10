module

public import Quod.Datum.Ty

/-!
# Ground types

`Ty.eval` gives the ground type of a written type at values of the static parameters: a
position out of range is the empty tuple, and its sizes are by the total evaluation of static
expressions. A ground type holds no expression: lengths and bounds are numbers, and a
sequence holds the type of its item at each position.

Types are compared in two ways, each for its use. Two ground types are compared position by
position (`GroundTy.same`), which is equality: a value that holds a ground type is read by
it, and so is what a statement labels an oracle message with. Two written types are compared
at a run as they are written (`Ty.sameAt`), which is what a recast asks; types that are one
type so have one ground type (`Ty.eval_eq_of_sameAt`).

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
      (fun position => item.eval naturals families (position.val :: indices))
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
kind and of a coin, which are small; where a statement compares two types of the code it
runs, it compares them as they are written. -/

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

/-! ## One type at a run

Two written types of one shape are one type at a run where their static expressions have the
same values there: a sequence of `n / 2 / 2` items and one of `n / 4` items at every `n`, a
table at the round after `i` and one at `i + 1`. This is what a recast asks, and it is
decided on the written types: lengths, bounds and arguments are compared as numbers, and the
items of two sequences once where neither mentions its position, at each position otherwise.
So the comparison of two long sequences of one type of item does not go through them. -/

/-- Whether a static expression does not mention the public natural at `depth`. -/
def NatExpr.constantAt (depth : Nat) : NatExpr → Bool
  | .literal _ | .parameter _ => true
  | .index other => other != depth
  | .add left right | .sub left right | .mul left right | .div left right | .pow left right =>
    left.constantAt depth && right.constantAt depth

mutual

/-- Whether a type does not mention the public natural at `depth`. -/
def Ty.constantAt (depth : Nat) : Ty → Bool
  | .bool | .nat | .bytes | .primitive _ => true
  | .bounded bound => bound.constantAt depth
  | .sequence item length => length.constantAt depth && item.constantAt (depth + 1)
  | .tuple items | .variant items => Ty.constantAtAll depth items
  | .handle _ sizes types => sizes.all (·.constantAt depth) && Ty.constantAtAll depth types
  | .parameter _ arguments => arguments.all (·.constantAt depth)
termination_by structural type => type

/-- Whether no type of a list mentions the public natural at `depth`. -/
def Ty.constantAtAll (depth : Nat) : List Ty → Bool
  | [] => true
  | type :: rest => type.constantAt depth && Ty.constantAtAll depth rest
termination_by structural types => types

end

mutual

/-- Whether two written types are one type at the natural parameters `naturals` and the
public naturals `indices`: one shape, with every static expression of the same value. -/
def Ty.sameAt (naturals : List Nat) : Ty → Ty → List Nat → Bool
  | .bool, .bool, _ | .nat, .nat, _ | .bytes, .bytes, _ => true
  | .bounded bound, .bounded other, indices =>
    bound.eval naturals indices == other.eval naturals indices
  | .primitive key, .primitive other, _ => key == other
  | .sequence item length, .sequence other size, indices =>
    length.eval naturals indices == size.eval naturals indices &&
      if item.constantAt 0 && other.constantAt 0 then
        length.eval naturals indices == 0 || item.sameAt naturals other (0 :: indices)
      else
        everyPosition (length.eval naturals indices) fun position =>
          item.sameAt naturals other (position.val :: indices)
  | .tuple items, .tuple others, indices => Ty.sameAtAll naturals items others indices
  | .variant cases, .variant others, indices => Ty.sameAtAll naturals cases others indices
  | .handle kind sizes types, .handle other lengths others, indices =>
    kind == other &&
      sizes.map (·.eval naturals indices) == lengths.map (·.eval naturals indices) &&
      Ty.sameAtAll naturals types others indices
  | .parameter position arguments, .parameter other values, indices =>
    position == other &&
      arguments.map (·.eval naturals indices) == values.map (·.eval naturals indices)
  | _, _, _ => false
termination_by structural type => type

/-- Whether the types of two lists are one type at a run, one by one. -/
def Ty.sameAtAll (naturals : List Nat) : List Ty → List Ty → List Nat → Bool
  | [], [], _ => true
  | type :: rest, other :: others, indices =>
    type.sameAt naturals other indices && Ty.sameAtAll naturals rest others indices
  | _, _, _ => false
termination_by structural types => types

end

/-- Two sequences of one length with the same item at each position are one ground type. -/
theorem GroundTy.sequence_congr {length size : Nat} (equal : length = size)
    {item : Fin length → GroundTy} {items : Fin size → GroundTy}
    (each : ∀ position, item position = items (Fin.cast equal position)) :
    GroundTy.sequence length item = GroundTy.sequence size items := by
  subst equal
  congr 1
  funext position
  exact each position

/-- The public natural at a depth is the same in two lists that differ at another depth. -/
theorem getD_changed (before after : List Nat) (first second : Nat) (depth : Nat)
    (other : depth ≠ before.length) :
    (before ++ first :: after).getD depth 0 = (before ++ second :: after).getD depth 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases below : depth < before.length
  · rw [List.getElem?_append_left below, List.getElem?_append_left below]
  · have above : before.length ≤ depth := Nat.le_of_not_lt below
    rw [List.getElem?_append_right above, List.getElem?_append_right above]
    have next : depth - before.length = (depth - before.length - 1) + 1 := by omega
    rw [next]
    rfl

/-- A static expression that does not mention a public natural has one value whatever that
natural is. -/
theorem NatExpr.eval_constantAt (naturals before after : List Nat) (first second : Nat) :
    (expression : NatExpr) → expression.constantAt before.length = true →
      expression.eval naturals (before ++ first :: after) =
        expression.eval naturals (before ++ second :: after)
  | .literal _, _ | .parameter _, _ => rfl
  | .index depth, constant =>
    getD_changed before after first second depth (by simpa [NatExpr.constantAt] using constant)
  | .add left right, constant | .sub left right, constant | .mul left right, constant
  | .div left right, constant | .pow left right, constant => by
    simp only [NatExpr.constantAt, Bool.and_eq_true] at constant
    simp only [NatExpr.eval,
      NatExpr.eval_constantAt naturals before after first second left constant.1,
      NatExpr.eval_constantAt naturals before after first second right constant.2]

/-- Static expressions that do not mention a public natural have the same values whatever
that natural is. -/
theorem NatExpr.map_eval_constantAt (naturals before after : List Nat) (first second : Nat)
    (expressions : List NatExpr)
    (constant : expressions.all (·.constantAt before.length) = true) :
    expressions.map (·.eval naturals (before ++ first :: after)) =
      expressions.map (·.eval naturals (before ++ second :: after)) :=
  List.map_congr_left fun expression member =>
    NatExpr.eval_constantAt naturals before after first second expression
      (List.all_eq_true.mp constant expression member)

mutual

/-- A type that does not mention a public natural is one ground type whatever that natural
is. -/
theorem Ty.eval_constantAt (naturals : List Nat) (families : List (List Nat → GroundTy))
    (after : List Nat) (first second : Nat) :
    (type : Ty) → (before : List Nat) → type.constantAt before.length = true →
      type.eval naturals families (before ++ first :: after) =
        type.eval naturals families (before ++ second :: after)
  | .bool, _, _ | .nat, _, _ | .bytes, _, _ | .primitive _, _, _ => by simp only [Ty.eval]
  | .bounded bound, before, constant => by
    simp only [Ty.constantAt] at constant
    simp only [Ty.eval, NatExpr.eval_constantAt naturals before after first second bound constant]
  | .sequence item length, before, constant => by
    simp only [Ty.constantAt, Bool.and_eq_true] at constant
    simp only [Ty.eval]
    exact GroundTy.sequence_congr
      (NatExpr.eval_constantAt naturals before after first second length constant.1)
      fun position =>
        Ty.eval_constantAt naturals families after first second item (position.val :: before)
          constant.2
  | .tuple items, before, constant => by
    simp only [Ty.constantAt] at constant
    simp only [Ty.eval,
      Ty.evalAll_constantAt naturals families after first second items before constant]
  | .variant cases, before, constant => by
    simp only [Ty.constantAt] at constant
    simp only [Ty.eval,
      Ty.evalAll_constantAt naturals families after first second cases before constant]
  | .handle _ sizes types, before, constant => by
    simp only [Ty.constantAt, Bool.and_eq_true] at constant
    simp only [Ty.eval,
      NatExpr.map_eval_constantAt naturals before after first second sizes constant.1,
      Ty.evalAll_constantAt naturals families after first second types before constant.2]
  | .parameter _ arguments, before, constant => by
    simp only [Ty.constantAt] at constant
    simp only [Ty.eval,
      NatExpr.map_eval_constantAt naturals before after first second arguments constant]
termination_by structural type => type

theorem Ty.evalAll_constantAt (naturals : List Nat) (families : List (List Nat → GroundTy))
    (after : List Nat) (first second : Nat) :
    (types : List Ty) → (before : List Nat) → Ty.constantAtAll before.length types = true →
      Ty.evalAll naturals families (before ++ first :: after) types =
        Ty.evalAll naturals families (before ++ second :: after) types
  | [], _, _ => by simp only [Ty.evalAll]
  | type :: rest, before, constant => by
    simp only [Ty.constantAtAll, Bool.and_eq_true] at constant
    simp only [Ty.evalAll,
      Ty.eval_constantAt naturals families after first second type before constant.1,
      Ty.evalAll_constantAt naturals families after first second rest before constant.2]
termination_by structural types => types

end

mutual

/-- Two written types that are one type at a run have one ground type there, whatever the
families are. -/
theorem Ty.eval_eq_of_sameAt (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (type other : Ty) → (indices : List Nat) → type.sameAt naturals other indices = true →
      type.eval naturals families indices = other.eval naturals families indices
  | .bool, other, _, same | .nat, other, _, same | .bytes, other, _, same
  | .bounded _, other, _, same | .primitive _, other, _, same
  | .parameter _ _, other, _, same => by
    cases other <;> simp_all [Ty.sameAt, Ty.eval]
  | .sequence item length, .sequence other size, indices, same => by
    simp only [Ty.sameAt, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨equal, items⟩ := same
    simp only [Ty.eval]
    refine GroundTy.sequence_congr equal fun position => ?_
    split at items
    · rename_i constant
      rcases Bool.or_eq_true_iff.mp items with empty | atZero
      · exact absurd position.isLt (by simp only [beq_iff_eq] at empty; omega)
      · exact (Ty.eval_constantAt naturals families indices position.val 0 item [] constant.1).trans
          ((Ty.eval_eq_of_sameAt naturals families item other (0 :: indices) atZero).trans
            (Ty.eval_constantAt naturals families indices 0 position.val other [] constant.2))
    · exact Ty.eval_eq_of_sameAt naturals families item other (position.val :: indices)
        (everyPosition_eq_true.mp items position)
  | .tuple items, .tuple others, indices, same => by
    simp only [Ty.sameAt] at same
    simp only [Ty.eval, Ty.evalAll_eq_of_sameAtAll naturals families items others indices same]
  | .variant cases, .variant others, indices, same => by
    simp only [Ty.sameAt] at same
    simp only [Ty.eval, Ty.evalAll_eq_of_sameAtAll naturals families cases others indices same]
  | .handle kind sizes types, .handle other lengths others, indices, same => by
    simp only [Ty.sameAt, Bool.and_eq_true, beq_iff_eq] at same
    simp only [Ty.eval, same.1.1, same.1.2,
      Ty.evalAll_eq_of_sameAtAll naturals families types others indices same.2]
  | .sequence _ _, .bool, _, same | .sequence _ _, .nat, _, same
  | .sequence _ _, .bounded _, _, same | .sequence _ _, .bytes, _, same
  | .sequence _ _, .primitive _, _, same | .sequence _ _, .tuple _, _, same
  | .sequence _ _, .variant _, _, same | .sequence _ _, .handle _ _ _, _, same
  | .sequence _ _, .parameter _ _, _, same
  | .tuple _, .bool, _, same | .tuple _, .nat, _, same | .tuple _, .bounded _, _, same
  | .tuple _, .bytes, _, same | .tuple _, .primitive _, _, same
  | .tuple _, .sequence _ _, _, same | .tuple _, .variant _, _, same
  | .tuple _, .handle _ _ _, _, same | .tuple _, .parameter _ _, _, same
  | .variant _, .bool, _, same | .variant _, .nat, _, same | .variant _, .bounded _, _, same
  | .variant _, .bytes, _, same | .variant _, .primitive _, _, same
  | .variant _, .sequence _ _, _, same | .variant _, .tuple _, _, same
  | .variant _, .handle _ _ _, _, same | .variant _, .parameter _ _, _, same
  | .handle _ _ _, .bool, _, same | .handle _ _ _, .nat, _, same
  | .handle _ _ _, .bounded _, _, same | .handle _ _ _, .bytes, _, same
  | .handle _ _ _, .primitive _, _, same | .handle _ _ _, .sequence _ _, _, same
  | .handle _ _ _, .tuple _, _, same | .handle _ _ _, .variant _, _, same
  | .handle _ _ _, .parameter _ _, _, same => by simp [Ty.sameAt] at same
termination_by structural type => type

theorem Ty.evalAll_eq_of_sameAtAll (naturals : List Nat)
    (families : List (List Nat → GroundTy)) :
    (types others : List Ty) → (indices : List Nat) →
      Ty.sameAtAll naturals types others indices = true →
      Ty.evalAll naturals families indices types = Ty.evalAll naturals families indices others
  | [], [], _, _ => rfl
  | type :: rest, other :: others, indices, same => by
    simp only [Ty.sameAtAll, Bool.and_eq_true] at same
    simp only [Ty.evalAll, Ty.eval_eq_of_sameAt naturals families type other indices same.1,
      Ty.evalAll_eq_of_sameAtAll naturals families rest others indices same.2]
  | [], _ :: _, _, same | _ :: _, [], _, same => by simp [Ty.sameAtAll] at same
termination_by structural types => types

end

end

end Quod.Datum
