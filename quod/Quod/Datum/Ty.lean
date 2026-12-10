module

public import Quod.Datum.Key

/-!
# Written types

A written type is data. Its lengths and bounds are static expressions: they may mention the
natural parameters of the definition and the public naturals in scope (the index of an
enclosing loop, an argument of a family), so the type of what a round sends may change by
round.

A definition has two kinds of static parameters that a type can mention, each counted on its
own: naturals, and families of types with an arity (a type parameter is a family of arity
zero). Variables are positions, the innermost first; names are not part of a type.

`Ty.eval` gives the ground type of a written type at values of the parameters. Evaluation is
total: a position out of range is zero or the empty tuple, a subtraction stops at zero, and a
division by zero is zero. `Ty.wellScoped` is the check that no position is out of range. A
typed value computes through this evaluation at parameters that are variables, which is why
it is total. A natural that is not the size of a type has the strict evaluation,
`NatExpr.eval?`: it has a value only where no position is out of range, no subtraction goes
below zero and no divisor is zero.

Records and variants are structural here. The names of fields and of cases are names, so they
are outside the bytes; that two declared records with equal fields are different types is a
rule of the source language.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Static expressions -/

/-- A natural that is known when the static parameters are: a length, a bound, an argument. -/
inductive NatExpr where
  | literal (value : Nat)
  /-- A natural parameter of the definition, by its position among them. -/
  | parameter (position : Nat)
  /-- A public natural in scope, the innermost first. -/
  | index (depth : Nat)
  | add (left right : NatExpr)
  /-- Subtraction that stops at zero. -/
  | sub (left right : NatExpr)
  | mul (left right : NatExpr)
  /-- Division; zero when the divisor is zero. -/
  | div (left right : NatExpr)
  | pow (base exponent : NatExpr)
  deriving DecidableEq

/-- The value of a static expression at the natural parameters `naturals` and the public
naturals `indices`. -/
def NatExpr.eval (naturals indices : List Nat) : NatExpr → Nat
  | .literal value => value
  | .parameter position => naturals.getD position 0
  | .index depth => indices.getD depth 0
  | .add left right => left.eval naturals indices + right.eval naturals indices
  | .sub left right => left.eval naturals indices - right.eval naturals indices
  | .mul left right => left.eval naturals indices * right.eval naturals indices
  | .div left right => left.eval naturals indices / right.eval naturals indices
  | .pow base exponent => base.eval naturals indices ^ exponent.eval naturals indices

/-- The value of a static expression where it has one: a position out of range, a subtraction
below zero and a division by zero have none. Where it has one, it is the value that `eval`
gives. A bound of a claim is evaluated so: a term that total evaluation would make zero could
make the claim say more, or nothing. -/
def NatExpr.eval? (naturals indices : List Nat) : NatExpr → Option Nat
  | .literal value => some value
  | .parameter position => naturals[position]?
  | .index depth => indices[depth]?
  | .add left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).map fun second => first + second
  | .sub left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).bind fun second =>
        if second ≤ first then some (first - second) else none
  | .mul left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).map fun second => first * second
  | .div left right =>
    (left.eval? naturals indices).bind fun first =>
      (right.eval? naturals indices).bind fun second =>
        if second = 0 then none else some (first / second)
  | .pow base exponent =>
    (base.eval? naturals indices).bind fun first =>
      (exponent.eval? naturals indices).map fun second => first ^ second

/-! ## Types -/

/-- A written type. -/
inductive Ty where
  | bool
  | nat
  /-- The naturals below `bound`. -/
  | bounded (bound : NatExpr)
  /-- A sequence of bytes of any length. -/
  | bytes
  /-- A primitive type of the vocabulary. -/
  | primitive (key : Key)
  /-- A sequence of `length` items. In `item` the position of the item is the innermost public
  natural, so the type of an item may change with its position. -/
  | sequence (item : Ty) (length : NatExpr)
  | tuple (items : List Ty)
  /-- One of the cases, by position. -/
  | variant (cases : List Ty)
  /-- A handle of an oracle message of a declared kind, at the kind's static arguments: its
  naturals, and its types (a kind's families take no argument). -/
  | handle (kind : Key) (naturals : List NatExpr) (types : List Ty)
  /-- A family parameter of the definition, by its position among them, at arguments. -/
  | parameter (position : Nat) (arguments : List NatExpr)

/-! ## Equality

Whether two written types are equal as data is decided by structure, so that it reduces by
evaluation, also in the kernel. -/

mutual

/-- Whether two written types are equal as data. -/
def Ty.decEq : (first second : Ty) → Decidable (first = second)
  | .bool, .bool => isTrue rfl
  | .nat, .nat => isTrue rfl
  | .bounded bound, .bounded bound' =>
    match (inferInstance : Decidable (bound = bound')) with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .bytes, .bytes => isTrue rfl
  | .primitive key, .primitive key' =>
    match (inferInstance : Decidable (key = key')) with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .sequence item length, .sequence item' length' =>
    match Ty.decEq item item', (inferInstance : Decidable (length = length')) with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .tuple items, .tuple items' =>
    match Ty.decEqAll items items' with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .variant cases, .variant cases' =>
    match Ty.decEqAll cases cases' with
    | isTrue same0 => isTrue (by rw [same0])
    | isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .handle kind naturals types, .handle kind' naturals' types' =>
    match (inferInstance : Decidable (kind = kind')), (inferInstance : Decidable (naturals = naturals')), Ty.decEqAll types types' with
    | isTrue same0, isTrue same1, isTrue same2 => isTrue (by rw [same0, same1, same2])
    | isFalse differ, _, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .parameter position arguments, .parameter position' arguments' =>
    match (inferInstance : Decidable (position = position')), (inferInstance : Decidable (arguments = arguments')) with
    | isTrue same0, isTrue same1 => isTrue (by rw [same0, same1])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | .bool, .nat | .bool, .bounded _ | .bool, .bytes | .bool, .primitive _ |
    .bool, .sequence _ _ | .bool, .tuple _ | .bool, .variant _ | .bool, .handle _ _ _ |
    .bool, .parameter _ _ | .nat, .bool | .nat, .bounded _ | .nat, .bytes | .nat, .primitive _ |
    .nat, .sequence _ _ | .nat, .tuple _ | .nat, .variant _ | .nat, .handle _ _ _ |
    .nat, .parameter _ _ | .bounded _, .bool | .bounded _, .nat | .bounded _, .bytes |
    .bounded _, .primitive _ | .bounded _, .sequence _ _ | .bounded _, .tuple _ |
    .bounded _, .variant _ | .bounded _, .handle _ _ _ | .bounded _, .parameter _ _ |
    .bytes, .bool | .bytes, .nat | .bytes, .bounded _ | .bytes, .primitive _ |
    .bytes, .sequence _ _ | .bytes, .tuple _ | .bytes, .variant _ | .bytes, .handle _ _ _ |
    .bytes, .parameter _ _ | .primitive _, .bool | .primitive _, .nat |
    .primitive _, .bounded _ | .primitive _, .bytes | .primitive _, .sequence _ _ |
    .primitive _, .tuple _ | .primitive _, .variant _ | .primitive _, .handle _ _ _ |
    .primitive _, .parameter _ _ | .sequence _ _, .bool | .sequence _ _, .nat |
    .sequence _ _, .bounded _ | .sequence _ _, .bytes | .sequence _ _, .primitive _ |
    .sequence _ _, .tuple _ | .sequence _ _, .variant _ | .sequence _ _, .handle _ _ _ |
    .sequence _ _, .parameter _ _ | .tuple _, .bool | .tuple _, .nat | .tuple _, .bounded _ |
    .tuple _, .bytes | .tuple _, .primitive _ | .tuple _, .sequence _ _ | .tuple _, .variant _ |
    .tuple _, .handle _ _ _ | .tuple _, .parameter _ _ | .variant _, .bool | .variant _, .nat |
    .variant _, .bounded _ | .variant _, .bytes | .variant _, .primitive _ |
    .variant _, .sequence _ _ | .variant _, .tuple _ | .variant _, .handle _ _ _ |
    .variant _, .parameter _ _ | .handle _ _ _, .bool | .handle _ _ _, .nat |
    .handle _ _ _, .bounded _ | .handle _ _ _, .bytes | .handle _ _ _, .primitive _ |
    .handle _ _ _, .sequence _ _ | .handle _ _ _, .tuple _ | .handle _ _ _, .variant _ |
    .handle _ _ _, .parameter _ _ | .parameter _ _, .bool | .parameter _ _, .nat |
    .parameter _ _, .bounded _ | .parameter _ _, .bytes | .parameter _ _, .primitive _ |
    .parameter _ _, .sequence _ _ | .parameter _ _, .tuple _ | .parameter _ _, .variant _ |
    .parameter _ _, .handle _ _ _ =>
    isFalse (by intro equal; cases equal)
termination_by structural first => first

/-- Whether two lists of written types are equal as data. -/
def Ty.decEqAll : (first second : List Ty) → Decidable (first = second)
  | [], [] => isTrue rfl
  | type :: rest, type' :: rest' =>
    match Ty.decEq type type', Ty.decEqAll rest rest' with
    | isTrue same, isTrue sameRest => isTrue (by rw [same, sameRest])
    | isFalse differ, _ => isFalse (by intro equal; cases equal; exact differ rfl)
    | _, isFalse differ => isFalse (by intro equal; cases equal; exact differ rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro equal; cases equal)
termination_by structural first => first

end

instance : DecidableEq Ty := Ty.decEq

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

/-! ## Instantiation

A declared signature is written over its own static parameters. At a use it is read at the
static arguments of the use, which are written in the scope of the use. Instantiation is on
written types, so that two types are compared as data; that it agrees with evaluation in the
environment is a theorem of the formal side. -/

/-- The expression with each public natural at or beyond `cutoff` moved `amount` further out. -/
def NatExpr.lift (amount cutoff : Nat) : NatExpr → NatExpr
  | .literal value => .literal value
  | .parameter position => .parameter position
  | .index depth => .index (if depth < cutoff then depth else depth + amount)
  | .add left right => .add (left.lift amount cutoff) (right.lift amount cutoff)
  | .sub left right => .sub (left.lift amount cutoff) (right.lift amount cutoff)
  | .mul left right => .mul (left.lift amount cutoff) (right.lift amount cutoff)
  | .div left right => .div (left.lift amount cutoff) (right.lift amount cutoff)
  | .pow base exponent => .pow (base.lift amount cutoff) (exponent.lift amount cutoff)

/-- The expression, which stands under `depth` binders of its own, with each natural parameter
and each public natural beyond those binders replaced. -/
def NatExpr.replace (parameter index : Nat → NatExpr) (depth : Nat) : NatExpr → NatExpr
  | .literal value => .literal value
  | .parameter position => (parameter position).lift depth 0
  | .index position =>
    if position < depth then .index position else (index (position - depth)).lift depth 0
  | .add left right => .add (left.replace parameter index depth) (right.replace parameter index depth)
  | .sub left right => .sub (left.replace parameter index depth) (right.replace parameter index depth)
  | .mul left right => .mul (left.replace parameter index depth) (right.replace parameter index depth)
  | .div left right => .div (left.replace parameter index depth) (right.replace parameter index depth)
  | .pow base exponent =>
    .pow (base.replace parameter index depth) (exponent.replace parameter index depth)

mutual

/-- The type with each public natural at or beyond `cutoff` moved `amount` further out. -/
def Ty.lift (amount cutoff : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.lift amount cutoff)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length => .sequence (item.lift amount (cutoff + 1)) (length.lift amount cutoff)
  | .tuple items => .tuple (Ty.liftAll amount cutoff items)
  | .variant cases => .variant (Ty.liftAll amount cutoff cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.lift amount cutoff)) (Ty.liftAll amount cutoff types)
  | .parameter position arguments => .parameter position (arguments.map (·.lift amount cutoff))
termination_by structural type => type

/-- The types of a list, lifted. -/
def Ty.liftAll (amount cutoff : Nat) : List Ty → List Ty
  | [] => []
  | type :: rest => type.lift amount cutoff :: Ty.liftAll amount cutoff rest
termination_by structural types => types

end

mutual

/-- The type, under `depth` binders of its own, with each natural parameter and each public
natural beyond those binders replaced. Family parameters stay. -/
def Ty.replace (parameter index : Nat → NatExpr) (depth : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.replace parameter index depth)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (item.replace parameter index (depth + 1)) (length.replace parameter index depth)
  | .tuple items => .tuple (Ty.replaceAll parameter index depth items)
  | .variant cases => .variant (Ty.replaceAll parameter index depth cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.replace parameter index depth))
      (Ty.replaceAll parameter index depth types)
  | .parameter position arguments =>
    .parameter position (arguments.map (·.replace parameter index depth))
termination_by structural type => type

/-- The types of a list, with naturals replaced. -/
def Ty.replaceAll (parameter index : Nat → NatExpr) (depth : Nat) : List Ty → List Ty
  | [] => []
  | type :: rest => type.replace parameter index depth :: Ty.replaceAll parameter index depth rest
termination_by structural types => types

end

/-- The type with its innermost public natural replaced by `replacement` and the others moved
one inward: the item type of a sequence at a position, the state of a loop at a round. -/
def Ty.atIndex (replacement : NatExpr) (type : Ty) : Ty :=
  type.replace .parameter (fun | 0 => replacement | position + 1 => .index position) 0

/-- The type with its innermost public natural replaced by its successor: the state of a loop
at the next round, written at the round. -/
def Ty.atNext (type : Ty) : Ty :=
  type.replace .parameter
    (fun | 0 => .add (.index 0) (.literal 1) | position + 1 => .index (position + 1)) 0

/-- The body of a family at arguments: its innermost public naturals are its arguments, the
first outermost. -/
def Ty.atArguments (arguments : List NatExpr) (body : Ty) : Ty :=
  body.replace .parameter
    (fun position =>
      (arguments.reverse[position]?).getD (.index (position - arguments.length))) 0

mutual

/-- The type, under `depth` binders of its own, with each natural parameter replaced and each
family parameter that `family` gives a body replaced by that body at the arguments. -/
def Ty.substitute (parameter : Nat → NatExpr) (family : Nat → Option Ty) (depth : Nat) : Ty → Ty
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.replace parameter .index depth)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (item.substitute parameter family (depth + 1)) (length.replace parameter .index depth)
  | .tuple items => .tuple (Ty.substituteAll parameter family depth items)
  | .variant cases => .variant (Ty.substituteAll parameter family depth cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.replace parameter .index depth))
      (Ty.substituteAll parameter family depth types)
  | .parameter position arguments =>
    let arguments := arguments.map (·.replace parameter .index depth)
    match family position with
    | none => .parameter position arguments
    | some body => (body.lift depth arguments.length).atArguments arguments
termination_by structural type => type

/-- The types of a list, substituted. -/
def Ty.substituteAll (parameter : Nat → NatExpr) (family : Nat → Option Ty) (depth : Nat) :
    List Ty → List Ty
  | [] => []
  | type :: rest =>
    type.substitute parameter family depth :: Ty.substituteAll parameter family depth rest
termination_by structural types => types

end

/-- The type with each natural parameter replaced by the argument at its position, and each
family parameter that has one by the family at its position. A family is a written type in
which the family's arguments are the innermost public naturals.

The type is one that mentions no public natural of its own place: a parameter's or a result's
type of a declaration, written over the declaration's static parameters only. Its instance
may mention the public naturals of the place of use, through the arguments. A type under a
binder of its own (the state of a loop at a round) is first taken at the round (`atIndex`). -/
def Ty.instantiate (naturals : List NatExpr) (families : List Ty) (type : Ty) : Ty :=
  type.substitute (fun position => naturals.getD position (.literal 0)) (families[·]?) 0

/-! ## Shape -/

mutual

/-- Whether two types differ in static expressions only: the same forms, keys and family
parameters, with any lengths, bounds and arguments. A value is given another type (`recast`)
between two such types only, and fits there on a condition between numbers: a sequence of
`n / 2 / 2` items is one of `n / 4` items; a Boolean is never a handle. -/
def Ty.sameShape : Ty → Ty → Bool
  | .bool, .bool | .nat, .nat | .bytes, .bytes | .bounded _, .bounded _ => true
  | .primitive key, .primitive other => key == other
  | .sequence item _, .sequence other _ => item.sameShape other
  | .tuple items, .tuple others => Ty.sameShapeAll items others
  | .variant cases, .variant others => Ty.sameShapeAll cases others
  | .handle kind _ types, .handle other _ others => kind == other && Ty.sameShapeAll types others
  | .parameter position _, .parameter other _ => position == other
  | _, _ => false
termination_by structural type => type

/-- Whether the types of two lists have the same shapes, one by one. -/
def Ty.sameShapeAll : List Ty → List Ty → Bool
  | [], [] => true
  | type :: rest, other :: others => type.sameShape other && Ty.sameShapeAll rest others
  | _, _ => false
termination_by structural types => types

end

/-! ## The check of scope -/

/-- Whether every position in the expression is in range: among `naturals` natural parameters
and `indices` public naturals. -/
def NatExpr.wellScoped (naturals indices : Nat) : NatExpr → Bool
  | .literal _ => true
  | .parameter position => position < naturals
  | .index depth => depth < indices
  | .add left right | .sub left right | .mul left right | .div left right | .pow left right =>
    left.wellScoped naturals indices && right.wellScoped naturals indices

mutual

/-- Whether every position in the type is in range and every family has as many arguments as
its arity: among `naturals` natural parameters, the families of arities `families` and
`indices` public naturals. -/
def Ty.wellScoped (naturals : Nat) (families : List Nat) (indices : Nat) : Ty → Bool
  | .bool | .nat | .bytes | .primitive _ => true
  | .handle _ sizes types =>
    sizes.all (·.wellScoped naturals indices) && Ty.wellScopedAll naturals families indices types
  | .bounded bound => bound.wellScoped naturals indices
  | .sequence item length =>
    item.wellScoped naturals families (indices + 1) && length.wellScoped naturals indices
  | .tuple items => Ty.wellScopedAll naturals families indices items
  | .variant cases => Ty.wellScopedAll naturals families indices cases
  | .parameter position arguments =>
    families[position]? == some arguments.length
      && arguments.all (·.wellScoped naturals indices)
termination_by structural type => type

/-- Whether every type of the list is well scoped. -/
def Ty.wellScopedAll (naturals : Nat) (families : List Nat) (indices : Nat) : List Ty → Bool
  | [] => true
  | type :: rest =>
    type.wellScoped naturals families indices && Ty.wellScopedAll naturals families indices rest
termination_by structural types => types

end

end

public section

/-! ## Canonical bytes

A constructor is written as its tag, then its fields in order. The tags are fixed: a
constructor that is added takes a new tag, and no tag is given a second meaning. -/

/-- A static expression after `out`. -/
def NatExpr.write (out : ByteArray) : NatExpr → ByteArray
  | .literal value => Bytes.writeNat (Bytes.writeNat out 0) value
  | .parameter position => Bytes.writeNat (Bytes.writeNat out 1) position
  | .index depth => Bytes.writeNat (Bytes.writeNat out 2) depth
  | .add left right => right.write (left.write (Bytes.writeNat out 3))
  | .sub left right => right.write (left.write (Bytes.writeNat out 4))
  | .mul left right => right.write (left.write (Bytes.writeNat out 5))
  | .div left right => right.write (left.write (Bytes.writeNat out 6))
  | .pow base exponent => exponent.write (base.write (Bytes.writeNat out 7))

/-- A static expression that is nested at most `depth` deep. -/
private def NatExpr.readWithin : (depth : Nat) → Bytes.Reader NatExpr
  | 0 => throw .truncated
  | depth + 1 => do
    let both (make : NatExpr → NatExpr → NatExpr) : Bytes.Reader NatExpr := do
      let left ← NatExpr.readWithin depth
      return make left (← NatExpr.readWithin depth)
    match ← Bytes.readNat with
    | 0 => .literal <$> Bytes.readNat
    | 1 => .parameter <$> Bytes.readNat
    | 2 => .index <$> Bytes.readNat
    | 3 => both .add
    | 4 => both .sub
    | 5 => both .mul
    | 6 => both .div
    | 7 => both .pow
    | tag => throw (.unknownTag "static expression" tag)

/-- A static expression. An expression is nested less deep than it has bytes. -/
def NatExpr.read : Bytes.Reader NatExpr := do
  NatExpr.readWithin (← ReaderT.read).size

mutual

/-- A written type after `out`. -/
def Ty.write (out : ByteArray) : Ty → ByteArray
  | .bool => Bytes.writeNat out 0
  | .nat => Bytes.writeNat out 1
  | .bounded bound => bound.write (Bytes.writeNat out 2)
  | .bytes => Bytes.writeNat out 3
  | .primitive key => key.write (Bytes.writeNat out 4)
  | .sequence item length => length.write (item.write (Bytes.writeNat out 5))
  | .tuple items => Ty.writeAll (Bytes.writeNat (Bytes.writeNat out 6) items.length) items
  | .variant cases => Ty.writeAll (Bytes.writeNat (Bytes.writeNat out 7) cases.length) cases
  | .parameter position arguments =>
    Bytes.writeList NatExpr.write (Bytes.writeNat (Bytes.writeNat out 8) position) arguments
  | .handle kind sizes types =>
    Ty.writeAll
      (Bytes.writeNat (Bytes.writeList NatExpr.write (kind.write (Bytes.writeNat out 9)) sizes)
        types.length)
      types
termination_by structural type => type

/-- The types of a list after `out`, one after another, without their count. -/
def Ty.writeAll (out : ByteArray) : List Ty → ByteArray
  | [] => out
  | type :: rest => Ty.writeAll (type.write out) rest
termination_by structural types => types

end

/-- A written type that is nested at most `depth` deep. -/
private def Ty.readWithin : (depth : Nat) → Bytes.Reader Ty
  | 0 => throw .truncated
  | depth + 1 => do
    match ← Bytes.readNat with
    | 0 => return .bool
    | 1 => return .nat
    | 2 => .bounded <$> NatExpr.read
    | 3 => return .bytes
    | 4 => .primitive <$> Key.read
    | 5 => do
      let item ← Ty.readWithin depth
      return .sequence item (← NatExpr.read)
    | 6 => .tuple <$> Bytes.readList (Ty.readWithin depth)
    | 7 => .variant <$> Bytes.readList (Ty.readWithin depth)
    | 8 => do
      let position ← Bytes.readNat
      return .parameter position (← Bytes.readList NatExpr.read)
    | 9 => do
      let kind ← Key.read
      let sizes ← Bytes.readList NatExpr.read
      return .handle kind sizes (← Bytes.readList (Ty.readWithin depth))
    | tag => throw (.unknownTag "type" tag)

/-- A written type. A type is nested less deep than it has bytes. -/
def Ty.read : Bytes.Reader Ty := do
  Ty.readWithin (← ReaderT.read).size

end

end Quod.Datum
