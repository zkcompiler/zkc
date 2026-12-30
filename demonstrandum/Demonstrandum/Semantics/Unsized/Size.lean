module

public import Quod.Datum.Ground
import Demonstrandum.Semantics.Types.Size

/-!
# Sizes with no unit and no zero

The value of a size is a sum of products in which each term has a coefficient, its factors and a
power of two, so at a natural `d` the size `d + 1` has as its value a term with units and a zero.
`Size.tidy` is the same number without them, and with a number that stands alone in its term as the
last summand: that of `d + 1` is `d + 1`, as an author writes it. A factor of two beside a power of
two stands in the exponent: `2 ^ (d + 1)` and `2 * 2 ^ d` are one size, and it is written as the
first. `Ty.tidy` is the ground type of a written type with such sizes.
-/

namespace Quod.Datum

@[expose] public section

/-- A number as another times a power of two: the number, and the exponent. It is halved while it is
even, and no more than `fuel` times. -/
def Term.halved : (fuel number : Nat) → Nat × Nat
  | 0, number => (number, 0)
  | fuel + 1, number => match number % 2 with
    | 0 => ((Term.halved fuel (number / 2)).1, (Term.halved fuel (number / 2)).2 + 1)
    | _ => (number, 0)

/-- A coefficient times a product, where there is one, times a power of two: with no unit as a
factor, and with the factors of two of the coefficient in the exponent. -/
def Term.powered (coefficient : Nat) (product : Option Nat) (exponent : Nat) : Nat :=
  let power := match (Term.halved coefficient coefficient).2 with
    | 0 => 2 ^ exponent
    | twos => 2 ^ (exponent + twos)
  match (Term.halved coefficient coefficient).1, product with
  | 1, none => power
  | 1, some product => product * power
  | number, none => number * power
  | number, some product => number * product * power

mutual

/-- The value of a size, with no unit and no zero. -/
def Size.tidy (naturals indices : List Nat) : Size → Nat
  | .mk terms => Term.tidyAll naturals indices terms
termination_by structural size => size

/-- The sum of the terms of a list, with no zero added and with a number alone as the last one. -/
def Term.tidyAll (naturals indices : List Nat) : List Term → Nat
  | [] => 0
  | [term] => term.tidy naturals indices
  | .mk number [] (.mk []) :: rest => Term.tidyAll naturals indices rest + number
  | term :: rest => term.tidy naturals indices + Term.tidyAll naturals indices rest
termination_by structural terms => terms

/-- The value of a term, with no unit as a factor. -/
def Term.tidy (naturals indices : List Nat) : Term → Nat
  | .mk coefficient [] (.mk []) => coefficient
  | .mk 1 atoms (.mk []) => Atom.tidyAll naturals indices atoms
  | .mk coefficient atoms (.mk []) => coefficient * Atom.tidyAll naturals indices atoms
  | .mk coefficient [] exponent => Term.powered coefficient none (exponent.tidy naturals indices)
  | .mk coefficient atoms exponent =>
    Term.powered coefficient (some (Atom.tidyAll naturals indices atoms))
      (exponent.tidy naturals indices)
termination_by structural term => term

/-- The product of the atoms of a list with no unit as a factor. -/
def Atom.tidyAll (naturals indices : List Nat) : List Atom → Nat
  | [] => 1
  | [atom] => atom.eval naturals indices
  | atom :: rest => atom.eval naturals indices * Atom.tidyAll naturals indices rest
termination_by structural atoms => atoms

end

theorem Term.halved_eq : (fuel number : Nat) →
    (Term.halved fuel number).1 * 2 ^ (Term.halved fuel number).2 = number
  | 0, number => Nat.mul_one number
  | fuel + 1, number => by
    unfold Term.halved
    split
    · rename_i even
      have half := Term.halved_eq fuel (number / 2)
      change (Term.halved fuel (number / 2)).1 *
        2 ^ ((Term.halved fuel (number / 2)).2 + 1) = number
      rw [Nat.pow_succ, ← Nat.mul_assoc, half]
      omega
    · exact Nat.mul_one number

theorem Term.powered_eq (coefficient : Nat) (product : Option Nat) (exponent : Nat) :
    Term.powered coefficient product exponent = coefficient * product.getD 1 * 2 ^ exponent := by
  have whole := Term.halved_eq coefficient coefficient
  unfold Term.powered
  generalize Term.halved coefficient coefficient = parts at whole ⊢
  obtain ⟨number, twos⟩ := parts
  subst whole
  have power : (match twos with
      | 0 => 2 ^ exponent
      | twos => 2 ^ (exponent + twos)) = 2 ^ twos * 2 ^ exponent := by
    split
    · exact (Nat.one_mul _).symm
    · rw [Nat.pow_add, Nat.mul_comm]
  dsimp only
  rw [power]
  split <;> simp only [Option.getD, Nat.one_mul, Nat.mul_one] <;> ac_rfl

theorem Atom.tidyAll_eq (naturals indices : List Nat) : (atoms : List Atom) →
    Atom.tidyAll naturals indices atoms = Atom.evalAll naturals indices atoms
  | [] => rfl
  | [_] => (Nat.mul_one _).symm
  | atom :: other :: rest =>
    congrArg (atom.eval naturals indices * ·) (Atom.tidyAll_eq naturals indices (other :: rest))

mutual

theorem Size.tidy_eq (naturals indices : List Nat) : (size : Size) →
    size.tidy naturals indices = size.eval naturals indices
  | .mk terms => Term.tidyAll_eq naturals indices terms
termination_by structural size => size

theorem Term.tidyAll_eq (naturals indices : List Nat) : (terms : List Term) →
    Term.tidyAll naturals indices terms = Term.evalAll naturals indices terms
  | [] => rfl
  | [term] => (Term.tidy_eq naturals indices term).trans (Nat.add_zero _).symm
  | .mk number [] (.mk []) :: other :: rest => by
    have more := Term.tidyAll_eq naturals indices (other :: rest)
    change Term.tidyAll naturals indices (other :: rest) + number = _
    rw [more, Term.evalAll, Nat.add_comm]
    simp [Term.eval, Atom.evalAll, Size.eval, Term.evalAll]
  | .mk coefficient (atom :: atoms) exponent :: other :: rest => by
    have first := Term.tidy_eq naturals indices (.mk coefficient (atom :: atoms) exponent)
    have more := Term.tidyAll_eq naturals indices (other :: rest)
    change Term.tidy naturals indices (.mk coefficient (atom :: atoms) exponent) +
      Term.tidyAll naturals indices (other :: rest) = _
    rw [first, more]
    rfl
  | .mk coefficient [] (.mk (term :: terms)) :: other :: rest => by
    have first := Term.tidy_eq naturals indices (.mk coefficient [] (.mk (term :: terms)))
    have more := Term.tidyAll_eq naturals indices (other :: rest)
    change Term.tidy naturals indices (.mk coefficient [] (.mk (term :: terms))) +
      Term.tidyAll naturals indices (other :: rest) = _
    rw [first, more]
    rfl
termination_by structural terms => terms

theorem Term.tidy_eq (naturals indices : List Nat) : (term : Term) →
    term.tidy naturals indices = term.eval naturals indices
  | .mk coefficient atoms exponent => by
    have power := Size.tidy_eq naturals indices exponent
    unfold Term.tidy
    split <;> simp_all [Term.eval, Atom.tidyAll_eq, Atom.evalAll, Size.eval, Term.evalAll,
      Term.powered_eq]
termination_by structural term => term

end

mutual

/-- The ground type of a written type, with its bounds and lengths in the form that an author
writes. The naturals of a handle and of a type parameter are their values (`Size.eval`). -/
def Ty.tidy (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty → GroundTy
  | .bool => .bool
  | .nat => .nat
  | .bounded bound => .bounded (bound.tidy naturals indices)
  | .bytes => .bytes
  | .primitive key => .primitive key
  | .sequence item length =>
    .sequence (length.tidy naturals indices) fun position =>
      item.tidy naturals families
        (position.val :: (length.tidy naturals indices - position.val - 1) :: indices)
  | .tuple items => .tuple (Ty.tidyAll naturals families indices items)
  | .variant cases => .variant (Ty.tidyAll naturals families indices cases)
  | .handle kind sizes types =>
    .handle kind (sizes.map (·.eval naturals indices)) (Ty.tidyAll naturals families indices types)
  | .parameter position arguments =>
    (families.getD position fun _ => .tuple []) (arguments.map (·.eval naturals indices))
termination_by structural type => type

/-- The ground types of a list of written types, with their bounds and lengths in that form. -/
def Ty.tidyAll (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) : List Ty → List GroundTy
  | [] => []
  | type :: rest =>
    type.tidy naturals families indices :: Ty.tidyAll naturals families indices rest
termination_by structural types => types

end

mutual

theorem Ty.tidy_eq (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (type : Ty) → (indices : List Nat) →
      type.tidy naturals families indices = type.eval naturals families indices
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .bounded bound, indices => congrArg GroundTy.bounded (Size.tidy_eq naturals indices bound)
  | .bytes, _ => rfl
  | .primitive _, _ => rfl
  | .sequence item length, indices => by
    change GroundTy.sequence _ _ = GroundTy.sequence _ _
    rw [Size.tidy_eq]
    exact congrArg (GroundTy.sequence _) (funext fun position =>
      Ty.tidy_eq naturals families item _)
  | .tuple items, indices => congrArg GroundTy.tuple (Ty.tidyAll_eq naturals families items indices)
  | .variant cases, indices =>
    congrArg GroundTy.variant (Ty.tidyAll_eq naturals families cases indices)
  | .handle kind sizes types, indices =>
    congrArg (GroundTy.handle kind _) (Ty.tidyAll_eq naturals families types indices)
  | .parameter _ _, _ => rfl
termination_by structural type => type

theorem Ty.tidyAll_eq (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (types : List Ty) → (indices : List Nat) →
      Ty.tidyAll naturals families indices types = Ty.evalAll naturals families indices types
  | [], _ => rfl
  | type :: rest, indices => by
    change _ :: _ = _ :: _
    rw [Ty.tidy_eq naturals families type indices, Ty.tidyAll_eq naturals families rest indices]
termination_by structural types => types

end

end

end Quod.Datum
