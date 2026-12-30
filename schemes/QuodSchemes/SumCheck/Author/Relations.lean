module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs

/-!
# The relations of the records of sum-check, in a reader's words

What a claim of each record of the text says, over any field. The published statements name these
and nothing else that an author writes.
-/

namespace QuodSchemes.SumCheck.Author

@[expose] public section

variable {F : Type} [Field F]

/-- **The relation of `Table`**: the value of a claim is the sum over the rows of its table of the
products of their entries. Nothing is known beside the claim. -/
def Table.Related (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → F) × F × Unit) (_ : Unit) : Prop :=
  claim.2.1 = ∑ row, ∏ column, claim.1 row column

/-- **The relation of `Tree`**: the output of a claim is the product of its inputs. Nothing is known
beside the claim. -/
def Tree.Related (n : Nat) (claim : (Fin (2 ^ n) → F) × F × Unit) (_ : Unit) : Prop :=
  ∏ input, claim.1 input = claim.2.1

/-- **The extension of a list of `2 ^ w` values**: the value at a point of the function that is
linear in each of `w` coordinates and has the values of the list at the corners. The digits of a
place are the coordinates of its corner, the lowest first. -/
def extension (w : Nat) (values : Fin (2 ^ w) → F) (point : Fin w → F) : F :=
  ∑ j : Fin (2 ^ w), (∏ i : Fin w, if (j : Nat).testBit i then point i else 1 - point i) * values j

/-- **What a layer of gates computes** of the values below it. A gate has a kind and two places,
each a point of `w` coordinates. It gives the sum of the extension of the values at its two places
where its kind is zero, and their product where its kind is one. -/
def gateValues (w : Nat) (gates : Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit)
    (values : Fin (2 ^ w) → F) : Fin (2 ^ w) → F := fun gate =>
  (1 - (gates gate).1) *
      (extension w values (gates gate).2.1 + extension w values (gates gate).2.2.1) +
    (gates gate).1 * (extension w values (gates gate).2.1 * extension w values (gates gate).2.2.1)

/-- **The outputs of a circuit**: what its layers of gates compute of the inputs, one layer after
the other from the inputs up. -/
def outputs (w n : Nat) (layers : Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit)
    (inputs : Fin (2 ^ w) → F) : Fin (2 ^ w) → F :=
  Fin.foldl n (fun values layer => gateValues w (layers layer) values) inputs

/-- **The relation of `CircuitAt`**: a claim has the layers of a circuit, its inputs, a point and a
value, and the value is that of the extension of the outputs at the point. Nothing is known beside
the claim. -/
def CircuitAt.Related (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
      (Fin w → F) × F × Unit) (_ : Unit) : Prop :=
  extension w (outputs w n claim.1 claim.2.1) claim.2.2.1 = claim.2.2.2.1

/-- **The relation of `Circuit`**: the outputs of a claim are those of its circuit at its inputs.
Nothing is known beside the claim. -/
def Circuit.Related (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
      (Fin (2 ^ w) → F) × Unit) (_ : Unit) : Prop :=
  outputs w n claim.1 claim.2.1 = claim.2.2.1

end

end QuodSchemes.SumCheck.Author
