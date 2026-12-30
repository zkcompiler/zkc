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

end

end QuodSchemes.SumCheck.Author
