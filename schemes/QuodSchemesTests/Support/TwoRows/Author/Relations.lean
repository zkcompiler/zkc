module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# The relation of the scheme of two rows, in a reader's words

It is over any commutative group, and the published statements name it.
-/

namespace QuodSchemesTests.Support.TwoRows.Author

@[expose] public section

/-- The sum of a row: of its one element and of the `n` more. -/
def total {G : Type} [AddCommGroup G] {n : Nat} (row : G × (Fin n → G) × Unit) : G :=
  row.1 + ∑ place, row.2.1 place

/-- **The relation of `Rows`**: the first element of the claim is the sum of the two rows. Nothing
is known beside the claim. -/
def Rows.Related {G : Type} [AddCommGroup G] (n : Nat)
    (claim : G × (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) × Unit) (_ : Unit) : Prop :=
  total claim.2.1 + total claim.2.2.1 = claim.1

end

end QuodSchemesTests.Support.TwoRows.Author
