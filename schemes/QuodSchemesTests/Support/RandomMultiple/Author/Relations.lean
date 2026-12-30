module

public import Mathlib.Algebra.Field.Defs

/-!
# The relation of the scheme of random multiples, in a reader's words

It is over any field, and the published statements name it.
-/

namespace QuodSchemesTests.Support.RandomMultiple.Author

@[expose] public section

/-- **The relation of `Line`**: the claim is zero. Nothing is known beside the claim. -/
def Line.Related {F : Type} [Field F] (_rounds : Nat) (claim : F) (_ : Unit) : Prop :=
  claim = 0

end

end QuodSchemesTests.Support.RandomMultiple.Author
