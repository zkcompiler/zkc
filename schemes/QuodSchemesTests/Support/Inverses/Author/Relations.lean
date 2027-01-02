module

public import Mathlib.Algebra.Field.Defs

/-!
# The relation of the scheme of two inverses, in a reader's words

It is over any field, and the published statements name it.
-/

namespace QuodSchemesTests.Support.Inverses.Author

@[expose] public section

/-- **The relation of `Nonzero`**: what the prover knows are inverses of the two elements. -/
def Nonzero.Related {F : Type} [Field F] (values inverses : F × F × Unit) : Prop :=
  values.1 * inverses.1 = 1 ∧ values.2.1 * inverses.2.1 = 1

end

end QuodSchemesTests.Support.Inverses.Author
