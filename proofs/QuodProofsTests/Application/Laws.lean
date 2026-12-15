module

public import QuodSchemes.EqualRatio.Algebra

/-! Two independently answerable inputs to an existing mathematical rule. -/

namespace QuodProofsTests.Application.Laws

@[expose] public section

def Distribute : Prop :=
  ∀ {F : Type} [_field : Field F] (a b c : F), (a + b) * c = a * c + b * c

def Associate : Prop :=
  ∀ {F : Type} [_field : Field F] (a b c : F), a * b * c = a * (b * c)

end

end QuodProofsTests.Application.Laws
