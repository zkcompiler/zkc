module

public import QuodSchemes.EqualRatio.Spec

/-!
# The two registered demands at the installed scheme

Each body is the type of an original public theorem. In particular their binder orders
are different. Neither the rules nor the mathematical inputs occur here.
-/

namespace QuodProofs.EqualRatio

open QuodSchemes.EqualRatio OracleSpec OracleComp

@[expose] public section

def soundness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
    statement F request ⟨0, Nat.zero_lt_two⟩

def completeness : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F],
    statement F request ⟨1, Nat.one_lt_two⟩

end

end QuodProofs.EqualRatio
