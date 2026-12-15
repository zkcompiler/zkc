module

public import QuodProofs.EqualRatio

/-! Two independent instantiations share the very same mathematical inputs. -/

namespace QuodProofsTests.Application.Fields

open QuodSchemes.EqualRatio OracleSpec OracleComp

@[expose] public def both : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F]
    (G : Type) [Field G] [DecidableEq G] [Fintype G] [SampleableType G],
    statement F request ⟨1, Nat.one_lt_two⟩ ∧ statement G request ⟨1, Nat.one_lt_two⟩

end QuodProofsTests.Application.Fields
