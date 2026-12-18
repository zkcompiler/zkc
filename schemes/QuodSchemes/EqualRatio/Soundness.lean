module

public import QuodSchemes.EqualRatio.Soundness.Rule
public import QuodSchemes.EqualRatio.Protocol

namespace QuodSchemes.EqualRatio.Soundness

open OracleSpec OracleComp

/-- Soundness for the generated verifier at the approved installation. -/
public theorem sound (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] :
    statement F request ⟨0, Nat.zero_lt_two⟩ :=
  of_unique_challenge unique_challenge F

end QuodSchemes.EqualRatio.Soundness
