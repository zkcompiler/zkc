module

public import QuodSchemes.EqualRatio.Completeness.Rule
import QuodSchemes.EqualRatio.Algebra.HonestResponse

namespace QuodSchemes.EqualRatio.Completeness

open OracleSpec OracleComp

/-- Completeness for the generated prover and verifier at the same installation. -/
public theorem complete_holds (F : Type) [Field F] [DecidableEq F] [Fintype F] [SampleableType F] :
    statement F request ⟨1, Nat.one_lt_two⟩ :=
  of_honest_response honest_response F

end QuodSchemes.EqualRatio.Completeness
