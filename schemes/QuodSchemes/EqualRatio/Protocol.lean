module

public import QuodSchemes.EqualRatio.Protocol.Bound
public import QuodSchemes.EqualRatio.Algebra.UniqueChallenge

namespace QuodSchemes.EqualRatio.Protocol

open OracleSpec OracleComp

/-- The interaction's round-by-round record with the library proof of uniqueness. -/
@[expose] public noncomputable def sound
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] :=
  soundOfUniqueChallenge F unique_challenge

end QuodSchemes.EqualRatio.Protocol
