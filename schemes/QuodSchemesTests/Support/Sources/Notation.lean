module

public meta import Lean.Elab.Command
public meta import QuodSchemesTests.Support.Sources.Count

/-! A notation, in an example for `QuodSchemesTests.Support.Sources`. It leaves a numeral in a term,
and no name. -/

/-- `twice% 2` is the numeral `4`. -/
macro "twice% " count:num : term =>
  return Lean.quote (QuodSchemesTests.Support.Sources.Count.twice count.getNat)
