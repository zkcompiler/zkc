module

public import QuodSchemesTests.Support.Sources.Swift

/-! A function that is compiled as another one, in an example for
`QuodSchemesTests.Support.Sources`. The other is in `QuodSchemesTests.Support.Sources.Swift`. -/

namespace QuodSchemesTests.Support.Sources.Replaced

public def slow (count : Nat) : Nat := count + 0

@[csimp] public theorem slow_eq : @slow = @Swift.swift := by
  funext count
  rfl

end QuodSchemesTests.Support.Sources.Replaced
