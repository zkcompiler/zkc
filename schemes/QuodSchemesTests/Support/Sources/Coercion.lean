module

/-! A coercion, in an example for `QuodSchemesTests.Support.Sources`. Lean unfolds it where it is
taken, so a term that it is taken in does not name it. -/

namespace QuodSchemesTests.Support.Sources.Coercion

public scoped instance : Coe Bool Nat := ⟨Bool.toNat⟩

end QuodSchemesTests.Support.Sources.Coercion
