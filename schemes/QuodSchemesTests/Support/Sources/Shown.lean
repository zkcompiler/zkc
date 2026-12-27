module

/-! How a number is shown, in an example for `QuodSchemesTests.Support.Sources`. The instance that
Lean derives for the type of trees in `QuodSchemesTests.Support.Sources.Example` computes with it.
That instance is `partial`, and no term names what is here. -/

namespace QuodSchemesTests.Support.Sources.Shown

@[noinline] public def shown (count : Nat) : Std.Format := count.repr

public scoped instance : Repr Nat := ⟨fun count _ => shown count⟩

end QuodSchemesTests.Support.Sources.Shown
