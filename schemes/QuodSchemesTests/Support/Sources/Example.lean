module

public import QuodSchemesTests.Support.Sources.Coercion
public import QuodSchemesTests.Support.Sources.Part

/-! A definition, as an example for `QuodSchemesTests.Support.Sources`. It names a type, and the
constructor of the type names one of another module (`QuodSchemesTests.Support.Sources.Part`). It
takes a coercion (`QuodSchemesTests.Support.Sources.Coercion`). -/

namespace QuodSchemesTests.Support.Sources.Example

open scoped Coercion

public inductive Whole where
  | of (part : Part.Part)

public def root : List Whole × Nat := ([], true)

end QuodSchemesTests.Support.Sources.Example
