module

public import QuodSchemesTests.Support.Sources.Coercion
public import QuodSchemesTests.Support.Sources.Part
public import QuodSchemesTests.Support.Sources.Replaced
public import QuodSchemesTests.Support.Sources.Shown

/-! A definition, as an example for `QuodSchemesTests.Support.Sources`. Each of its three parts
leads to modules that the others do not lead to. -/

namespace QuodSchemesTests.Support.Sources.Example

open scoped Coercion Shown

public inductive Whole where
  | of (part : Part.Part)

public inductive Tree where
  | leaf (count : Nat)
  | node (trees : List Tree)
  deriving Repr

public def root : List Whole × Std.Format × Nat :=
  ([], repr (Tree.node []), Replaced.slow true)

end QuodSchemesTests.Support.Sources.Example
