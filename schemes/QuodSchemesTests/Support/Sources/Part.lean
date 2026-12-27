module

public import QuodSchemesTests.Support.Sources.Notation

/-! A type that is written with a notation, in an example for `QuodSchemesTests.Support.Sources`.
The notation is that of `QuodSchemesTests.Support.Sources.Notation`. -/

namespace QuodSchemesTests.Support.Sources.Part

public structure Part where
  digit : Fin (twice% 2)

end QuodSchemesTests.Support.Sources.Part
