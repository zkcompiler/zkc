module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.EqualLogarithm.Published
import QuodSchemesTests.Support.Bound

/-!
# How large the bounds of the equality of two logarithms are

The kernel computes what `just path` says of the bounds of its two goals. That the text gives the
released instance and that each goal has a theorem is decided by the command alone, which
`just test-path` runs at this text.
-/

namespace QuodSchemesTests.EqualLogarithm.Path

open QuodSchemes.EqualLogarithm QuodSchemesTests.Support.Bound

/-- Soundness and completeness where a player asks at most 2^64, and where it asks at most 2^80,
queries of the line. -/
example : [64, 80].map (fun bits => Line.scheme.goals.map (boundOf deployed.1 · bits)) =
    [[some (.power 1919), some .zero], [some (.power 1759), some .zero]] := by kernel_rfl

end QuodSchemesTests.EqualLogarithm.Path
