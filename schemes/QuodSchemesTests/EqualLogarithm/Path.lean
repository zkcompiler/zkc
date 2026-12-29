module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.EqualLogarithm.Published
import QuodSchemesTests.Support.Bound

/-!
# How large the bounds of the equality of two logarithms are

The kernel computes what `just path` says of the bounds of its two goals. What is said of soundness
at 2^64 queries holds of the bound at which the theorem has the instance sound, and nothing else
that can be said does. That the text gives the released instance and that each goal has a theorem is
decided by the command alone, which `just test-path` runs at this text.
-/

namespace QuodSchemesTests.EqualLogarithm.Path

open Demonstrandum QuodSchemes.EqualLogarithm QuodSchemesTests.Support.Bound

/-- Soundness and completeness where a player asks at most 2^64, and where it asks at most 2^80,
queries of the line. -/
example : [64, 80].map (fun bits => Line.scheme.goals.map (boundOf deployed.1 · bits)) =
    [[some (.power 1919), some .zero], [some (.power 1759), some .zero]] := by kernel_rfl

/-- The theorem of soundness is at `Published.bound`. -/
example := (Published.sound : Sound QuodLibrary.catalogue _ _ _ _ _ Published.bound)

/-- **What is said of the bound of the theorem is `.power 1919`, and nothing else**: at 2^64 queries
it is at most `2 ^ -191.9` and above `2 ^ -192`. -/
theorem said_iff (said : Magnitude) :
    said.Holds (Published.bound fun _ => 2 ^ 64) ↔ said = .power 1919 := by
  have none : deployed.1.naturals = [] := by kernel_rfl
  have computed : boundOf deployed.1 Line.goals[0] 64 = some (.power 1919) := by kernel_rfl
  have holds := boundOf_holds (fun budget => by rw [none]; exact Published.error_sound budget)
    computed
  exact ⟨(·.unique holds), fun same => same ▸ holds⟩

/-- So it is not the one a tenth below, nor the one a tenth above. -/
example : ¬(Magnitude.power 1920).Holds (Published.bound fun _ => 2 ^ 64) ∧
    ¬(Magnitude.power 1918).Holds (Published.bound fun _ => 2 ^ 64) := by
  rw [said_iff, said_iff]
  decide

end QuodSchemesTests.EqualLogarithm.Path
