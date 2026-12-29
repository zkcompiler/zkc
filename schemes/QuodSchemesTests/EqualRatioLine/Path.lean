module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.Support.Bound
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText

/-!
# The equal ratio over the line from its text to its theorems

What `just path` decides without the native tool, at the text of the equal ratio over the line. The
text gives the instance and the prover of the published theorems over the integers modulo
`2 ^ 255 - 19`, and each of its goals has a theorem. With a smaller bound, a relation of one pair or
another prover its instance is the same, and it is not proved: with another prover its soundness has
a theorem, and its completeness has none. With another purpose or slot it has another instance.

What the command says of the bound of its soundness holds of the bound of the published theorem.
-/

namespace QuodSchemesTests.EqualRatioLine.Path

open Demonstrandum Quod.Datum QuodSchemesTests.Support.Bound QuodSchemesTests.Support.Path
open QuodSchemes.EqualRatioLine (scheme deployed proverCode)

/-- The text of the scheme. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod" $old $new)

/-- The scheme, the instance and the prover that the published theorems are about. -/
def released : Placed :=
  ⟨scheme 64 (2 ^ 255 - 19), deployed 64 (2 ^ 255 - 19) 32, proverCode 64⟩

/-- **The text gives the released scheme, instance and prover.** -/
theorem placed_text : placed text% [] = [some released] := by kernel_rfl

theorem released_proved : released.proved = true := by kernel_rfl

/-- So **each goal that the text states is published of the instance that the text gives**. -/
example (goal : Goal Resolved) (stated : goal ∈ released.scheme.goals) :
    GoalPublished QuodLibrary.catalogue released.whole released.prover released.scheme.relation
      goal :=
  (published_of_proved released_proved).2 goal stated

/-- How large the bounds of its goals are where a player asks at most 2^64, and where it asks at
most 2^80, queries of the line. -/
theorem magnitudes : [64, 80].map (fun bits => released.scheme.goals.map fun goal =>
      (goal.property, boundOf released.whole goal bits)) =
    [[(Property.soundness, some (.power 1909)), (Property.completeness, some .zero)],
      [(Property.soundness, some (.power 1749)), (Property.completeness, some .zero)]] := by
  kernel_rfl

/-- So **the instance is sound at a bound that is at most `2 ^ -190.9` at 2^64 queries**. -/
example : ∃ (types : Carriers) (claim witness : GroundTy) (related : Relates types claim witness)
    (bound : Budget → ENNReal),
    released.whole.Sound QuodLibrary.catalogue types claim witness related bound ∧
      bound (fun _ => 2 ^ 64) ≤ 2 ^ (-(1909 / 10) : ℝ) := by
  have two : released.scheme.goals.length = 2 := by kernel_rfl
  have said : boundOf released.whole released.scheme.goals[0] 64 = some (.power 1909) := by
    kernel_rfl
  have named : released.scheme.goals[0].property = Property.soundness := by kernel_rfl
  have published := (published_of_proved released_proved).2 released.scheme.goals[0]
    (List.getElem_mem _)
  obtain ⟨types, claim, witness, related, bound, ⟨least, -⟩, ⟨-, sound⟩ | ⟨other, -⟩⟩ :=
    holds_of_published published said
  · exact ⟨types, claim, witness, related, bound, sound, by exact_mod_cast least⟩
  · exact absurd (named.symm.trans other) (by decide)

/-- The bound without the verifier's own coin. -/
example : compared released (changed% "(line::queries + 1)" "line::queries") [] =
    [some (true, true, false)] := by kernel_rfl

/-- A relation of the first pair alone. -/
example : compared released (changed% "bool::and(u == first, v == second)" "u == first") [] =
    [some (true, true, false)] := by kernel_rfl

/-- The response with the two terms of its sum exchanged: another prover, of the same instance and
the same two goals. -/
example : compared released (changed% "send r + c * x to V" "send c * x + r to V") [] =
    [some (true, false, false)] := by kernel_rfl

/-- **Soundness holds whatever the prover is**, so the theorem publishes it with that prover too.
Completeness is a theorem about the other prover, and this is what is said of it. -/
example : ((placed (changed% "send r + c * x to V" "send c * x + r to V") []).reduceOption.flatMap
      fun made => made.goals.map fun (goal, found) => (found.map (·.name), made.near goal)) =
    [(some "QuodSchemes.EqualRatioLine.Published.sound_p25519_goal",
        [("QuodSchemes.EqualRatioLine.Published.sound_p25519_goal", .others [])]),
      (none,
        [("QuodSchemes.EqualRatioLine.Published.complete_p25519_goal", .others ["prover"])])] := by
  kernel_rfl

/-- Another purpose. -/
example : compared released (changed% "x04" "x05") [] = [some (false, false, false)] := by
  kernel_rfl

/-- A slot of one byte more. -/
example : compared released (changed% "slot = 64" "slot = 65") [] =
    [some (false, false, false)] := by kernel_rfl

end QuodSchemesTests.EqualRatioLine.Path
