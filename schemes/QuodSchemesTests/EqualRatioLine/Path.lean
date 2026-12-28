module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText

/-!
# The equal ratio over the line from its text to its theorems

What `just path` decides without the native tool, at the text of the equal ratio over the line. The
text gives the instance and the prover of the published theorems over the integers modulo
`2 ^ 255 - 19`, and each of its goals has a theorem. With a smaller bound, a relation of one pair or
another prover its instance is the same, and it is not proved: with another prover its soundness has
a theorem, and its completeness has none. With another purpose or slot, or over the second version
of the arithmetic, it has another instance.
-/

namespace QuodSchemesTests.EqualRatioLine.Path

open Demonstrandum Quod.Datum QuodSchemesTests.Support.Path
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

/-- Over the second version of the arithmetic, which is another deployment: another instance, of the
same prover. No theorem is about it. -/
example : compared released
    (changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod"
      "use arithmetic 1" "use arithmetic 2" "= arithmetic 1 (" "= arithmetic 2 (") [] =
    [some (false, true, false)] := by kernel_rfl

/-- The same of a text that uses the unit `group` besides and has a difference in its check. Its
deployment does not have that unit, and the scheme has an instance. -/
example : compared released
    (changed_characters% "../../QuodSchemes/EqualRatioLine/equal_ratio_line.quod"
      "use arithmetic 1" "use arithmetic 2\nuse group 1" "= arithmetic 1 (" "= arithmetic 2 ("
      "z * g == a + c * u" "z * g - c * u == a") [] =
    [some (false, true, false)] := by kernel_rfl

/-- Another purpose. -/
example : compared released (changed% "x04" "x05") [] = [some (false, false, false)] := by
  kernel_rfl

/-- A slot of one byte more. -/
example : compared released (changed% "slot = 64" "slot = 65") [] =
    [some (false, false, false)] := by kernel_rfl

end QuodSchemesTests.EqualRatioLine.Path
