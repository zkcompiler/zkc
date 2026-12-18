module

meta import QuodProofs.Application
import QuodProofs.EqualRatio
import QuodProofsTests.Application.Refusals
import QuodSchemes.EqualRatio.Soundness.Rule
import QuodSchemes.EqualRatio.Completeness.Rule

/-! Build both proof terms without importing either mathematical answer. -/

namespace QuodProofsTests.EqualRatio

open Lean Meta OracleSpec OracleComp
open QuodProofsTests.Application QuodProofs QuodProofs.EqualRatio QuodSchemes.EqualRatio

-- The same goal position at a different request or denominator cannot use the rule.
private def missingService : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
    statement F { request with services := [] } ⟨0, Nat.zero_lt_two⟩

private def differentDenominator : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
    (assembly F).statement request (scheme (Fintype.card F + 1)) ⟨0, Nat.zero_lt_two⟩

run_meta do
  let rules := #[``Soundness.of_unique_challenge, ``Completeness.of_honest_response]
  let inputs := #[``HonestResponse, ``UniqueChallenge]
  for (name, needed) in [(``soundness, ``UniqueChallenge), (``completeness, ``HonestResponse)] do
    let target ← proposition name
    let plan ← derive target inputs rules
    unless plan.inputs == #[needed] do throwError "wrong obligations for {name}"
    unless ← isDefEq plan.type (← mkArrow (mkConst needed) target) do
      throwError "wrong conditional type"
    let reversed ← derive target inputs rules.reverse
    unless plan.value == reversed.value do throwError "order changed the proof"
    refuses "unsupported" (derive target #[] rules)
    refuses "unsupported" (derive target inputs #[])

  for changed in [``missingService, ``differentDenominator] do
    refuses "unsupported" (derive (← proposition changed) inputs rules)

end QuodProofsTests.EqualRatio
