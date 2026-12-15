module

public import Demonstrandum.Statement.GoalStatement
public import Demonstrandum.Theory.Route
import Demonstrandum.Game.Laws

/-!
# From a route to the statement of a goal

The last step of every proof of a goal. The game that the template of the goal's property
gives has a route whose targets are left: the problems of the goal's reductions. The players
that the reductions' constructed algorithms build are the route's built players, the counts
that each reduction states have values that are not below the counts of the route's
construction, and the goal's error has a value that is not below the route's bound at the
advantages of those players. Then the goal's statement holds. What a proof of a goal owes is therefore the route, the three facts
that tie it to the goal's data, and nothing about any player.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary}

/-- Built players within the counts of their constructions are within counts that are not
below them. -/
theorem within_counts {naturals : List Nat} {budget : Budget}
    {reductions : List (Reduction Resolved)} {built : List Solver} {allowed : List Budget}
    (stated : List.Forall₂ (fun (reduction : Reduction Resolved) (given : Budget) =>
      reduction.construction.within naturals budget ∧
      ∃ counts, countsAt naturals budget reduction.counts = some counts ∧
        ∀ counted, given counted ≤ counts counted) reductions allowed)
    (held : List.Forall₂ (fun (entry : Solver) (given : Budget) =>
      entry.problem.within given entry.player) built allowed) :
    List.Forall₂ (fun (reduction : Reduction Resolved) (entry : Solver) =>
      reduction.construction.within naturals budget ∧
      ∃ counts, countsAt naturals budget reduction.counts = some counts ∧
        entry.problem.within counts entry.player) reductions built := by
  induction stated generalizing built with
  | nil => cases held; exact .nil
  | cons first _ rest =>
    cases held with
    | cons one others =>
      exact .cons ⟨first.1, first.2.elim fun counts valued =>
        ⟨counts, valued.1, Game.within_mono _ valued.2 one⟩⟩ (rest others)

/-- The statement of a goal from a route of the game that the template of its property gives. -/
theorem goalStatement_of_route {deployments : Deployments} (model : Model vocabulary)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    {template : Template vocabulary}
    (found : property scheme.goals[position].property = some template)
    {played : Game}
    (plays : ∀ budget,
      template deployments model scheme scheme.goals[position].construction budget = some played)
    (constructed : ∀ budget, ∀ algorithm ∈ scheme.goals[position].construction,
      algorithm.within scheme.naturals budget)
    {targets : List Game} (route : Route played targets)
    (solved : ∀ budget player, scheme.goals[position].reductions.mapM
      (model.solve scheme.naturals played budget player) = some (route.constructions.solved player))
    (counted : ∀ budget, List.Forall₂ (fun (reduction : Reduction Resolved) (built : Budget) =>
      reduction.construction.within scheme.naturals budget ∧
      ∃ counts, countsAt scheme.naturals budget reduction.counts = some counts ∧
        ∀ counted, built counted ≤ counts counted)
      scheme.goals[position].reductions (route.constructions.counts budget))
    (valued : ∀ budget player, played.within budget player →
      ∃ bound, errorAt scheme.naturals budget (route.constructions.advantages player)
          scheme.goals[position].error = some bound ∧
        route.error budget (route.constructions.advantages player) ≤ bound) :
    GoalStatement deployments model scheme position :=
  ⟨template, found, fun budget => ⟨played, plays budget, constructed budget, fun player held =>
    ⟨_, solved budget player,
      within_counts (counted budget) (route.constructions.solved_within budget player held),
      (valued budget player held).elim fun bound claimed =>
        ⟨bound, (route.constructions.advantages_eq_solved player) ▸ claimed.1,
          (route.bound budget player held).trans claimed.2⟩⟩⟩⟩


/-- The template of soundness at a checked scheme with no setup, whose generated verifier and
calling convention are given, is the game of soundness of that verifier and the scheme's
relation. -/
theorem soundness_of_generated {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme)
    {verify : Resolved} (generated : scheme.verifier v deployments = some verify)
    (bare : scheme.setupStage = none) {inputs : GameInputs}
    (convention : scheme.inputs v deployments = some inputs)
    (constructed : Option (Constructed Resolved)) (budget : Budget) :
    soundness deployments model scheme constructed budget =
      some (model.sound verify scheme.relation scheme.naturals inputs.claim inputs.proof
        inputs.witness) := by
  unfold soundness
  rw [convention, generated, bare]

/-- The template of completeness at a checked scheme with no setup whose deployment is not over
a channel, whose generated verifier and prover and calling convention are given, is the game of
completeness offline of those programs and the scheme's relation. -/
theorem completeness_of_generated {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme)
    {verify prove : Resolved} (generated : scheme.verifier v deployments = some verify)
    (proving : scheme.prover v deployments = some prove) (bare : scheme.setupStage = none)
    (offline : scheme.deployment.coins ≠ .channel)
    {inputs : GameInputs} (convention : scheme.proverInputs v deployments = some inputs)
    (constructed : Option (Constructed Resolved)) (budget : Budget) :
    completeness deployments model scheme constructed budget =
      some (model.complete verify prove scheme.relation scheme.naturals inputs.claim
        inputs.witness) := by
  unfold completeness
  split
  · contradiction
  · rw [convention, generated, proving, bare]

/-- The template of soundness at a checked scheme with a setup stage, whose generated keys,
verifier and calling convention are given, is the game of soundness after the setup: the keys
run honestly before the player chooses the claim, and the verifier given their public output. -/
theorem soundness_after_setup {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme)
    {verify keys : Resolved} {setup : ResolvedDescription}
    (generated : scheme.verifier v deployments = some verify)
    (staged : scheme.setupStage = some setup)
    (keyed : scheme.keys v = some keys) {inputs : GameInputs}
    (convention : scheme.inputs v deployments = some inputs)
    (constructed : Option (Constructed Resolved)) (budget : Budget) :
    soundness deployments model scheme constructed budget =
      some (model.soundAfter keys verify scheme.relation scheme.naturals scheme.setupRoles
        inputs.claim inputs.proof inputs.witness) := by
  unfold soundness
  rw [convention, generated, staged, keyed]

/-- A scheme whose generated verifier has no calling convention of the games (a tag, a claim
and a proof of data, returning the empty tuple) has no game of soundness. -/
theorem soundness_of_refused {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme)
    (refused : scheme.inputs v deployments = none)
    (constructed : Option (Constructed Resolved)) (budget : Budget) :
    soundness deployments model scheme constructed budget = none := by
  unfold soundness
  rw [refused]

/-- A scheme whose generated prover has no calling convention of the games offline, and whose
generated programs have none over a channel, has no game of completeness. -/
theorem completeness_of_refused {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) (refused : scheme.proverInputs v deployments = none)
    (unheard : scheme.channelInputs v deployments = none)
    (constructed : Option (Constructed Resolved)) (budget : Budget) :
    completeness deployments model scheme constructed budget = none := by
  unfold completeness
  split <;> simp [refused, unheard]

end

end Demonstrandum
