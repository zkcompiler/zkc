module

public import Demonstrandum.Bridge.Opening.Search
public import Demonstrandum.Bridge.Goal.Route

/-!
# The goal of completeness at a table of services, from acceptance

A scheme whose generated prover and verifier run at a table of services meets its goal of
completeness with no error where every outcome of the honest run of a related claim accepts, from
every two caches (`ServiceTable.complete_of_accepts`): no player wins the game
(`ServiceTable.search_never`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

namespace ServiceTable

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]
  (a : ServiceTable v X Seed)

/-- **The goal of completeness of a scheme at a table of services**, with no error: where every
outcome of the honest run of the generated prover and verifier accepts, at every tag, claim and
witness that the scheme's relation relates and from every two caches. The goal's error has a value
at every budget, and the advantage of every player is zero. -/
theorem complete_of_accepts {deployment : Deployment} (valid : a.assembly.valid = true)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.completeness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify prove : Resolved} {claim witness : GroundTy}
    (programs : scheme.GeneratedProver v deployment verify prove
      ⟨claim, .bytes, witness⟩)
    (accepts : ∀ (given : ElAll a.model.interpretation.carrier [.bytes, claim, witness]),
      relates a.model.interpretation scheme.relation scheme.naturals
        [encode a.model.interpretation.carrier claim given.2.1,
          encode a.model.interpretation.carrier witness given.2.2.1] →
      ∀ lineCache hashCache,
        ∀ ended ∈ support ((a.model.honest verify prove scheme.naturals .bytes
            [encode a.model.interpretation.carrier .bytes given.1,
              encode a.model.interpretation.carrier claim given.2.1]
            (encode a.model.interpretation.carrier witness given.2.2.1)).run
              (a.state lineCache hashCache)),
          ended.1 = true)
    (stated : ∀ budget, ∃ bound,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some bound) :
    GoalStatement deployment a.model scheme position := by
  classical
  refine ⟨completeness, by rw [property]; simp [Demonstrandum.property], fun budget =>
    ⟨_, by
      rw [unconstructed]
      exact completeness_of_generated a.model scheme programs.generated programs.proving
        programs.bare programs.offline programs.convention budget,
      by rw [unconstructed]; simp, fun player _ => ⟨[], by rw [alone]; rfl,
        by rw [alone]; exact .nil, ?_⟩⟩⟩
  obtain ⟨bound, valued⟩ := stated budget
  refine ⟨bound, valued, ?_⟩
  show (a.model.search _).advantage player ≤ bound
  rw [a.search_never valid _ ?_ player]
  · exact zero_le
  intro given lineCache hashCache won member
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, support_bind,
    Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at member
  obtain ⟨⟨accepted, after⟩, inside, rfl⟩ := member
  by_cases related : relates a.model.interpretation scheme.relation scheme.naturals
    [encode a.model.interpretation.carrier claim given.2.1,
      encode a.model.interpretation.carrier witness given.2.2.1]
  · cases accepted with
    | true => simp
    | false => cases accepts given related lineCache hashCache _ inside
  · simp [inRelation, related]

end ServiceTable

end

end Demonstrandum.Opening
