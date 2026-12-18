module

public import Demonstrandum.Bridge.Goal.Route
public import Demonstrandum.Theory.Route
import Demonstrandum.Semantics.Value
import Demonstrandum.Theory.Route.Carried
import VCVio.EvalDist.ProbabilityBounds

/-!
# Knowledge bounds soundness

The game of straight-line knowledge (`Model.knows`) and the game of soundness (`Model.sound`) of
a verifier and a relation, at the types of a claim, a proof and a witness, have the same players,
which give a tag, a claim and a proof, and count the same queries. At a player, the game of
knowledge is the search game of the model whose referee runs the verifier and then the extractor
built from that player (`Model.knows_advantage`); the game of soundness is the search game whose
referee runs the verifier alone. Where the verifier accepts a claim that no witness of the
witness type is in the relation with, no extractor finds one: what an extractor gives is a value
of the witness type or none, and the relation is tested at it as the game of soundness tests
it. So every player wins the game of knowledge, at every extractor built from it, at least as
often as the game of soundness (`Model.sound_le_knows`), and every bound of the game of knowledge
is a bound of the game of soundness (`Model.sound_bounded_of_knows`).

In the vocabulary of routes, this is a route from the game of soundness whose one target is the
game of knowledge, whose construction leaves the player as it is and whose bound adds nothing
(`Model.knowledgeRoute`). At a checked scheme, the statement of a goal of knowledge gives the
statement of a goal of soundness with the same reductions and the same error
(`goalStatement_soundness_of_knowledge`): at each budget the two templates give the two games at
the generated verifier and the scheme's relation, and the two games have one face, so the
reductions build the same solvers from a player.

What the referee reads of an extractor that gives one value (`Model.knowledgeReferee_gives`): a
missing witness loses wherever the verifier accepts, and a witness is tested by the relation.
What the reading of an extractor over universal values gives (`Model.readExtractor_missing`,
`Model.readExtractor_unread`, `Model.readExtractor_encode`): none where the universal extractor
gives none or a value that does not read at the witness type, and the witness itself where it
gives the universal form of a witness.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The templates by key -/

/-- The template of the key of soundness. -/
theorem property_soundness {vocabulary : Vocabulary} :
    property (vocabulary := vocabulary) Property.soundness = some soundness := by
  simp [property, Property.soundness, Property.completeness]

/-- The template of the key of knowledge. -/
theorem property_knowledge {vocabulary : Vocabulary} :
    property (vocabulary := vocabulary) Property.knowledge = some knowledge := by
  simp [property, Property.soundness, Property.completeness, Property.knowledge]

variable {vocabulary : Vocabulary} (model : Model vocabulary) {verify relation : Resolved}
  {naturals : List Nat} {claim proof witness : GroundTy}

/-! ## Reading an extractor -/

/-- An extractor over universal values that gives none: its reading gives none. -/
theorem Model.readExtractor_missing (extract : model.universalFace.Player)
    (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (missing : extract (encodeAll model.interpretation.carrier _ given) = pure none) :
    model.readExtractor claim proof witness extract given = pure none := by
  simp only [Model.readExtractor]
  rw [missing]
  rfl

/-- An extractor over universal values that gives a value that does not read at the witness
type: its reading gives none. -/
theorem Model.readExtractor_unread (extract : model.universalFace.Player)
    (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (value : Val model.interpretation.carrier)
    (gives : extract (encodeAll model.interpretation.carrier _ given) = pure (some value))
    (unread : decode model.interpretation.carrier witness value = none) :
    model.readExtractor claim proof witness extract given = pure none := by
  simp only [Model.readExtractor]
  rw [gives]
  erw [map_pure]
  rw [Option.bind_some, unread]
  rfl

/-- An extractor over universal values that gives the universal form of a witness: its reading
gives that witness. -/
theorem Model.readExtractor_encode (extract : model.universalFace.Player)
    (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (known : El model.interpretation.carrier witness)
    (gives : extract (encodeAll model.interpretation.carrier _ given) =
      pure (some (encode model.interpretation.carrier witness known))) :
    model.readExtractor claim proof witness extract given = pure (some known) := by
  simp only [Model.readExtractor]
  rw [gives]
  erw [map_pure]
  rw [Option.bind_some, decode_encode]
  rfl

/-! ## The referee of knowledge -/

open Classical in
/-- The referee of knowledge at an extractor that gives one value on what the player gave: the
verdict of the verifier and the test of that value. Where the value is none, the player has won
exactly where the verifier accepts; where it is a witness, where the verifier accepts and the
witness is not in the relation with the claim. -/
theorem Model.knowledgeReferee_gives (extract : (model.extractorFace claim proof witness).Player)
    (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (found : Option (El model.interpretation.carrier witness))
    (gives : extract given = pure found) :
    model.knowledgeReferee verify relation naturals claim proof witness extract given =
      (fun outcome => accepts outcome && !found.any fun witnessed =>
        decide (inRelation model.interpretation relation naturals claim witness given.2.1
          witnessed)) <$>
        model.runs verify naturals (encodeAll model.interpretation.carrier _ given) := by
  simp only [Model.knowledgeReferee, gives]
  erw [simulateQ_pure]
  rw [map_eq_bind_pure_comp]
  exact bind_congr fun _ => rfl

/-! ## The two games -/

/-- At a player, the game of knowledge is the search game of the model whose referee runs the
extractor built from that player. -/
theorem Model.knows_advantage
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player)
    (player : (model.knows verify relation naturals claim proof witness extract).Player) :
    (model.knows verify relation naturals claim proof witness extract).advantage player =
      (model.search (model.knowledgeReferee verify relation naturals claim proof witness
        (extract player))).advantage player :=
  rfl

/-- The game of knowledge and the game of soundness have the same players. -/
theorem Model.knows_player
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player) :
    (model.knows verify relation naturals claim proof witness extract).Player =
      (model.sound verify relation naturals claim proof witness).Player :=
  rfl

/-- The game of knowledge and the game of soundness count the same queries: a player is within a
budget at the one exactly where it is within the budget at the other. -/
theorem Model.knows_within
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player)
    {budget : Budget} {player : (model.sound verify relation naturals claim proof witness).Player} :
    (model.knows verify relation naturals claim proof witness extract).within budget player ↔
      (model.sound verify relation naturals claim proof witness).within budget player :=
  Iff.rfl

/-- A search game of the model whose referee, on everything a player gives and from every state
of the world, says yes at most as often as another referee is won at most as often by every
player. -/
theorem Model.search_advantage_le {Output : Type}
    {first second : Output → StateT model.world.State ProbComp Bool}
    (fewer : ∀ given state, Pr{let won ← (first given).run' state}[won = true] ≤
      Pr{let won ← (second given).run' state}[won = true])
    (player : Unit → OracleComp (restrict model.interpretation (within model.asked)) Output) :
    (model.search first).advantage player ≤ (model.search second).advantage player := by
  refine le_of_eq_of_le (Game.search_advantage _ _ _ _ _ player)
    (le_of_le_of_eq ?_ (Game.search_advantage _ _ _ _ _ player).symm)
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun played => fewer played.1 played.2

open Classical in
/-- Where the verifier has accepted a claim that no witness is in the relation with, the
referee of knowledge says yes, whatever the extractor gives: it gives a value of the witness
type or none, and the relation is tested at it as the game of soundness tests it. -/
theorem Model.sound_referee_le_knowledgeReferee
    (extract : (model.extractorFace claim proof witness).Player)
    (given : ElAll model.interpretation.carrier [.bytes, claim, proof])
    (state : model.world.State) :
    Pr{let won ← ((do
        let outcome ← model.runs verify naturals (encodeAll model.interpretation.carrier _ given)
        pure (accepts outcome &&
          decide (¬ ∃ witnessed : El model.interpretation.carrier witness,
            inRelation model.interpretation relation naturals claim witness given.2.1
              witnessed)) : StateT model.world.State ProbComp Bool).run' state)}[won = true] ≤
      Pr{let won ← (model.knowledgeReferee verify relation naturals claim proof witness extract
        given).run' state}[won = true] := by
  rw [Model.knowledgeReferee]
  conv_lhs => rw [StateT.run'_eq, StateT.run_bind, map_bind]
  conv_rhs => rw [StateT.run'_eq, StateT.run_bind, map_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ended => ?_
  by_cases won : (accepts ended.1 && decide (¬ ∃ witnessed : El model.interpretation.carrier
      witness, inRelation model.interpretation relation naturals claim witness given.2.1
        witnessed)) = true
  · refine (prEvent_le_one (m := ProbComp) _).trans
      (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ ?_).symm)
    intro out member
    erw [StateT.run_bind, map_bind, mem_support_bind_iff] at member
    obtain ⟨found, -, member⟩ := member
    erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at member
    subst member
    obtain ⟨accepted, unrelated⟩ := Bool.and_eq_true_iff.mp won
    simp only [accepted, Bool.true_and, Bool.not_eq_true']
    cases found.1 with
    | none => rfl
    | some witnessed =>
      exact decide_eq_false fun related => of_decide_eq_true unrelated ⟨witnessed, related⟩
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)) zero_le
    intro out member
    rw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at member
    rw [member]
    exact won

/-- **Knowledge bounds soundness.** Every player wins the game of soundness at most as often as
the game of knowledge, at every extractor built from the player. -/
theorem Model.sound_le_knows
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player)
    (player : (model.sound verify relation naturals claim proof witness).Player) :
    (model.sound verify relation naturals claim proof witness).advantage player ≤
      (model.knows verify relation naturals claim proof witness extract).advantage player :=
  model.search_advantage_le (fun given state =>
    model.sound_referee_le_knowledgeReferee (extract player) given state) player

/-- Every bound of the game of knowledge, at an extractor built from the player, is a bound of
the game of soundness. -/
theorem Model.sound_bounded_of_knows
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player)
    {error : Budget → ENNReal}
    (bounded : (model.knows verify relation naturals claim proof witness extract).bounded error) :
    (model.sound verify relation naturals claim proof witness).bounded error :=
  fun budget player held =>
    (model.sound_le_knows extract player).trans
      (bounded budget player ((model.knows_within extract).mpr held))

/-! ## In the vocabulary of routes -/

/-- The construction from the game of soundness to the game of knowledge: the same player, at
the same budget. -/
def Model.knowledgeConstruction
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player) :
    Construction (model.sound verify relation naturals claim proof witness)
      (model.knows verify relation naturals claim proof witness extract) where
  build := fun player => player
  counts := fun budget => budget
  within := fun _ _ held => (model.knows_within extract).mpr held

/-- The route from the game of soundness to the game of knowledge: one target, the same player,
and a bound that adds nothing. A bound of the game of knowledge discharges it
(`Route.discharge`). -/
noncomputable def Model.knowledgeRoute
    (extract : (model.proverFace claim proof).Player →
      (model.extractorFace claim proof witness).Player) :
    Route (model.sound verify relation naturals claim proof witness)
      [model.knows verify relation naturals claim proof witness extract] :=
  Route.added (model.knowledgeConstruction extract) (fun _ => 0) fun _ player _ => by
    rw [add_zero]
    exact model.sound_le_knows extract player

/-! ## At a checked scheme -/

/-- The preparation of knowledge at a checked scheme with no setup, whose generated verifier and
calling convention are given, at a constructed algorithm whose generic part the registry has and
marks as applying at every extractor's face and whose code part takes the port of an extractor:
the convention, the code part and the generic part. -/
theorem knowledge_prepared {v : Vocabulary} {deployments : Deployments} (scheme : CheckedScheme)
    {verify : Resolved} (generated : scheme.verifier v deployments = some verify)
    (bare : scheme.setupStage = none) {inputs : GameInputs}
    (convention : scheme.inputs v deployments = some inputs) {algorithm : Constructed Resolved}
    {part : GenericPart} (found : genericParts algorithm.generic = some part)
    (marked : part.extracts = true)
    (ported : (extractorPort inputs.claim inputs.proof inputs.witness).takes v scheme.naturals
      algorithm.code = true) :
    (knowledge (vocabulary := v)).prepare deployments scheme (some algorithm) =
      some ⟨⟨verify, scheme.relation, scheme.naturals, inputs⟩, algorithm.code, part, marked⟩ := by
  simp [knowledge, CheckedScheme.convention, convention, generated, found, bare, marked, ported]

/-- The template of knowledge at a checked scheme with no setup, whose generated verifier and
calling convention are given, at a constructed algorithm whose generic part the registry has and
marks and whose code part takes the port of an extractor, is the game of knowledge of that
verifier and the scheme's relation at the extractor that the part builds around the code part. -/
theorem knowledge_of_generated {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) {verify : Resolved}
    (generated : scheme.verifier v deployments = some verify) (bare : scheme.setupStage = none)
    {inputs : GameInputs} (convention : scheme.inputs v deployments = some inputs)
    {algorithm : Constructed Resolved} {part : GenericPart}
    (found : genericParts algorithm.generic = some part) (marked : part.extracts = true)
    (ported : (extractorPort inputs.claim inputs.proof inputs.witness).takes v scheme.naturals
      algorithm.code = true) (budget : Budget) :
    knowledge.play deployments model scheme (some algorithm) budget =
      some (model.knows verify scheme.relation scheme.naturals inputs.claim inputs.proof
        inputs.witness (model.extractor scheme.naturals inputs.claim inputs.proof inputs.witness
          algorithm.code part marked budget)) := by
  rw [Template.play, knowledge_prepared scheme generated bare convention found marked ported]
  rfl

/-- Where the template of knowledge gives a game at a checked scheme, the scheme has no setup,
its generated verifier and its calling convention, the goal has a constructed algorithm whose
generic part the registry has and marks, and the game is the game of knowledge of that verifier
and the scheme's relation at the extractor that the part builds around the code part. -/
theorem knowledge_eq_some {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) {constructed : Option (Constructed Resolved)} {budget : Budget}
    {game : Game} (plays : knowledge.play deployments model scheme constructed budget = some game) :
    ∃ (verify : Resolved) (inputs : GameInputs) (algorithm : Constructed Resolved)
      (part : GenericPart) (marked : part.extracts = true),
      scheme.verifier v deployments = some verify ∧ scheme.inputs v deployments = some inputs ∧
        scheme.setupStage = none ∧ constructed = some algorithm ∧
        genericParts algorithm.generic = some part ∧
        game = model.knows verify scheme.relation scheme.naturals inputs.claim inputs.proof
          inputs.witness (model.extractor scheme.naturals inputs.claim inputs.proof
            inputs.witness algorithm.code part marked budget) := by
  obtain ⟨pieces, prepared, rfl⟩ := Option.map_eq_some_iff.mp plays
  obtain ⟨convention, found, withConvention⟩ := Option.bind_eq_some_iff.mp prepared
  obtain ⟨algorithm, rfl, withAlgorithm⟩ := Option.bind_eq_some_iff.mp withConvention
  obtain ⟨part, parted, withPart⟩ := Option.bind_eq_some_iff.mp withAlgorithm
  unfold CheckedScheme.convention at found
  obtain ⟨inputs, given, typed⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨verify, generated, built⟩ := Option.bind_eq_some_iff.mp typed
  cases built
  split at withPart
  · cases withPart
  · rename_i staged
    split at withPart
    · rename_i marked
      split at withPart
      · cases withPart
        exact ⟨verify, inputs, algorithm, part, marked, generated, given,
          Option.not_isSome_iff_eq_none.mp staged, rfl, parted, rfl⟩
      · cases withPart
    · cases withPart

/-- **A statement of knowledge gives the statement of soundness.** At a checked scheme, a goal
of soundness with no constructed algorithm and the same reductions and the same error as a goal
of knowledge holds where the goal of knowledge holds: at each budget the template of knowledge
gives the game of knowledge of the generated verifier and the template of soundness, at a goal
with no constructed algorithm, the game of soundness of the same verifier, which every player
wins at most as often; the two games have the same players within a budget and one face, so the
reductions build the same solvers from a player, and the error has the same value. -/
theorem goalStatement_soundness_of_knowledge {v : Vocabulary} {deployments : Deployments}
    (model : Model v) (scheme : CheckedScheme) (knowing sounding : Fin scheme.goals.length)
    (knowledgeKey : scheme.goals[knowing].property = Property.knowledge)
    (soundnessKey : scheme.goals[sounding].property = Property.soundness)
    (unconstructed : scheme.goals[sounding].construction = none)
    (reductions : scheme.goals[sounding].reductions = scheme.goals[knowing].reductions)
    (error : scheme.goals[sounding].error = scheme.goals[knowing].error)
    (known : GoalStatement deployments model scheme knowing) :
    GoalStatement deployments model scheme sounding := by
  obtain ⟨template, found, claimed⟩ := known
  rw [knowledgeKey, property_knowledge, Option.some.injEq] at found
  subst found
  refine ⟨soundness, by rw [soundnessKey, property_soundness], fun budget => ?_⟩
  rw [unconstructed]
  obtain ⟨game, plays, -, bounded⟩ := claimed budget
  obtain ⟨verify, inputs, algorithm, part, marked, generated, convention, bare, -, -, rfl⟩ :=
    knowledge_eq_some model scheme plays
  let extract := model.extractor scheme.naturals inputs.claim inputs.proof inputs.witness
    algorithm.code part marked budget
  refine ⟨model.sound verify scheme.relation scheme.naturals inputs.claim inputs.proof
      inputs.witness, soundness_of_generated model scheme generated bare convention budget,
    fun _ absent => absurd absent (Option.not_mem_none _), fun player held => ?_⟩
  obtain ⟨solved, built, counted, bound, valued, below⟩ :=
    bounded player ((model.knows_within extract).mpr held)
  refine ⟨solved, ?_, ?_, bound, ?_, (model.sound_le_knows extract player).trans below⟩
  · rw [reductions]
    exact built
  · rw [reductions]
    exact counted
  · rw [error]
    exact valued

end

end Demonstrandum
