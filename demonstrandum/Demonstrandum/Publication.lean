module

public import Demonstrandum.Bridge.Goal.Generated
public import Demonstrandum.Bridge.World.Safety
public import Demonstrandum.Statement.Published
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Publication.Carried

/-!
# From the statement of a goal to what is published of an instance

The statement of a goal is about a scheme at an assembly and a deployment, and what is published is
about an instance at a catalogue. `Publishes` is what the two have in common. The instance is one
that a statement can be about: it is in this language, its deployment is closed at the records of
the catalogue, the functions that the deployment names answer all that its units declare, and the
deployment makes the instance's verifier. The catalogue means by the instance's choices the model
that the scheme is stated at. The instance has the generated verifier and the scheme's naturals, and
the published relation is what the scheme's relation computes.

**Nothing is asked of the verifier's code beside.** A goal is stated of an admitted scheme, at a
model that covers the goal. That the verifier is a program of the model whose every run ends with a
verdict follows from the two (`Publishes.runsAt`, by `Instance.RunsAt.of_admitted`). Admission says
that the verifier is checked code with no step that stops a run, and coverage that it takes as many
naturals as the scheme has. The deployment carries it, so it runs alone, the model answers what it
asks, and it reads no message by a name that was not issued (`Demonstrandum.Publication.Carried`).
The calling convention gives the types of its parameters.

That a goal is stated is a premise of `Publishes.sound` and `Publishes.complete`, and no part of
`Publishes`. The two are for a scheme with no setup, and for a goal whose error has a value that
names no advantage of a solver (`GoalStatement.bounds`), since a published bound is a function of
the budget alone.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary} {a : Assembly v} {scheme : CheckedScheme} {deployment : Deployment}

/-! ## What the statement of a goal gives -/

/-- A goal that is stated at an assembly has an admitted scheme, and the assembly's model covers the
goal, which holds there. -/
theorem Assembly.of_statement {request : ModelRequest} {position : Fin scheme.goals.length}
    (stated : a.statement deployment request scheme position) :
    scheme.admitted v deployment = true ∧ a.model.covers deployment scheme position = true ∧
      GoalStatement deployment a.model scheme position := by
  obtain ⟨admitted, models, denoted, -, all⟩ := stated
  have member : a.model ∈ models := by
    unfold Registry.denotes at denoted
    split at denoted
    · simp only [Assembly.registry] at denoted
      split at denoted
      · cases denoted
        rfl
      · cases denoted
    · cases denoted
  exact ⟨admitted, all _ member⟩

/-- An error that has a value where no advantage is given has that value at any advantages. -/
theorem errorAt_of_nil {naturals : List Nat} {budget : Budget} {error : Error} {bound : ENNReal}
    (valued : errorAt naturals budget [] error = some bound) (advantages : List ENNReal) :
    errorAt naturals budget advantages error = some bound := by
  induction error generalizing bound with
  | ratio => exact valued
  | count => exact valued
  | advantage => simp [errorAt] at valued
  | add _ _ left right | mul _ _ left right =>
    simp only [errorAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at valued ⊢
    obtain ⟨_, first, _, second, rfl⟩ := valued
    exact ⟨_, left first, _, right second, rfl⟩
  | squareRoot _ inner =>
    simp only [errorAt, Option.map_eq_some_iff] at valued ⊢
    obtain ⟨_, value, rfl⟩ := valued
    exact ⟨_, inner value, rfl⟩

/-- Where the error of a goal has a value that names no advantage, that value bounds every player
within the budget. -/
theorem GoalStatement.bounds {model : Model v} {position : Fin scheme.goals.length}
    (holds : GoalStatement deployment model scheme position) {template : Template v}
    (named : property scheme.goals[position].property = some template) {pieces : template.Pieces}
    (prepared : template.prepare deployment scheme scheme.goals[position].construction =
      some pieces) {budget : Budget} {bound : ENNReal}
    (valued : errorAt scheme.naturals budget [] scheme.goals[position].error = some bound)
    (player : (template.game pieces model budget).Player)
    (within : (template.game pieces model budget).within budget player) :
    (template.game pieces model budget).advantage player ≤ bound := by
  obtain ⟨other, same, all⟩ := holds
  obtain rfl : template = other := Option.some.inj (named.symm.trans same)
  obtain ⟨game, played, -, bounded⟩ := all budget
  rw [Template.play, prepared, Option.map_some] at played
  obtain rfl := Option.some.inj played
  obtain ⟨_, -, -, value, here, below⟩ := bounded player within
  exact below.trans (le_of_eq (Option.some.inj (here.symm.trans (errorAt_of_nil valued _))))

/-! ## The types of the generated programs -/

/-- The calling convention of a scheme with no setup gives the types of its generated verifier and
of its relation, and the claim and the proof are data. -/
theorem CheckedScheme.GeneratedVerifier.types {verify : Resolved} {inputs : GameInputs}
    (programs : scheme.GeneratedVerifier v deployment verify inputs) :
    parametersAt verify scheme.naturals = [.bytes, inputs.claim, inputs.proof] ∧
      verify.signature.result.eval scheme.naturals [] [] = .tuple [] ∧
        GroundTy.isDataAll [inputs.claim, inputs.proof] = true ∧
          parametersAt scheme.relation scheme.naturals = [inputs.claim, inputs.witness] := by
  have empty : scheme.contextAt = [] := by
    simp [CheckedScheme.contextAt, CheckedScheme.context, programs.bare]
  have found := programs.convention
  unfold CheckedScheme.inputs at found
  obtain ⟨other, same, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (programs.generated.symm.trans same)
  split at found <;> try cases found
  rename_i given taken
  split at found <;> try cases found
  rename_i claim proof rest
  split at found <;> try cases found
  rename_i related witness takes
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true, GroundTy.isDataAll, Bool.and_true] at held
  rw [empty, List.length_nil, List.drop_zero] at rest
  refine ⟨by rw [taken, rest], GroundTy.eq_of_same _ _ held.1.1.1.1.1.2, ?_, ?_⟩
  · simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true]
    exact ⟨held.1.1.1.2.1, held.1.1.1.2.2.1⟩
  · have same := GroundTy.eq_of_same _ _ held.1.1.1.1.2
    rw [CheckedScheme.claimAt, empty] at same
    rw [takes, ← same]
    rfl

/-- The calling convention of a scheme with no setup gives the types of its generated prover. -/
theorem CheckedScheme.GeneratedProver.types {verify prove : Resolved} {inputs : GameInputs}
    (programs : scheme.GeneratedProver v deployment verify prove inputs) :
    parametersAt prove scheme.naturals = [.bytes, inputs.claim, inputs.witness] ∧
      prove.signature.result.eval scheme.naturals [] [] = inputs.proof := by
  have empty : scheme.contextAt = [] := by
    simp [CheckedScheme.contextAt, CheckedScheme.context, programs.bare]
  have found := programs.convention
  unfold CheckedScheme.proverInputs at found
  obtain ⟨types, -, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨other, same, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (programs.proving.symm.trans same)
  split at found <;> try cases found
  rename_i given taken
  split at found <;> try cases found
  rename_i claim witness rest
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true] at held
  rw [empty, List.length_nil, List.drop_zero] at rest
  rw [taken, rest, ← GroundTy.eq_of_same _ _ held.1.1.1.2, ← GroundTy.eq_of_same _ _ held.1.1.2,
    ← GroundTy.eq_of_same _ _ held.2]
  exact ⟨rfl, rfl⟩

/-! ## A goal that holds at a deployment -/

section Goal

variable {catalogue : Catalogue} {deployed : Instance} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness} {model : Model v}
  {b : Assembly v} {position : Fin scheme.goals.length} {bound : Budget → ENNReal}

/-- **What is asked of an instance holds at the assembly that the catalogue gives its deployment**,
where some deployment admits a scheme and makes the instance's verifier of it, and the verifier
takes as many naturals as the scheme has. -/
theorem _root_.Quod.Datum.Instance.RunsAt.of_admitted {catalogue : Catalogue}
    {v : Vocabulary} {a : Assembly v} {deployed : Instance} {scheme : CheckedScheme}
    {deployment : Deployment} {claim witness : GroundTy}
    (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (verifier : scheme.GeneratedVerifier v deployment deployed.verifier ⟨claim, .bytes, witness⟩)
    (admitted : scheme.admitted v deployment = true)
    (naturals : deployed.naturals = scheme.naturals)
    (counted : scheme.naturals.length = deployed.verifier.signature.naturals) :
    deployed.RunsAt catalogue claim a := by
  have carried := (Bool.and_eq_true_iff.mp formed).2
  have programs := (Bool.and_eq_true_iff.mp admitted).2
  simp only [verifier.generated, Option.any, CheckedScheme.programAdmitted, Bool.and_eq_true]
    at programs
  obtain ⟨checked, free⟩ := programs
  have alone := Catalogue.alone_of_carries meant carried
  have running := Catalogue.runsCode_of_checked meant checked alone counted
  obtain ⟨parameters, result, data, -⟩ := verifier.types
  simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true] at data
  refine ⟨formed, meant, ?_, ?_⟩ <;> rw [naturals]
  · exact ⟨running, alone, parameters, result⟩
  · refine a.model.total_of_stopFree _ _ claim .bytes checked
      (Catalogue.readsRightly_of_carries meant carried) free counted parameters ?_
      (Bool.and_eq_true_iff.mp running).2
    simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true]
    exact ⟨rfl, data.1, data.2⟩

/-- **Soundness is published of an instance where a scheme's goal of soundness holds** at a
deployment that makes the instance's verifier of the scheme and at the model that the catalogue
means by the instance's choices. The goal has no algorithm, the bound is the value of its error at
every budget, with no advantage of a solver, and is below one for a player that asks nothing, and
some claim has no witness. Neither the admission of the scheme nor the coverage of the goal is
asked. -/
theorem _root_.Quod.Datum.Instance.Sound.of_goal
    (runs : deployed.RunsAt catalogue claim b) (same : b.model = model)
    (verifier : scheme.GeneratedVerifier v deployment deployed.verifier ⟨claim, .bytes, witness⟩)
    (naturals : deployed.naturals = scheme.naturals)
    (computes : Computes model.interpretation scheme.relation scheme.naturals relation)
    (holds : GoalStatement deployment model scheme position)
    (named : scheme.goals[position].property = Property.soundness)
    (plain : scheme.goals[position].construction = none)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (unrelated : ∃ stated, ∀ known, ¬ relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Sound catalogue types claim witness relation bound where
  unrelated := unrelated
  below := below
  bounded := by
    subst same
    refine ⟨v, b, runs, scheme.relation, ?_, ?_⟩ <;> rw [naturals]
    · exact computes
    · intro budget player within
      have taken := soundness_prepared scheme verifier.generated verifier.bare verifier.convention
      rw [← plain] at taken
      exact holds.bounds
        (by rw [named]; simp [property, Property.completeness, Property.soundness]) taken
        (valued budget) player within

/-- **Completeness is published of an instance and a prover where a scheme's goal of completeness
holds** at a deployment that makes both of the scheme and at the model that the catalogue means by
the instance's choices. The prover asks nothing of an interaction and runs the code of the model. -/
theorem _root_.Quod.Datum.Instance.Complete.of_goal {prover : Resolved}
    (runs : deployed.RunsAt catalogue claim b) (same : b.model = model)
    (programs : scheme.GeneratedProver v deployment deployed.verifier prover
      ⟨claim, .bytes, witness⟩)
    (naturals : deployed.naturals = scheme.naturals) (alone : prover.alone = true)
    (running : model.runsCode false scheme.naturals prover = true)
    (computes : Computes model.interpretation scheme.relation scheme.naturals relation)
    (holds : GoalStatement deployment model scheme position)
    (named : scheme.goals[position].property = Property.completeness)
    (plain : scheme.goals[position].construction = none)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Complete catalogue prover types claim witness relation bound where
  related := related
  below := below
  bounded := by
    subst same
    refine ⟨v, b, runs, ?_, scheme.relation, ?_, ?_⟩ <;> rw [naturals]
    · exact ⟨running, alone, programs.types⟩
    · exact computes
    · intro budget player within
      have taken := completeness_prepared scheme programs.generated programs.proving programs.bare
        programs.offline programs.convention
      rw [← plain] at taken
      exact holds.bounds (by rw [named]; simp [property, Property.completeness]) taken
        (valued budget) player within

end Goal

/-! ## An instance of a scheme -/

/-- **What an instance and a scheme at an assembly and a deployment have in common**, at a relation.
With a goal of the scheme that is stated there it gives what is published of the instance
(`Publishes.sound`, `Publishes.complete`), and alone it says of no goal that it holds. -/
structure Publishes (a : Assembly v) (deployment : Deployment) (scheme : CheckedScheme)
    (catalogue : Catalogue) (deployed : Instance) {types : Carriers} {claim witness : GroundTy}
    (relation : Relates types claim witness) : Prop where
  /-- The instance is one that a statement can be about: it is in this language, its deployment is
  closed, the functions that it names answer all that its units declare, and it carries the
  verifier. -/
  formed : deployed.wellFormed catalogue = true
  /-- The catalogue means by the instance's choices the model that the scheme is stated at. -/
  meant : ∃ b : Assembly v, catalogue.assembly deployed.deployment.choices
    deployed.deployment.capacity = some ⟨v, b⟩ ∧ b.model = a.model
  /-- The scheme has no setup, the instance's verifier is the one that is generated from it, and
  that takes the bytes of a proof beside a claim of the relation's type. -/
  verifier : scheme.GeneratedVerifier v deployment deployed.verifier ⟨claim, .bytes, witness⟩
  /-- The instance runs at the scheme's naturals. -/
  naturals : deployed.naturals = scheme.naturals
  /-- The scheme's relation computes the published one. -/
  computes : Computes a.model.interpretation scheme.relation scheme.naturals relation

namespace Publishes

variable {catalogue : Catalogue} {deployed : Instance} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness} {request : ModelRequest}
  {position : Fin scheme.goals.length} {bound : Budget → ENNReal}

/-- What is asked of an instance holds at the assembly that the catalogue gives its deployment,
where a goal of the scheme is stated: a goal is stated of an admitted scheme, and its coverage says
that the verifier takes as many naturals as the scheme has. -/
theorem runsAt (tied : Publishes a deployment scheme catalogue deployed relation)
    (stated : a.statement deployment request scheme position) :
    ∃ b : Assembly v, b.model = a.model ∧ deployed.RunsAt catalogue claim b := by
  obtain ⟨b, meant, same⟩ := tied.meant
  obtain ⟨admitted, covered, -⟩ := Assembly.of_statement stated
  obtain ⟨template, pieces, found, prepared, running, -⟩ := a.model.covers_iff.mp covered
  obtain ⟨verify, generated, member⟩ := Template.verifier_of_prepared found prepared
  obtain rfl := Option.some.inj (tied.verifier.generated.symm.trans generated)
  have counted := List.all_eq_true.mp running _ member
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at counted
  exact ⟨b, same, .of_admitted tied.formed meant tied.verifier admitted tied.naturals counted.1.2⟩

/-- **Soundness is published of the instance** where the scheme's goal of soundness is stated at the
assembly, the bound is the value of its error at every budget, with no advantage of a solver, and is
below one for a player that asks nothing, and some claim has no witness. -/
theorem sound (tied : Publishes a deployment scheme catalogue deployed relation)
    (stated : a.statement deployment request scheme position)
    (named : scheme.goals[position].property = Property.soundness)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (unrelated : ∃ stated, ∀ known, ¬ relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Sound catalogue types claim witness relation bound := by
  obtain ⟨b, same, runsAt⟩ := tied.runsAt stated
  obtain ⟨-, covered, holds⟩ := Assembly.of_statement stated
  have template : property (vocabulary := v) scheme.goals[position].property =
      some soundness := by
    rw [named]
    simp [property, Property.completeness, Property.soundness]
  obtain ⟨other, pieces, found, prepared, -⟩ := a.model.covers_iff.mp covered
  obtain rfl := Option.some.inj (template.symm.trans found)
  have none : scheme.goals[position].construction = none := by
    simp only [soundness] at prepared
    split at prepared
    · cases prepared
    · exact Option.not_isSome_iff_eq_none.mp ‹_›
  exact .of_goal runsAt same tied.verifier tied.naturals tied.computes holds named none valued
    unrelated below

/-- **Completeness is published of the instance and the generated prover** where the scheme's goal
of completeness is stated at the assembly, the prover asks nothing of an interaction, the bound is
the value of the goal's error at every budget, with no advantage of a solver, and is below one for a
player that asks nothing, and some claim has a witness. -/
theorem complete (tied : Publishes a deployment scheme catalogue deployed relation)
    (stated : a.statement deployment request scheme position)
    (named : scheme.goals[position].property = Property.completeness) {prover : Resolved}
    (programs : scheme.GeneratedProver v deployment deployed.verifier prover
      ⟨claim, .bytes, witness⟩) (alone : prover.alone = true)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Complete catalogue prover types claim witness relation bound := by
  obtain ⟨b, same, runsAt⟩ := tied.runsAt stated
  obtain ⟨-, covered, holds⟩ := Assembly.of_statement stated
  have template : property (vocabulary := v) scheme.goals[position].property =
      some completeness := by
    rw [named]
    simp [property, Property.completeness]
  obtain ⟨other, pieces, found, prepared, running, -⟩ := a.model.covers_iff.mp covered
  obtain rfl := Option.some.inj (template.symm.trans found)
  obtain ⟨code, generated, member⟩ := completeness_prover_of_prepared prepared
  obtain rfl := Option.some.inj (programs.proving.symm.trans generated)
  have none : scheme.goals[position].construction = none := by
    simp only [completeness] at prepared
    split at prepared
    · cases prepared
    · exact Option.not_isSome_iff_eq_none.mp ‹_›
  exact .of_goal runsAt same programs tied.naturals alone (List.all_eq_true.mp running _ member)
    tied.computes holds named none valued related below

end Publishes

end

end Demonstrandum
