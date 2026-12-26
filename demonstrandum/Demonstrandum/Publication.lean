module

public import Demonstrandum.Bridge.Goal.Generated
public import Demonstrandum.Bridge.World.Safety
public import Demonstrandum.Statement.Published
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.World.Total

/-!
# From the statement of a goal to what is published of an instance

The statement of a goal is about a scheme at an assembly, and what is published is about an instance
at a catalogue. `Publishes` is what the two have to have in common: the catalogue means by the
instance's deployment the model that the scheme is stated at, the instance has the generated
verifier and the scheme's naturals, and the published relation is what the scheme's relation
computes.

Two things are asked of the verifier's code beside: that it runs alone, and that it reads no message
by a name that was not issued. Each is decided on the code. The rest of what is asked of an instance
follows from the goal. The admission of the scheme says that the verifier has no step that stops a
run, the coverage of the goal that it is checked code and that the model answers what it asks, and
the calling convention gives the types of its parameters. So every run of it ends with a verdict
(`Publishes.runs`).

`Publishes.sound` and `Publishes.complete` are for a scheme with no setup and a goal with no
reduction, whose error is a function of the budget alone (`GoalStatement.bounds`). A goal with a
reduction has the advantage of a solver in its error, which a published bound has no place for.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary} {a : Assembly v} {scheme : CheckedScheme} {deployments : Deployments}

/-! ## What the statement of a goal gives -/

/-- A goal that is stated at an assembly has an admitted scheme, and the assembly's model covers the
goal, which holds there. -/
theorem Assembly.of_statement {request : ModelRequest} {position : Fin scheme.goals.length}
    (stated : a.statement request scheme position) :
    scheme.admitted v a.deployments = true ∧
      a.model.covers a.deployments scheme position = true ∧
        GoalStatement a.deployments a.model scheme position := by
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

/-- A goal with no reduction bounds every player within a budget by the value of its error there. -/
theorem GoalStatement.bounds {model : Model v} {position : Fin scheme.goals.length}
    (holds : GoalStatement deployments model scheme position) {template : Template v}
    (named : property scheme.goals[position].property = some template)
    (plain : scheme.goals[position].reductions = []) {pieces : template.Pieces}
    (prepared : template.prepare deployments scheme scheme.goals[position].construction =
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
  obtain ⟨solved, built, -, value, here, below⟩ := bounded player within
  rw [plain] at built
  obtain rfl : [] = solved := by simpa using built
  exact below.trans (le_of_eq (Option.some.inj (here.symm.trans valued)))

/-! ## The types of the generated programs -/

/-- The calling convention of a scheme with no setup gives the types of its generated verifier, and
the claim and the proof are data. -/
theorem CheckedScheme.GeneratedVerifier.types {verify : Resolved} {inputs : GameInputs}
    (programs : scheme.GeneratedVerifier v deployments verify inputs) :
    parametersAt verify scheme.naturals = [.bytes, inputs.claim, inputs.proof] ∧
      verify.signature.result.eval scheme.naturals [] [] = .tuple [] ∧
        GroundTy.isDataAll [inputs.claim, inputs.proof] = true := by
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
  split at found <;> cases found
  rename_i held
  simp only [Bool.and_eq_true, GroundTy.isDataAll, Bool.and_true] at held
  rw [empty, List.length_nil, List.drop_zero] at rest
  refine ⟨by rw [taken, rest], GroundTy.eq_of_same _ _ held.1.1.1.1.1.2, ?_⟩
  simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true]
  exact ⟨held.1.1.1.2.1, held.1.1.1.2.2.1⟩

/-- The calling convention of a scheme with no setup gives the types of its generated prover. -/
theorem CheckedScheme.GeneratedProver.types {verify prove : Resolved} {inputs : GameInputs}
    (programs : scheme.GeneratedProver v deployments verify prove inputs) :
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

/-! ## An instance of a scheme -/

/-- **An instance publishes a scheme that is stated at an assembly**, at a relation. -/
structure Publishes (a : Assembly v) (scheme : CheckedScheme) (catalogue : Catalogue)
    (deployed : Instance) {types : Carriers} {claim witness : GroundTy}
    (relation : Relates types claim witness) : Prop where
  /-- The instance is one that a statement can be about. -/
  formed : deployed.wellFormed catalogue = true
  /-- The catalogue means by its deployment the model that the scheme is stated at. -/
  meant : ∃ b : Assembly v, catalogue.assembly deployed.deployment.choices
    deployed.deployment.capacity = some ⟨v, b⟩ ∧ b.model = a.model
  /-- The scheme has no setup, the instance's verifier is the one that is generated from it, and
  that takes the bytes of a proof beside a claim of the relation's type. -/
  verifier : scheme.GeneratedVerifier v a.deployments deployed.verifier ⟨claim, .bytes, witness⟩
  /-- The verifier asks nothing of an interaction. -/
  alone : deployed.verifier.alone = true
  /-- The verifier asks for an oracle message only by a name that was issued. -/
  rightly : Execution.readsRightly deployed.verifier = true
  /-- The instance runs at the scheme's naturals. -/
  naturals : deployed.naturals = scheme.naturals
  /-- The scheme's relation computes the published one. -/
  computes : Computes a.model.interpretation scheme.relation scheme.naturals relation

namespace Publishes

variable {catalogue : Catalogue} {deployed : Instance} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness} {request : ModelRequest}
  {position : Fin scheme.goals.length} {bound : Budget → ENNReal}

/-- **What a stated goal says of the verifier**: it is a program of the model, and every run of it
ends with a verdict. -/
theorem runs (tied : Publishes a scheme catalogue deployed relation)
    (stated : a.statement request scheme position) :
    a.model.IsProgram deployed.verifier scheme.naturals [.bytes, claim, .bytes] (.tuple []) ∧
      a.model.total deployed.verifier scheme.naturals claim .bytes := by
  obtain ⟨admitted, covered, -⟩ := Assembly.of_statement stated
  obtain ⟨parameters, result, data⟩ := tied.verifier.types
  obtain ⟨template, pieces, found, prepared, running, -⟩ := a.model.covers_iff.mp covered
  obtain ⟨verify, generated, member⟩ := Template.verifier_of_prepared found prepared
  obtain rfl := Option.some.inj (tied.verifier.generated.symm.trans generated)
  have runs : a.model.runsCode false scheme.naturals deployed.verifier = true :=
    List.all_eq_true.mp running _ member
  simp only [CheckedScheme.admitted, Bool.and_eq_true] at admitted
  have free := admitted.2
  rw [tied.verifier.generated] at free
  simp only [Option.any, CheckedScheme.programAdmitted, Bool.and_eq_true] at free
  have parts := runs
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at parts
  refine ⟨⟨runs, tied.alone, parameters, result⟩, a.model.total_of_stopFree _ _ claim .bytes parts.1.1
    tied.rightly free.2 parts.1.2 parameters ?_ parts.2⟩
  simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true] at data ⊢
  exact ⟨rfl, data.1, data.2⟩

/-- What is asked of an instance holds at the assembly that the catalogue gives its deployment,
where a goal of the scheme is stated. -/
theorem runsAt (tied : Publishes a scheme catalogue deployed relation)
    (stated : a.statement request scheme position) :
    ∃ b : Assembly v, b.model = a.model ∧ deployed.RunsAt catalogue claim b := by
  obtain ⟨b, meant, same⟩ := tied.meant
  obtain ⟨program, total⟩ := tied.runs stated
  exact ⟨b, same, tied.formed, meant, by rwa [same, tied.naturals],
    by rwa [same, tied.naturals]⟩

/-- **Soundness is published of the instance** where the scheme's goal of soundness is stated at the
assembly and has no reduction, and the bound is the value of its error at every budget. -/
theorem sound (tied : Publishes a scheme catalogue deployed relation)
    (stated : a.statement request scheme position)
    (named : scheme.goals[position].property = Property.soundness)
    (plain : scheme.goals[position].reductions = [])
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (unrelated : ∃ stated, ∀ known, ¬ relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Sound catalogue types claim witness relation bound where
  unrelated := unrelated
  below := below
  bounded := by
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
    refine ⟨v, b, runsAt, scheme.relation, ?_, ?_⟩ <;> rw [same, tied.naturals]
    · exact tied.computes
    · intro budget player within
      have taken := soundness_prepared scheme tied.verifier.generated tied.verifier.bare
        tied.verifier.convention
      rw [← none] at taken
      exact holds.bounds template plain taken (valued budget) player within

/-- **Completeness is published of the instance and the generated prover** where the scheme's goal of
completeness is stated at the assembly and has no reduction, the prover asks nothing of an
interaction, and the bound is the value of the goal's error at every budget. -/
theorem complete (tied : Publishes a scheme catalogue deployed relation)
    (stated : a.statement request scheme position)
    (named : scheme.goals[position].property = Property.completeness)
    (plain : scheme.goals[position].reductions = []) {prover : Resolved}
    (programs : scheme.GeneratedProver v a.deployments deployed.verifier prover
      ⟨claim, .bytes, witness⟩) (alone : prover.alone = true)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Complete catalogue prover types claim witness relation bound where
  related := related
  below := below
  bounded := by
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
    refine ⟨v, b, runsAt, ?_, scheme.relation, ?_, ?_⟩ <;> rw [same, tied.naturals]
    · exact ⟨List.all_eq_true.mp running _ member, alone, programs.types⟩
    · exact tied.computes
    · intro budget player within
      have taken := completeness_prepared scheme programs.generated programs.proving programs.bare
        programs.offline programs.convention
      rw [← none] at taken
      exact holds.bounds template plain taken (valued budget) player within

end Publishes

end

end Demonstrandum
