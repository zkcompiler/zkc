module

public import Demonstrandum.Bridge.World.Safety
public import Demonstrandum.Statement.Published
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Statement.Published.Bounds

/-!
# From the statement of a goal to what is published of an instance

The statement of a goal is about a scheme at an assembly, and what is published is about an instance
at a catalogue. `Publishes` is what the two have to have in common: the catalogue means by the
instance's deployment the model that the scheme is stated at, the instance has the generated
verifier and the scheme's naturals, and the proposition of the published statement is what the
scheme's relation computes. Everything else that is asked of an instance follows from the goal: the
admission of the scheme says that the verifier is checked and cannot stop, and the coverage of the
goal that the model answers what it asks.

`Publishes.sound` and `Publishes.complete` are for a scheme with no setup and a goal with no
reduction, whose error is then a function of the budget alone.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary} {a : Assembly v} {scheme : CheckedScheme}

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

/-- What the calling convention of a scheme with no setup says of its generated verifier. -/
theorem CheckedScheme.verifier_of_inputs {deployments : Deployments} {verify : Resolved}
    {inputs : GameInputs} (bare : scheme.setupStage = none)
    (generated : scheme.verifier v deployments = some verify)
    (found : scheme.inputs v deployments = some inputs) :
    parametersAt verify scheme.naturals = [.bytes, inputs.claim, inputs.proof] ∧
      verify.signature.result.eval scheme.naturals [] [] = .tuple [] ∧
        GroundTy.isDataAll [inputs.claim, inputs.proof] = true := by
  have empty : scheme.contextAt = [] := by
    simp [CheckedScheme.contextAt, CheckedScheme.context, bare]
  unfold CheckedScheme.inputs at found
  obtain ⟨other, same, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (generated.symm.trans same)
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

/-- What the calling convention of the prover of a scheme with no setup says of the generated
prover. -/
theorem CheckedScheme.prover_of_inputs {deployments : Deployments} {prove : Resolved}
    {inputs : GameInputs} (bare : scheme.setupStage = none)
    (generated : scheme.prover v deployments = some prove)
    (found : scheme.proverInputs v deployments = some inputs) :
    parametersAt prove scheme.naturals = [.bytes, inputs.claim, inputs.witness] ∧
      prove.signature.result.eval scheme.naturals [] [] = inputs.proof := by
  have empty : scheme.contextAt = [] := by
    simp [CheckedScheme.contextAt, CheckedScheme.context, bare]
  unfold CheckedScheme.proverInputs at found
  obtain ⟨types, -, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨other, same, found⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj (generated.symm.trans same)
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
  /-- Its verifier is the one that is generated from the scheme, and its naturals are the
  scheme's. -/
  verifier : scheme.verifier v a.deployments = some deployed.verifier
  naturals : deployed.naturals = scheme.naturals
  rightly : Execution.readsRightly deployed.verifier = true
  /-- The scheme has no setup, its verifier takes the bytes of a proof, and the claim and the
  witness are of the types of the relation. -/
  bare : scheme.setupStage = none
  inputs : scheme.inputs v a.deployments = some ⟨claim, .bytes, witness⟩
  /-- The scheme's relation computes the relation. -/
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
  obtain ⟨parameters, result, data⟩ :=
    CheckedScheme.verifier_of_inputs tied.bare tied.verifier tied.inputs
  obtain ⟨template, pieces, found, prepared, running, -⟩ := a.model.covers_iff.mp covered
  obtain ⟨verify, generated, member⟩ := Template.verifier_of_prepared found prepared
  obtain rfl := Option.some.inj (tied.verifier.symm.trans generated)
  have runs : a.model.runsCode false scheme.naturals deployed.verifier = true :=
    List.all_eq_true.mp running _ member
  simp only [CheckedScheme.admitted, Bool.and_eq_true] at admitted
  have free := admitted.2
  rw [tied.verifier] at free
  simp only [Option.any, CheckedScheme.programAdmitted, Bool.and_eq_true] at free
  have parts := runs
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at parts
  refine ⟨⟨runs, parameters, result⟩, a.model.total_of_stopFree _ _ claim .bytes parts.1.1
    tied.rightly free.2 parts.1.2 parameters ?_ parts.2⟩
  simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true] at data ⊢
  exact ⟨rfl, data.1, data.2⟩

/-- **Soundness is published of the instance** where the scheme's goal of soundness is stated at the
assembly, has no reduction, and its error has the value of the bound at every budget. -/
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
    obtain ⟨b, meant, same⟩ := tied.meant
    obtain ⟨program, total⟩ := tied.runs stated
    obtain ⟨-, covered, holds⟩ := Assembly.of_statement stated
    have template : property (vocabulary := v) scheme.goals[position].property = some soundness := by
      rw [named]
      simp [property, Property.completeness, Property.soundness]
    obtain ⟨other, pieces, found, prepared, -⟩ := a.model.covers_iff.mp covered
    obtain rfl := Option.some.inj (template.symm.trans found)
    have none : scheme.goals[position].construction = none := by
      simp only [soundness] at prepared
      split at prepared
      · cases prepared
      · exact Option.not_isSome_iff_eq_none.mp ‹_›
    refine ⟨v, b, ⟨tied.formed, meant, ?_, ?_⟩, scheme.relation, ?_, ?_⟩ <;>
      rw [same, tied.naturals]
    · exact program
    · exact total
    · exact tied.computes
    · intro budget player within
      have taken := soundness_prepared scheme tied.verifier tied.bare tied.inputs
      rw [← none] at taken
      exact holds.bounds template plain taken (valued budget) player within

/-- **Completeness is published of the instance and the generated prover** where the scheme's goal of
completeness is stated at the assembly, has no reduction, and its error has the value of the bound at
every budget. -/
theorem complete (tied : Publishes a scheme catalogue deployed relation)
    (stated : a.statement request scheme position)
    (named : scheme.goals[position].property = Property.completeness)
    (plain : scheme.goals[position].reductions = [])
    (offline : scheme.deployment.coins ≠ .channel) {prover : Resolved}
    (proves : scheme.prover v a.deployments = some prover)
    (valued : ∀ budget, errorAt scheme.naturals budget [] scheme.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (below : bound (fun _ => 0) < 1) :
    deployed.Complete catalogue prover types claim witness relation bound where
  related := related
  below := below
  bounded := by
    obtain ⟨b, meant, same⟩ := tied.meant
    obtain ⟨program, total⟩ := tied.runs stated
    obtain ⟨-, covered, holds⟩ := Assembly.of_statement stated
    have template : property (vocabulary := v) scheme.goals[position].property =
        some completeness := by
      rw [named]
      simp [property, Property.completeness]
    obtain ⟨other, pieces, found, prepared, running, -⟩ := a.model.covers_iff.mp covered
    obtain rfl := Option.some.inj (template.symm.trans found)
    obtain ⟨code, generated, member⟩ := completeness_prover_of_prepared prepared
    obtain rfl := Option.some.inj (proves.symm.trans generated)
    have runs : a.model.runsCode false scheme.naturals prover = true :=
      List.all_eq_true.mp running _ member
    have none : scheme.goals[position].construction = none ∧
        ∃ inputs, scheme.proverInputs v a.deployments = some inputs := by
      simp only [completeness] at prepared
      split at prepared
      · cases prepared
      · obtain ⟨inputs, given, -⟩ := Option.bind_eq_some_iff.mp prepared
        exact ⟨Option.not_isSome_iff_eq_none.mp ‹_›, inputs, given⟩
    obtain ⟨none, inputs, convention⟩ := none
    obtain rfl := Option.some.inj
      (tied.inputs.symm.trans (CheckedScheme.proverInputs_valued convention).1)
    refine ⟨v, b, ⟨tied.formed, meant, ?_, ?_⟩, ?_, scheme.relation, ?_, ?_⟩ <;>
      rw [same, tied.naturals]
    · exact program
    · exact total
    · exact ⟨runs, CheckedScheme.prover_of_inputs tied.bare proves convention⟩
    · exact tied.computes
    · intro budget player within
      have taken := completeness_prepared scheme tied.verifier proves tied.bare offline convention
      rw [← none] at taken
      exact holds.bounds template plain taken (valued budget) player within

end Publishes

end

end Demonstrandum
