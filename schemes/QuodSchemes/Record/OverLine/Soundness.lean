module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemes.Record.Law.OfExport
public import QuodSchemes.Record.OverLine.Units

/-!
# A record over the line and one unit

`OverUnit` is a record whose deployment uses the transport of the line and one unit at numbers, and
nothing else, with its relation between typed values. From it and evidence of the record's protocol
wherever the algebra of the unit is (`Law.Evidence`) follows what is published for soundness
(`Soundness.sound`, `Soundness.published`).

A record that commits to messages is outside, so its decision asks nothing over a line, and so is
one with a stage that generates keys.
-/

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary OracleSpec
  OracleComp
open scoped NNRat

@[expose] public section

/-! ## The stage of a record -/

section Stage

variable {v : Vocabulary} {I : Interpretation v} {code : Resolved} {sizes : List Nat}

/-- Code that means a truth value relates values where that value is true, or one that is the
same. -/
theorem relates_of_means {values : List (Val I.carrier)} {computed truth : Bool}
    (means : Demonstrandum.meaning I code sizes values = pure (encode I.carrier .bool computed))
    (same : computed = truth) : relates I code sizes values ↔ truth = true := by
  rw [relates, means, OracleComp.pure_inj, same]
  exact Val.bool.injEq _ _ ▸ Iff.rfl

variable {described : ResolvedDescription} {claim witness output : GroundTy} {largest : ENNReal}

/-- Code computes a relation of types that are those of the interpretation where it computes the
relation between values of these. -/
theorem computes_of_same {types : Carriers} (same : types = I.carrier)
    {relation : Relates types claim witness}
    (computes : ∀ stated known, relates I code sizes
      [encode I.carrier claim stated, encode I.carrier witness known] ↔
        relation (cast (congrArg (El · claim) same.symm) stated)
          (cast (congrArg (El · witness) same.symm) known)) :
    Computes I code sizes relation := by
  subst same
  exact ⟨AgreeOn.refl _ _, AgreeOn.refl _ _, computes⟩

variable [∀ type, SampleableType (CoinOf I type)] {answers : QueryImpl (Asks I) Id}

/-- **The author's part of a stage**, from the relation that its code computes and evidence of its
protocol for the claims that have a witness. -/
theorem stageSound {types : Carriers} {published : Relates types claim witness}
    (shown : Computes I code sizes published) {relation : Relates I.carrier claim witness}
    (computes : ∀ stated known, relates I code sizes
      [encode I.carrier claim stated, encode I.carrier witness known] ↔ relation stated known)
    (evidence : ∀ supported : Supported v described,
      Law.Evidence answers ⟨described, supported⟩ sizes claim output
        (fun stated => ∃ known, relation stated known) (fun _ => True) largest) :
    StageSound I code sizes described published largest :=
  ⟨shown, answers, fun stated => ∃ known, relation stated known, Unit,
    Round.reads I claim fun stated => ∃ known, relation stated known,
    fun stated => exists_congr fun known => (computes stated known).symm,
    fun stated _ known => known stated (decode_encode _ _ stated),
    fun supported => ⟨(evidence supported).proof.changeOutput (fun _ _ _ known => known)
      fun _ _ _ _ _ _ _ _ _ _ => trivial, (evidence supported).within⟩⟩

end Stage

/-! ## A record -/

/-- **Whether a record is over the line and one unit**: its transport is the line's at a slot of
some bytes, it commits to nothing, and its one use beside is of the unit, at the numbers, which the
unit takes. -/
def overUnit (text : Scheme) (width : Nat) (unit : UnitAt) : Bool :=
  decide (width ≠ 0) && decide unit.Takes &&
    match text.choices.carrier, text.choices.commitments, text.choices.uses with
    | .line _ transport, [], [use] =>
      decide (transport.unit = Transport.record.name) && decide (transport.arguments = [width]) &&
        (decide (use.unit = unit.name) && decide (use.arguments = unit.arguments))
    | _, _, _ => false

/-- What a program that decides `overUnit` tells of the uses. -/
theorem of_overUnit {text : Scheme} {width : Nat} {unit : UnitAt}
    (over : overUnit text width unit = true) :
    width ≠ 0 ∧ unit.Takes ∧ text.choices.kinds = [] ∧
      ∃ transport use, text.choices.all = [transport, use] ∧
        transport.unit = Transport.record.name ∧ transport.arguments = [width] ∧
        use.unit = unit.name ∧ use.arguments = unit.arguments := by
  unfold overUnit at over
  split at over
  · next purpose transport use carrier plain uses =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at over
    obtain ⟨⟨wide, takes⟩, ⟨carries, slot⟩, named, given⟩ := over
    exact ⟨wide, takes, by simp [DeploymentChoices.kinds, plain], transport, use,
      by simp [DeploymentChoices.all, DeploymentChoices.parts, carrier, plain, uses,
        Carrier.transport?], carries, slot, named, given⟩
  · simp at over

/-- Such a record is over the line alone: the unit counts no class of queries. -/
theorem overLine_of_overUnit {text : Scheme} {width : Nat} {unit : UnitAt}
    (over : overUnit text width unit = true) : overLine catalogue text.choices = true := by
  unfold overUnit at over
  split at over
  · next purpose transport use carrier plain uses =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at over
    obtain ⟨-, ⟨carries, -⟩, named, -⟩ := over
    rw [overLine, carrier, plain, uses, List.all_cons, countsNothing, named, unit.silent]
    simp only [Carrier.transport?, Option.map_some, carries]
    rfl
  · simp at over

/-- The types of a claim and of a witness of code, as terms in the sizes. -/
theorem parametersAt_tidy (code : Resolved) (sizes : List Nat) :
    parametersAt code sizes = Ty.tidyAll sizes [] [] code.signature.parameters := by
  rw [parametersAt, ← Ty.evalAll_eq_map, ← Ty.tidyAll_eq]

/-- **A record over the line and one unit**, at sizes: its transport is the line's at a slot of some
bytes and its one use beside is of the unit at its numbers, it has one protocol, and where the two
are placed (`units`) its relation computes a relation between typed values. -/
structure OverUnit (text : Scheme) (width : Nat) (unit : UnitAt) (sizes : List Nat)
    {claim witness : GroundTy} (relation : Relates unit.carrier claim witness) where
  over : overUnit text width unit = true
  takes : parametersAt text.relation sizes = [claim, witness]
  /-- The protocol of the record. -/
  described : ResolvedDescription
  last : text.stages = [described]
  computes : ∀ {capacity : Nat} {line : Key} {takes : unit.Takes}
    (together : PlacedUnit.Together [] (units width capacity line unit takes))
    (stated : El (meant together).carrier claim) (known : El (meant together).carrier witness),
    relates (meant together) text.relation sizes
      [encode _ claim stated, encode _ witness known] ↔ relationAt together relation stated known

/-- **What is given for the soundness of a record over the line and one unit**: its protocol has
evidence for the claims that have a witness, with at most a chance at each coin. -/
structure Soundness (text : Scheme) (width : Nat) (unit : UnitAt) (sizes : List Nat)
    {claim witness : GroundTy} (relation : Relates unit.carrier claim witness) (most : ℚ≥0)
    extends OverUnit text width unit sizes relation where
  /-- The type of what the protocol gives. -/
  output : GroundTy
  proof : ∀ {capacity : Nat} {line : Key} {takes : unit.Takes}
    (together : PlacedUnit.Together [] (units width capacity line unit takes))
    [∀ type, SampleableType (CoinOf (meant together) type)]
    (supported : Supported _ described),
    Law.Evidence (noAnswers together) ⟨described, supported⟩ sizes claim output
      (fun stated => ∃ known, relationAt together relation stated known) (fun _ => True)
      (chance most)
  /-- Some claim has no witness. -/
  unrelated : ∃ stated, ∀ known, ¬ relation stated known

namespace Soundness

variable {text : Scheme} {width : Nat} {unit : UnitAt} {sizes : List Nat} {claim witness : GroundTy}
  {relation : Relates unit.carrier claim witness} {most : ℚ≥0}
  (given : Soundness text width unit sizes relation most)
include given

/-- **The argument for soundness that the games read**, at whatever the catalogue means by the
choices of the record. -/
noncomputable def argues {whole : Instance} {prover : Resolved}
    (made : text.made sizes catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity sizes) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Argues text sizes a.model relation (chance most) :=
  Classical.choice (by
    obtain ⟨wide, takes, plain, transport, use, all, carries, slot, named, numbers⟩ :=
      of_overUnit given.over
    refine ⟨Argues.of_stage_placed made given.last
      (placed_units width _ unit takes all carries slot wide named numbers) ?_ means⟩
    rw [plain]
    intro together samplers
    exact stageSound (computes_of_same (carrier_meant together) (given.computes together))
      (given.computes together) (given.proof together))

variable (made : (text.made sizes catalogue provers).isSome = true)
  (position : Fin text.goals.length)
  (goal : plainGoal (text.goals[position]'position.isLt) Property.soundness = true)
  (covered : covers text sizes most (text.goals[position]'position.isLt).error = true)
include goal covered

/-- **Soundness of the instance of the record**, in a reader's words: the relation is an author's,
and the bound is what the error of the goal says. -/
theorem sound {bound : Budget → ENNReal}
    (shown : ∀ budget, valueOf sizes budget text.goals[position].error = bound budget) :
    ((text.made sizes catalogue provers).get made).1.Sound catalogue
      unit.carrier claim witness relation bound :=
  have ⟨valued, enough, small⟩ := of_covers covered
  sound_of_record catalogue_line position
    (Bool.and_eq_true_iff.mpr ⟨overLine_of_overUnit given.over, goal⟩)
    (Option.some_get made).symm given.takes
    (fun means => given.argues (Option.some_get made).symm means)
    (fun budget => (valued budget).trans (congrArg some (shown budget)))
    (fun budget => (enough budget).trans_eq (shown budget)) given.unrelated
    ((shown _).symm.trans_lt small)

/-- **The goal of soundness of the record is published** of its instance. -/
theorem published (other : Resolved) :
    GoalPublished catalogue ((text.made sizes catalogue provers).get made).1 other text.relation
      text.goals[position] :=
  have ⟨valued, enough, small⟩ := of_covers covered
  published_sound catalogue_line position
    (Bool.and_eq_true_iff.mpr ⟨overLine_of_overUnit given.over, goal⟩)
    (Option.some_get made).symm given.takes
    (fun means => given.argues (Option.some_get made).symm means) valued enough
    given.unrelated small other

end Soundness

end

end QuodSchemes.OverLine
