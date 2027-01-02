module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemes.Record.Law.OfSpoken
public import QuodSchemes.Record.OverLine.Soundness

/-!
# Completeness of a record over the line and one unit

At a claim and a witness that the relation of such a record relates (`OverUnit`), the run of the
speaking roles of its protocol ends, with no chance to fail, at a packet whose wire the decision
accepts. From that the record's goal of completeness is published of its instance
(`Completeness.complete`, `Completeness.published`), where the error of the goal is zero.

What the speaking roles of a protocol pass is proved at witnesses without lengths (`Law.Spoken`),
and a record finds it passed at a typed witness (`Law.Spoken.at_record`).
-/

/-! ## What a record asks of the speaking roles of its protocol -/

namespace Demonstrandum.Source.Law

open Quod.Datum Demonstrandum.Unsized QuodSchemes.OverLine OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} [∀ type, SampleableType (CoinOf I type)]

/-- **What speaking roles pass, a record finds passed**, at a witness that is written without its
lengths: a record draws their samples and runs them at the addresses of a run of its own, and they
pass whatever values their samples have and at every list of addresses. -/
theorem Spoken.at_record {answers : QueryImpl (Asks I) Id} {described : ResolvedDescription}
    {supported : Supported v described} {sizes : List Nat} {claimType outputType witness : GroundTy}
    {shape : Shape} {others : List Shape} {resultTypes : List GroundTy}
    {stated : El I.carrier claimType} {known : El I.carrier witness} {one : shape.Value I.carrier}
    {holds : El I.carrier outputType → Shape.Values I.carrier others → Prop}
    (spoken : Spoken answers ⟨described, supported⟩ sizes (shapes := [shape]) [witness] resultTypes
      stated (one, ()) holds)
    (same : encode I.carrier witness known = shape.write witness one) :
    SpokenAt I described supported sizes claimType witness stated known := by
  refine ⟨answers, ?_⟩
  rw [same]
  exact (spoken.passes (drawing I) _ (List.length_range ..)).mono
    (fun _ _ _ _ passed => ⟨_, passed.1⟩) le_rfl

end

end Demonstrandum.Source.Law

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary OracleSpec
  OracleComp

@[expose] public section

section Stage

variable {v : Vocabulary} {I : Interpretation v} {code : Resolved} {sizes : List Nat}
  {described : ResolvedDescription} {claim witness : GroundTy}
  [∀ type, SampleableType (CoinOf I type)]

/-- **The author's part of a stage for completeness**, from the relation that its code computes
and what its speaking roles owe where the relation holds. -/
theorem stageSpoken {types : Carriers} {published : Relates types claim witness}
    (shown : Computes I code sizes published) {relation : Relates I.carrier claim witness}
    (computes : ∀ stated known, relates I code sizes
      [encode I.carrier claim stated, encode I.carrier witness known] ↔ relation stated known)
    (spoken : ∀ (supported : Supported v described) stated known, relation stated known →
      SpokenAt I described supported sizes claim witness stated known) :
    StageSpoken I code sizes described published :=
  ⟨shown, fun supported stated known related =>
    spoken supported stated known ((computes stated known).mp related)⟩

end Stage

/-! ## A record -/

/-- **What is given for the completeness of a record over the line and one unit**: the speaking
roles of its protocol pass what its relation relates. -/
structure Completeness (text : Scheme) (width : Nat) (unit : UnitAt) (sizes : List Nat)
    {claim witness : GroundTy} (relation : Relates unit.carrier claim witness)
    extends OverUnit text width unit sizes relation where
  /-- The decision asks nothing. -/
  silent : text.decision.signature.interface.keys = []
  spoken : ∀ {capacity : Nat} {line : Key} {takes : unit.Takes}
    (together : PlacedUnit.Together [] (units width capacity line unit takes))
    [∀ type, SampleableType (CoinOf (meant together) type)]
    (supported : Supported _ described)
    (stated : El (meant together).carrier claim) (known : El (meant together).carrier witness),
    relationAt together relation stated known →
      SpokenAt (meant together) described supported sizes claim witness stated known
  /-- Some claim has a witness. -/
  related : ∃ stated known, relation stated known

namespace Completeness

variable {text : Scheme} {width : Nat} {unit : UnitAt} {sizes : List Nat} {claim witness : GroundTy}
  {relation : Relates unit.carrier claim witness}
  (given : Completeness text width unit sizes relation)
include given

/-- **The argument for completeness that the games read**, at whatever the catalogue means by the
choices of the record. -/
theorem honest {whole : Instance} {prover : Resolved}
    (made : text.made sizes catalogue provers = some (whole, prover))
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity sizes) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Honest text sizes a.model relation := by
  obtain ⟨wide, takes, plain, transport, use, all, carries, slot, named, numbers⟩ :=
    of_overUnit given.over
  refine Honest.of_stage_placed made given.last
    (placed_units width _ unit takes all carries slot wide named numbers) given.silent ?_ means
  rw [plain]
  intro together samplers
  exact stageSpoken (computes_of_same (carrier_meant together) (given.computes together))
    (given.computes together) (given.spoken together)

omit given in
/-- A goal that allows no error has none at every budget. -/
theorem free (position : Fin text.goals.length)
    (zero : text.goals[position].error = .ratio (.literal 0) (.literal 1)) (budget : Budget) :
    errorAt sizes budget [] text.goals[position].error = some 0 := by
  rw [zero]
  simp [errorAt, ratioTerms, NatExpr.eval?]

variable (made : (text.made sizes catalogue provers).isSome = true)
  (position : Fin text.goals.length)
  (goal : (lineProves text &&
    plainGoal (text.goals[position]'position.isLt) Property.completeness) = true)
  (zero : (text.goals[position]'position.isLt).error = .ratio (.literal 0) (.literal 1))
include goal zero

/-- **Completeness of the instance of the record**, in a reader's words: the verifier accepts what
the record's prover gives of a claim and a witness that the author's relation relates. -/
theorem complete :
    ((text.made sizes catalogue provers).get made).1.Complete catalogue
      ((text.made sizes catalogue provers).get made).2 unit.carrier claim witness relation
      fun _ => 0 :=
  complete_of_record catalogue_line rfl position
    (by rw [Bool.and_assoc, overLine_of_overUnit given.over, Bool.true_and]; exact goal)
    (Option.some_get made).symm given.takes
    (fun means => given.honest (Option.some_get made).symm means) (free position zero) given.related
    zero_lt_one

/-- **The goal of completeness of the record is published** of its instance and its prover. -/
theorem published :
    GoalPublished catalogue ((text.made sizes catalogue provers).get made).1
      ((text.made sizes catalogue provers).get made).2 text.relation text.goals[position] :=
  published_complete catalogue_line rfl position
    (by rw [Bool.and_assoc, overLine_of_overUnit given.over, Bool.true_and]; exact goal)
    (Option.some_get made).symm given.takes
    (fun means => given.honest (Option.some_get made).symm means) (free position zero) given.related
    zero_lt_one

end Completeness

end

end QuodSchemes.OverLine
