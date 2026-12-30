module

public import Demonstrandum.Source.Unsized.Relations
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Arithmetic.Unsized
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Catalogue.Placed
public import QuodLibrary.Provers
public import QuodSchemes.Record.Law.OfExport
public import QuodSchemes.Record.OverLine.Error

/-!
# A record over the line and one field

A record whose deployment uses the transport of the line and the arithmetic of one field, and
nothing else, means an interpretation where the elements of the field are the residues of its
modulus. That is said here once, for every slot, capacity and modulus (`units`), so a scheme writes
nothing of it. `OverField` is such a record with its relation between typed values. From it and
evidence of the record's protocol wherever the arithmetic is (`Law.Evidence`) follows what is
published for soundness (`Soundness.sound`, `Soundness.published`).

A record that commits to messages is outside, so its decision asks nothing over a line, and so is
one with a stage that generates keys.
-/

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary OracleSpec
  OracleComp
open QuodLibrary.Arithmetic hiding meaning
open scoped NNRat

@[expose] public section

/-! ## The units -/

section Units

variable (width capacity : Nat) (line : Key) (modulus bytes : Nat) [NeZero modulus]
  (room : modulus ≤ 256 ^ bytes)

/-- The transport of the line at a slot, and the arithmetic of the residues of a modulus. -/
noncomputable abbrev units : List PlacedUnit :=
  [Transport.placed width capacity line,
    Arithmetic.placed (ZMod modulus) (Arithmetic.inverses modulus)
      (Arithmetic.residuesIn modulus bytes room)]

/-- **What two uses place**, one of the transport and one of the arithmetic. -/
theorem placed_units {uses : List UnitUse} {transport field : UnitUse}
    (all : uses = [transport, field]) (carries : transport.unit = Transport.record.name)
    (slot : transport.arguments = [width]) (wide : width ≠ 0)
    (computes : field.unit = Arithmetic.record.name) (given : field.arguments = [modulus, bytes]) :
    uses.mapM (catalogue.place capacity) =
      some (units width capacity transport.key modulus bytes room) := by
  rw [all]
  exact List.mapM_eq_some_iff_forall₂.mpr (.cons (place_line carries slot wide)
    (.cons (place_arithmetic computes given ⟨Nat.pos_of_neZero modulus, room⟩) .nil))

instance : Declared (PlacedUnit.vocabulary [] (units width capacity line modulus bytes room)) where
  holds := rfl

variable {width capacity line modulus bytes room}
  (together : PlacedUnit.Together [] (units width capacity line modulus bytes room))

/-- What the units mean, placed together. -/
noncomputable abbrev meant :
    Interpretation (PlacedUnit.vocabulary [] (units width capacity line modulus bytes room)) :=
  (PlacedUnit.library together).interpretation

noncomputable instance [Fact modulus.Prime] : Field (Element (meant together)) :=
  inferInstanceAs (Field (ZMod modulus))

instance : Finite (Element (meant together)) := inferInstanceAs (Finite (ZMod modulus))

instance [Fact modulus.Prime] : OfRing (meant together) :=
  .of_laws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

/-- The size of the field there is the modulus. -/
theorem card : Nat.card (Element (meant together)) = modulus := Nat.card_zmod modulus

/-- A number of elements over the size of the field, as a rational. -/
theorem share (count : Nat) : (count : ENNReal) / (Nat.card (Element (meant together)) : ENNReal) =
    chance (count / modulus) := by
  rw [card, chance_ratio count (NeZero.ne modulus)]

/-- The vocabulary there has no kind of oracle message, so nothing is asked. -/
def noAnswers : QueryImpl (Asks (meant together)) Id := ⟨fun _ => ()⟩

end Units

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
  [∀ type, SampleableType (CoinOf I type)] {answers : QueryImpl (Asks I) Id}

/-- **The author's part of a stage**, from the relation that its code computes and evidence of its
protocol for the claims that have a witness. -/
theorem stageSound {relation : Relates I.carrier claim witness}
    (computes : ∀ stated known, relates I code sizes
      [encode I.carrier claim stated, encode I.carrier witness known] ↔ relation stated known)
    (evidence : ∀ supported : Supported v described,
      Law.Evidence answers ⟨described, supported⟩ sizes claim output
        (fun stated => ∃ known, relation stated known) (fun _ => True) largest) :
    StageSound I code sizes described relation largest :=
  ⟨⟨AgreeOn.refl _ _, AgreeOn.refl _ _, computes⟩, answers,
    fun stated => ∃ known, relation stated known, Unit,
    Round.reads I claim fun stated => ∃ known, relation stated known,
    fun stated => exists_congr fun known => (computes stated known).symm,
    fun stated _ known => known stated (decode_encode _ _ stated),
    fun supported => ⟨(evidence supported).proof.changeOutput (fun _ _ _ known => known)
      fun _ _ _ _ _ _ _ _ _ _ => trivial, (evidence supported).within⟩⟩

end Stage

/-! ## A record -/

/-- **Whether a record is over the line and one field**: its transport is the line's at a slot of
some bytes, it commits to nothing, and its one use beside is the arithmetic at a modulus and the
bytes of an element, in which every residue is written. -/
def overField (text : Scheme) (width modulus bytes : Nat) : Bool :=
  decide (width ≠ 0) && decide (modulus ≤ 256 ^ bytes) &&
    match text.choices.carrier, text.choices.commitments, text.choices.uses with
    | .line _ transport, [], [field] =>
      decide (transport.unit = Transport.record.name) && decide (transport.arguments = [width]) &&
        (decide (field.unit = Arithmetic.record.name) &&
          decide (field.arguments = [modulus, bytes]))
    | _, _, _ => false

/-- What a program that decides `overField` tells of the uses. -/
theorem of_overField {text : Scheme} {width modulus bytes : Nat}
    (over : overField text width modulus bytes = true) :
    width ≠ 0 ∧ modulus ≤ 256 ^ bytes ∧ text.choices.kinds = [] ∧
      ∃ transport field, text.choices.all = [transport, field] ∧
        transport.unit = Transport.record.name ∧ transport.arguments = [width] ∧
        field.unit = Arithmetic.record.name ∧ field.arguments = [modulus, bytes] := by
  unfold overField at over
  split at over
  · next purpose transport field carrier plain uses =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at over
    obtain ⟨⟨wide, room⟩, ⟨carries, slot⟩, computes, given⟩ := over
    exact ⟨wide, room, by simp [DeploymentChoices.kinds, plain], transport, field,
      by simp [DeploymentChoices.all, DeploymentChoices.parts, carrier, plain, uses,
        Carrier.transport?], carries, slot, computes, given⟩
  · simp at over

/-- Such a record is over the line alone: the arithmetic counts no class of queries. -/
theorem overLine_of_overField {text : Scheme} {width modulus bytes : Nat}
    (over : overField text width modulus bytes = true) :
    overLine catalogue text.choices = true := by
  unfold overField at over
  split at over
  · next purpose transport field carrier plain uses =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at over
    obtain ⟨-, ⟨carries, -⟩, computes, -⟩ := over
    rw [overLine, carrier, plain, uses, List.all_cons, countsNothing, computes]
    simp only [Carrier.transport?, Option.map_some, carries]
    rfl
  · simp at over

/-- The types of a claim and of a witness of code, as terms in the sizes. -/
theorem parametersAt_tidy (code : Resolved) (sizes : List Nat) :
    parametersAt code sizes = Ty.tidyAll sizes [] [] code.signature.parameters := by
  rw [parametersAt, ← Ty.evalAll_eq_map, ← Ty.tidyAll_eq]

/-- **A record over the line and one field**, at sizes: its transport is the line's at a slot of
some bytes and its field the residues of a prime, it has one protocol, and at the units that these
are (`units`) its relation computes a relation between typed values. -/
structure OverField (text : Scheme) (width modulus bytes : Nat) [Fact modulus.Prime]
    (sizes : List Nat) {claim witness : GroundTy}
    (relation : Relates (Arithmetic.carrier (ZMod modulus)) claim witness) where
  over : overField text width modulus bytes = true
  takes : parametersAt text.relation sizes = [claim, witness]
  /-- The protocol of the record. -/
  described : ResolvedDescription
  last : text.stages = [described]
  computes : ∀ {capacity : Nat} {line : Key} {room : modulus ≤ 256 ^ bytes}
    (together : PlacedUnit.Together [] (units width capacity line modulus bytes room))
    (stated : El (meant together).carrier claim) (known : El (meant together).carrier witness),
    relates (meant together) text.relation sizes
      [encode _ claim stated, encode _ witness known] ↔ relation stated known

/-- **What is given for the soundness of a record over the line and one field**: its protocol has
evidence for the claims that have a witness, with at most a chance at each coin. -/
structure Soundness (text : Scheme) (width modulus bytes : Nat) [Fact modulus.Prime]
    (sizes : List Nat) {claim witness : GroundTy}
    (relation : Relates (Arithmetic.carrier (ZMod modulus)) claim witness) (most : ℚ≥0)
    extends OverField text width modulus bytes sizes relation where
  /-- The type of what the protocol gives. -/
  output : GroundTy
  proof : ∀ {capacity : Nat} {line : Key} {room : modulus ≤ 256 ^ bytes}
    (together : PlacedUnit.Together [] (units width capacity line modulus bytes room))
    [∀ type, SampleableType (CoinOf (meant together) type)]
    (supported : Supported _ described),
    Law.Evidence (noAnswers together) ⟨described, supported⟩ sizes claim output
      (fun stated => ∃ known, relation stated known) (fun _ => True) (chance most)
  /-- Some claim has no witness. -/
  unrelated : ∃ stated, ∀ known, ¬ relation stated known

namespace Soundness

variable {text : Scheme} {width modulus bytes : Nat} [prime : Fact modulus.Prime] {sizes : List Nat}
  {claim witness : GroundTy} {relation : Relates (Arithmetic.carrier (ZMod modulus)) claim witness}
  {most : ℚ≥0} (given : Soundness text width modulus bytes sizes relation most)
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
    obtain ⟨wide, room, plain, transport, field, all, carries, slot, unit, settings⟩ :=
      of_overField given.over
    refine ⟨Argues.of_stage_placed made given.last
      (placed_units width _ modulus bytes room all carries slot wide unit settings) ?_ means⟩
    rw [plain]
    intro together samplers
    exact stageSound (given.computes together) (given.proof together))

/-- **Soundness of the instance of the record**, in a reader's words: the relation is an author's,
and the bound is what the error of the goal says. -/
theorem sound (made : (text.made sizes catalogue provers).isSome = true)
    (position : Fin text.goals.length)
    (goal : plainGoal text.goals[position] Property.soundness = true)
    (covered : covers text sizes most text.goals[position].error = true)
    {bound : Budget → ENNReal}
    (shown : ∀ budget, valueOf sizes budget text.goals[position].error = bound budget) :
    ((text.made sizes catalogue provers).get made).1.Sound catalogue
      (Arithmetic.carrier (ZMod modulus)) claim witness relation bound :=
  have ⟨valued, enough, small⟩ := of_covers covered
  sound_of_record catalogue_line position
    (Bool.and_eq_true_iff.mpr ⟨overLine_of_overField given.over, goal⟩)
    (Option.some_get made).symm given.takes
    (fun means => given.argues (Option.some_get made).symm means)
    (fun budget => (valued budget).trans (congrArg some (shown budget)))
    (fun budget => (enough budget).trans_eq (shown budget)) given.unrelated
    ((shown _).symm.trans_lt small)

/-- **The goal of soundness of the record is published** of its instance. -/
theorem published (made : (text.made sizes catalogue provers).isSome = true)
    (position : Fin text.goals.length)
    (goal : plainGoal text.goals[position] Property.soundness = true)
    (covered : covers text sizes most text.goals[position].error = true) (other : Resolved) :
    GoalPublished catalogue ((text.made sizes catalogue provers).get made).1 other text.relation
      text.goals[position] :=
  have ⟨valued, enough, small⟩ := of_covers covered
  published_sound catalogue_line position
    (Bool.and_eq_true_iff.mpr ⟨overLine_of_overField given.over, goal⟩)
    (Option.some_get made).symm given.takes
    (fun means => given.argues (Option.some_get made).symm means) valued enough
    given.unrelated small other

end Soundness

end

end QuodSchemes.OverLine
