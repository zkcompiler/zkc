module

public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Round.Programs
public import Demonstrandum.Source.Round.Spoken
public import QuodSchemes.Record.OverLine

/-!
# The author's part of a record whose protocol is one round

A record over the line alone whose one protocol is a round that commits to nothing has its two
arguments from what its author proves of the round as the description says it. The author proves
one statement for each, of the relation's code and of the protocol, at an interpretation:

- for soundness (`RoundSound`) the code computes the published relation, and the round has an
  argument for the claims that have a witness, with errors none of which is above the largest;
- for completeness (`RoundComplete`) the code computes the published relation, and the round
  completes at each claim and witness that are related.

Neither names a deployment or a goal. So what is proved at units of every number serves each record
with this relation and this protocol, whatever numbers its choices and its goals have.

At the model that the catalogue means these give the argument for soundness (`Argues.of_round`) and
the one for completeness (`Honest.of_round`). That the code of the protocol is its round, that the
hearer hears as the round and that the program of the speaking roles passes are the theorems of a
round (`Demonstrandum.Source.Round.Code.of_plain`, `Round.Argument.programsSound`,
`Round.Prover.of_spoken`), and that the protocol is in their class is part of making the instance
(`Quod.Datum.Scheme.supported_of_made`).

**No assembly is written for it.** The uses of the text place units of the catalogue, and what the
catalogue means is an assembly over the library of these units together, so what is proved at the
units placed together holds at it (`ofPlaced`). An author states the two parts there, and has the
arguments at whatever the catalogue means (`Argues.of_placed`, `Honest.of_placed`).
-/

namespace QuodSchemes.OverLine

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v) (code : Resolved) (naturals : List Nat)
  (stage : ResolvedDescription) {types : Carriers} {witness : GroundTy}

/-- **What an author proves of a round for soundness**, at an interpretation: the code computes the
published relation, and for the claims that it gives a witness the round has an argument, with
errors none of which is above the largest. -/
def RoundSound [∀ type, SampleableType (CoinOf I type)]
    (relation : Relates types (Round.claimType stage naturals) witness) (largest : ENNReal) :
    Prop :=
  Computes I code naturals relation ∧
    ∃ (answers : QueryImpl (Asks I) Id)
      (valid : El I.carrier (Round.claimType stage naturals) → Prop)
      (argument : Round.Argument (.fixed answers) stage naturals valid fun _ => True),
      (∀ stated, valid stated ↔ ∃ known : El I.carrier witness,
        relates I code naturals
          [encode I.carrier (Round.claimType stage naturals) stated,
            encode I.carrier witness known]) ∧
        argument.errors.Within largest

/-- **What an author proves of a round for completeness**, at an interpretation: the code computes
the published relation, and at a claim and a witness that are related the round completes where the
roles that speak are given the witness. -/
def RoundComplete (relation : Relates types (Round.claimType stage naturals) witness) : Prop :=
  Computes I code naturals relation ∧
    ∀ (supported : Supported v stage) stated (known : El I.carrier witness),
      relates I code naturals
          [encode I.carrier (Round.claimType stage naturals) stated,
            encode I.carrier witness known] →
        ∃ witnesses : ElAll I.carrier (Round.witnessTypes stage naturals),
          encodeAll I.carrier _ witnesses = [encode I.carrier witness known] ∧
            Round.Completes I ⟨stage, supported⟩ naturals stated witnesses fun _ _ => True

end

public section

/-- **What a deployment means, at the units that its uses place**: what is of every assembly over
the library of these units together, with whatever services, is of what the catalogue means. The
services are not named, so the result is chosen where it is data. -/
noncomputable def ofPlaced {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) {units : List PlacedUnit}
    (placed : choices.all.mapM (catalogue.place capacity) = some units)
    {motive : (v : Vocabulary) → Assembly v → Sort*}
    (over : ∀ (together : PlacedUnit.Together choices.kinds units)
      (services : List (Ideal.Recipe (PlacedUnit.library together).interpretation)),
      motive _ ⟨PlacedUnit.library together, PlacedUnit.sampling together, services⟩) :
    motive v a :=
  Classical.choice (by
    obtain ⟨found, here, together, rfl, services, -, rfl⟩ := Catalogue.exists_together means
    obtain rfl := Option.some.inj (here.symm.trans placed)
    exact ⟨over together services⟩)

variable {catalogue : Catalogue} {provers : Provers} {text : Scheme} {naturals : List Nat}
  {whole : Instance} {prover : Resolved} {stage : ResolvedDescription} {types : Carriers}
  {witness : GroundTy} {relation : Relates types (Round.claimType stage naturals) witness}
  {largest : ENNReal}
  (made : text.made naturals catalogue provers = some (whole, prover))
  (last : text.stages = [stage]) (plain : Round.isPlain stage = true)
include made last plain

section

variable {v : Vocabulary} {a : Assembly v}
  (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
  [∀ type, SampleableType (CoinOf a.model.interpretation type)]
include means

/-- **The argument for soundness of a record whose protocol is one round**, from the author's part
of the round at the model that the catalogue means. -/
noncomputable def Argues.of_round
    (author : RoundSound a.model.interpretation text.relation naturals stage relation largest) :
    Argues text naturals a.model relation largest :=
  Classical.choice (by
    obtain ⟨computes, answers, valid, argument, related, within⟩ := author
    obtain ⟨heard, decides, -, -, sized⟩ := Scheme.protocol_of_made made means last
    exact ⟨{
      computes, valid, related
      error := fun _ path => argument.errors.at (Path.messages path).length
      below := fun _ _ => argument.errors.at_le within _
      record := Round.Argument.programsSound answers
        (exported := ⟨stage, Scheme.supported_of_made made means
          (by rw [last]; exact List.mem_singleton_self _)⟩)
        heard decides sized argument (.of_plain _ sized plain) }⟩)

/-- **The argument for completeness of a record whose protocol is one round**, from the author's
part of the round at the model that the catalogue means, where the roles that speak only say,
compute and sample. -/
theorem Honest.of_round (spoken : Round.isSpoken stage = true)
    (author : RoundComplete a.model.interpretation text.relation naturals stage relation) :
    Honest text naturals a.model relation := by
  obtain ⟨computes, completes⟩ := author
  obtain ⟨heard, decides, spoke, -, sized⟩ := Scheme.protocol_of_made made means last
  have supported : Supported v stage :=
    Scheme.supported_of_made made means (by rw [last]; exact List.mem_singleton_self _)
  refine ⟨computes, fun stated known related tape => ?_⟩
  obtain ⟨witnesses, same, round⟩ := completes supported stated known related
  have passes := (Round.Prover.of_spoken (I := a.model.interpretation) ⟨stage, supported⟩ sized
    plain spoken).accepts sized plain heard decides spoke round (fixedly ⟨fun _ => none⟩) tape
  rw [same] at passes
  rw [show text.roles = stage.source.signature.roles.length by simp [Scheme.roles, last]]
  exact passes

end

variable {units : List PlacedUnit}
  (placed : text.choices.all.mapM (catalogue.place (text.capacity naturals)) = some units)
include placed

/-- **The argument for soundness at whatever assembly the catalogue means**, of a record whose
protocol is one round, from the author's part at the units that the uses of the text place,
together. -/
noncomputable def Argues.of_placed
    (author : ∀ (together : PlacedUnit.Together text.choices.kinds units)
      [∀ type, SampleableType (CoinOf (PlacedUnit.library together).interpretation type)],
      RoundSound (PlacedUnit.library together).interpretation text.relation naturals stage
        relation largest)
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Argues text naturals a.model relation largest :=
  .of_round made last plain means (ofPlaced means placed
    (motive := fun _ a => ∀ [∀ type, SampleableType (CoinOf a.model.interpretation type)],
      RoundSound a.model.interpretation text.relation naturals stage relation largest)
    fun together _ samplers => @author together samplers)

/-- **The argument for completeness at whatever assembly the catalogue means**, of such a record,
where the roles that speak only say, compute and sample. -/
theorem Honest.of_placed (spoken : Round.isSpoken stage = true)
    (author : ∀ together : PlacedUnit.Together text.choices.kinds units,
      RoundComplete (PlacedUnit.library together).interpretation text.relation naturals stage
        relation)
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Honest text naturals a.model relation :=
  .of_round made last plain means spoken (ofPlaced means placed
    (motive := fun _ a =>
      RoundComplete a.model.interpretation text.relation naturals stage relation)
    fun together _ => author together)

end

end QuodSchemes.OverLine
