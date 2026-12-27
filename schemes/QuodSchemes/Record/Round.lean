module

public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Round.Programs
public import Demonstrandum.Source.Round.Spoken
public import QuodSchemes.Record.OverLine

/-!
# The author's part of a record whose protocol is one round

A record over the line alone whose one protocol is a round that commits to nothing has its two
arguments from what its author proves of the round as the description says it, with nothing about
code: the record of soundness round by round from the author's part of the round
(`Argues.of_round`), and the honest run from the round completing at each claim and witness that
are related (`Honest.of_round`). That the code of the protocol is its round, that the hearer hears
as the round and that the program of the speaking roles passes are the theorems of a round
(`Demonstrandum.Source.Round.Code.of_plain`, `Round.Argument.programsSound`,
`Round.Prover.of_spoken`), and that the protocol is in their class is part of making the instance
(`Quod.Datum.Scheme.supported_of_made`).

The author states the part at the units that the uses of the deployment place, and it is carried to
whatever assembly the catalogue means (`ofPlaced`).
-/

namespace QuodSchemes.OverLine

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

public section

variable {catalogue : Catalogue} {provers : Provers} {text : Scheme} {naturals : List Nat}
  {whole : Instance} {prover : Resolved} {v : Vocabulary} {a : Assembly v}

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

/-- **What is decided of the one protocol of a record**: at the vocabulary that the catalogue
means, projection gives the hearer and the decision of the record, and the protocol takes as many
static naturals as are given. -/
theorem round_of_lineReady (ok : lineReady catalogue provers text naturals = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    {stage : ResolvedDescription} (last : text.stages = [stage]) :
    stage.hearer? v = some text.hearer ∧ stage.roleProgram? v .decide = some text.decision ∧
      naturals.length = naturalsOf stage := by
  unfold lineReady at ok
  rw [made, means] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨-, ⟨-, shape⟩, -⟩ := ok
  unfold stageShape at shape
  split at shape
  case h_2 => cases shape
  next first claimTy witnessTy stages parameters =>
  obtain rfl : first = stage := List.head_eq_of_cons_eq (stages.symm.trans last)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, sized⟩, heard⟩, decided⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := shape
  exact ⟨heard, decided, sized.symm⟩

/-- **The argument for soundness of a record whose protocol is one round**, from the author's part
of the round: the conditions along the wire, with errors none of which is above the largest. -/
noncomputable def Argues.of_round (ok : lineReady catalogue provers text naturals = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    {stage : ResolvedDescription} (last : text.stages = [stage])
    (plain : Round.isPlain stage = true) {types : Carriers} {witness : GroundTy}
    {relation : Relates types (Round.claimType stage naturals) witness}
    (computes : Computes a.model.interpretation text.relation naturals relation)
    (answers : QueryImpl (Asks a.model.interpretation) Id)
    {valid : El a.model.interpretation.carrier (Round.claimType stage naturals) → Prop}
    (argument : Round.Argument (.fixed answers) stage naturals valid fun _ => True)
    (related : ∀ stated, valid stated ↔
      ∃ known : El a.model.interpretation.carrier witness,
        relates a.model.interpretation text.relation naturals
          [encode a.model.interpretation.carrier (Round.claimType stage naturals) stated,
            encode a.model.interpretation.carrier witness known])
    {largest : ENNReal} (within : argument.errors.Within largest) :
    Argues text naturals a.model relation largest :=
  have shape := round_of_lineReady ok made means last
  { computes, valid, related
    error := fun _ path => argument.errors.at (Path.messages path).length
    below := fun _ _ => argument.errors.at_le within _
    record := Round.Argument.programsSound answers
      (exported := ⟨stage, Scheme.supported_of_made made means
        (by rw [last]; exact List.mem_singleton_self _)⟩)
      shape.1 shape.2.1 shape.2.2 argument (.of_plain _ shape.2.2 plain) }

/-- **The argument for completeness of a record whose protocol is one round**, from the author's
part: at a claim and a witness that are related, the round completes at the witness of the speaking
roles. -/
theorem Honest.of_round (ok : lineReady catalogue provers text naturals = true)
    (proves : lineProves catalogue provers text naturals = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    {stage : ResolvedDescription} (last : text.stages = [stage])
    (plain : Round.isPlain stage = true) (spoken : Round.isSpoken stage = true)
    {types : Carriers} {witness : GroundTy}
    {relation : Relates types (Round.claimType stage naturals) witness}
    (computes : Computes a.model.interpretation text.relation naturals relation)
    (completes : ∀ (supported : Supported v stage) stated
      (known : El a.model.interpretation.carrier witness),
      relates a.model.interpretation text.relation naturals
          [encode a.model.interpretation.carrier (Round.claimType stage naturals) stated,
            encode a.model.interpretation.carrier witness known] →
        ∃ witnesses : ElAll a.model.interpretation.carrier (Round.witnessTypes stage naturals),
          encodeAll a.model.interpretation.carrier _ witnesses =
              [encode a.model.interpretation.carrier witness known] ∧
            Round.Completes a.model.interpretation ⟨stage, supported⟩ naturals stated witnesses
              fun _ _ => True) :
    Honest text naturals a.model relation := by
  obtain ⟨heard, decides, sized⟩ := round_of_lineReady ok made means last
  have supported : Supported v stage :=
    Scheme.supported_of_made made means (by rw [last]; exact List.mem_singleton_self _)
  have spoke : stage.roleProgram? v (.live (Round.speakers stage)) = some text.speaker := by
    unfold lineProves at proves
    rw [made, means] at proves
    simp only [Bool.and_eq_true, decide_eq_true_eq] at proves
    have given := proves.1.2
    rw [CheckedScheme.speaker, show (text.checkedAt naturals).claimStage = some stage by
      simp [CheckedScheme.claimStage, Scheme.checkedAt, last]] at given
    exact given
  refine ⟨computes, fun stated known related tape => ?_⟩
  obtain ⟨witnesses, same, round⟩ := completes supported stated known related
  have passes := (Round.Prover.of_spoken (I := a.model.interpretation) ⟨stage, supported⟩ sized
    plain spoken).accepts sized plain heard decides spoke round (fixedly ⟨fun _ => none⟩) tape
  rw [same] at passes
  rw [show text.roles = stage.source.signature.roles.length by simp [Scheme.roles, last]]
  exact passes

end

end QuodSchemes.OverLine
