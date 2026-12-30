module

public import QuodSchemes.Record.Round

/-!
# The argument for soundness of a record, from evidence of its protocol

A record over the line alone has its argument for soundness from evidence of the interaction of its
one protocol, whatever the shape of the protocol is: a round, a loop of rounds, or a protocol that
calls others. The author proves one statement at an interpretation (`StageSound`), which names no
deployment and no goal, and has the argument at whatever the catalogue means by the choices of the
record (`Argues.of_stage`, and `Argues.of_stage_placed` from the units that the choices place).
-/

namespace QuodSchemes.OverLine

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {catalogue : Catalogue} {provers : Provers} {text : Scheme} {naturals : List Nat}
  {whole : Instance} {prover : Resolved} {stage : ResolvedDescription} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness} {largest : ENNReal}

/-- **The argument for soundness of a record from a record of its stage's export.** Nothing is
asked of the shape of the protocol. -/
noncomputable def Argues.of_export
    (made : text.made naturals catalogue provers = some (whole, prover))
    (last : text.stages = [stage]) {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (computes : Computes a.model.interpretation text.relation naturals relation)
    (answers : QueryImpl (Asks a.model.interpretation) Id)
    (valid : El a.model.interpretation.carrier claim → Prop)
    (related : ∀ stated, valid stated ↔ ∃ known : El a.model.interpretation.carrier witness,
      relates a.model.interpretation text.relation naturals
        [encode a.model.interpretation.carrier claim stated,
          encode a.model.interpretation.carrier witness known])
    {Witness : Type} {relationIn : Val a.model.interpretation.carrier → Witness → Prop}
    (evidence : ∀ supported : Supported v stage,
      Export (Exported.interaction a.model.interpretation (decode a.model.interpretation.carrier)
        answers ⟨stage, supported⟩ naturals) relationIn (fun _ (_ : Unit) => True))
    (owed : ∀ stated known,
      relationIn (encode a.model.interpretation.carrier claim stated) known → valid stated)
    (below : ∀ supported stated path, (evidence supported).error stated path ≤ largest) :
    Argues text naturals a.model relation largest :=
  Classical.choice (by
    obtain ⟨heard, decides, -, -, -⟩ := Scheme.protocol_of_made made means last
    exact ⟨{
      computes, valid, related
      error := fun stated => (evidence (Scheme.supported_of_made made means
        (by rw [last]; exact List.mem_singleton_self _))).error
          (encode a.model.interpretation.carrier claim stated)
      below := fun _ _ => below _ _ _
      record := Exported.programsSound
        (exported := ⟨stage, Scheme.supported_of_made made means
          (by rw [last]; exact List.mem_singleton_self _)⟩)
        heard decides (evidence _) (fun _ => ⟨(), trivial⟩) claim owed }⟩)

section

variable {v : Vocabulary} (I : Interpretation v) (code : Resolved) (sizes : List Nat)
  (described : ResolvedDescription) {carriers : Carriers} {stated known : GroundTy}

/-- **What an author proves of a stage for soundness**, of whatever shape, at an interpretation:
the code computes the published relation, and the export of the stage has a record, with its
errors below the largest, from a relation that only claims with a witness satisfy. -/
def StageSound [∀ type, SampleableType (CoinOf I type)]
    (published : Relates carriers stated known) (most : ENNReal) : Prop :=
  Computes I code sizes published ∧
    ∃ (answers : QueryImpl (Asks I) Id) (valid : El I.carrier stated → Prop) (Witness : Type)
      (relationIn : Val I.carrier → Witness → Prop),
      (∀ value, valid value ↔ ∃ secret : El I.carrier known,
        relates I code sizes [encode I.carrier stated value, encode I.carrier known secret]) ∧
      (∀ value secret, relationIn (encode I.carrier stated value) secret → valid value) ∧
      ∀ supported : Supported v described,
        ∃ evidence : Export (Exported.interaction I (decode I.carrier) answers
            ⟨described, supported⟩ sizes) relationIn (fun _ (_ : Unit) => True),
          ∀ value path, evidence.error value path ≤ most

end

/-- **The argument for soundness of a record from the author's part of its stage.** -/
noncomputable def Argues.of_stage
    (made : text.made naturals catalogue provers = some (whole, prover))
    (last : text.stages = [stage]) {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (author : StageSound a.model.interpretation text.relation naturals stage relation largest) :
    Argues text naturals a.model relation largest :=
  Classical.choice (by
    obtain ⟨computes, answers, valid, Witness, relationIn, related, owed, evidence⟩ := author
    obtain ⟨record, below⟩ := evidence (Scheme.supported_of_made made means
      (by rw [last]; exact List.mem_singleton_self _))
    exact ⟨Argues.of_export made last means computes answers valid related (fun _ => record)
      owed fun _ => below⟩)

/-- **The same at whatever assembly the catalogue means**, from the author's part at the units
that the uses of the text place, together. -/
noncomputable def Argues.of_stage_placed
    (made : text.made naturals catalogue provers = some (whole, prover))
    (last : text.stages = [stage]) {units : List PlacedUnit}
    (placed : text.choices.all.mapM (catalogue.place (text.capacity naturals)) = some units)
    (author : ∀ (together : PlacedUnit.Together text.choices.kinds units)
      [∀ type, SampleableType (CoinOf (PlacedUnit.library together).interpretation type)],
      StageSound (PlacedUnit.library together).interpretation text.relation naturals stage
        relation largest)
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Argues text naturals a.model relation largest :=
  .of_stage made last means (ofPlaced means placed
    (motive := fun _ a => ∀ [∀ type, SampleableType (CoinOf a.model.interpretation type)],
      StageSound a.model.interpretation text.relation naturals stage relation largest)
    fun together _ samplers => @author together samplers)

end

end QuodSchemes.OverLine
