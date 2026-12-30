module

public import QuodSchemes.Record.Round

/-!
# The argument for completeness of a record, from the run of its speaking roles

A record over the line alone has its argument for completeness from what the speaking roles of its
one protocol owe at a claim and a witness that are related (`SpokenAt`): their run ends, with no
chance to fail, where the public verifiers accept. The protocol may have any shape. The author
proves one statement at an interpretation (`StageSpoken`) and has the argument at whatever the
catalogue means by the choices of the record (`Honest.of_stage`, and `Honest.of_stage_placed` from
the units that the choices place).

Two facts of the record's programs are asked beside it: the program that speaks asks no sample, and
the decision asks nothing.
-/

namespace QuodSchemes.OverLine

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

section

variable {v : Vocabulary} (I : Interpretation v) [∀ type, SampleableType (CoinOf I type)]

/-- **What the speaking roles of a protocol owe at a claim and a witness**: their run ends, with
no chance to fail, at a packet of the protocol's detailed hearing whose wire the decision
accepts. -/
def SpokenAt (described : ResolvedDescription) (supported : Supported v described)
    (sizes : List Nat) (claim witness : GroundTy) (stated : El I.carrier claim)
    (known : El I.carrier witness) : Prop :=
  ∃ answers : QueryImpl (Asks I) Id,
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((Exported.detailed I (decode I.carrier) answers ⟨described, supported⟩ sizes).hearing
        (encode I.carrier claim stated))
      (simulateQ (classify I) (described.run I (Round.speakers described)
        (sizes ++ List.range described.source.signature.roles.length)
        [encode I.carrier claim stated, encode I.carrier witness known]))
      (fun packet _ => ∃ output,
        (Exported.detailed I (decode I.carrier) answers ⟨described, supported⟩ sizes).accepts
          (encode I.carrier claim stated) packet output) 0

/-- **What an author proves of a stage for completeness**, at an interpretation: the code computes
the published relation, and the speaking roles pay what they owe at every claim and witness that
the code relates. -/
def StageSpoken (code : Resolved) (sizes : List Nat) (described : ResolvedDescription)
    {carriers : Carriers} {claim witness : GroundTy}
    (published : Relates carriers claim witness) : Prop :=
  Computes I code sizes published ∧
    ∀ (supported : Supported v described) (stated : El I.carrier claim)
      (known : El I.carrier witness),
      relates I code sizes [encode I.carrier claim stated, encode I.carrier witness known] →
        SpokenAt I described supported sizes claim witness stated known

end

variable {catalogue : Catalogue} {provers : Provers} {text : Scheme} {naturals : List Nat}
  {whole : Instance} {prover : Resolved} {stage : ResolvedDescription} {types : Carriers}
  {claim witness : GroundTy} {relation : Relates types claim witness}

/-- **The argument for completeness of a record from the author's part of its stage.** Nothing is
asked of the shape of the protocol. The two closed premises are facts of the record's programs:
the program that speaks asks no sample, and the decision asks nothing. -/
theorem Honest.of_stage
    (made : text.made naturals catalogue provers = some (whole, prover))
    (last : text.stages = [stage]) {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (quiet : Core.sample.key ∉ text.speaker.signature.interface.keys)
    (silent : text.decision.signature.interface.keys = [])
    (author : StageSpoken a.model.interpretation text.relation naturals stage relation) :
    Honest text naturals a.model relation := by
  obtain ⟨heard, decides, spoke, -, -⟩ := Scheme.protocol_of_made made means last
  have supported : Supported v stage :=
    Scheme.supported_of_made made means (by rw [last]; exact List.mem_singleton_self _)
  refine ⟨author.1, fun stated known related tape => ?_⟩
  obtain ⟨answers, bound⟩ := author.2 supported stated known related
  rw [resolved_of_only quiet (ResolvedDescription.roleProgram_only _ spoke _ _) tape,
    ResolvedDescription.roleProgram_run spoke,
    show text.roles = stage.source.signature.roles.length by simp [Scheme.roles, last]]
  change FailsAtMost _ _ (hearingOfBy _ (decode _) (meaning _ text.hearer naturals [_])) _ _ _
  rw [hearing_code (decode _) heard, publicHearing_eq]
  refine (bound.map wireOf).mono ?_ le_rfl
  rintro - transcript mine - ⟨packet, rfl, output, accepted⟩
  refine ⟨output, returns_of_answeredBy (answers := answers)
    (silent ▸ ResolvedDescription.roleProgram_only _ decides _ _) ?_⟩
  have judged : answeredBy a.model.interpretation answers (linkedDecision a.model.interpretation
      stage naturals (encode a.model.interpretation.carrier claim stated) (wireOf packet)) =
        some output := accepted
  unfold answeredBy at judged ⊢
  rw [roleDecision_code decides]
  exact judged

/-- **The same at whatever assembly the catalogue means**, from the author's part at the units
that the uses of the text place, together. -/
theorem Honest.of_stage_placed
    (made : text.made naturals catalogue provers = some (whole, prover))
    (last : text.stages = [stage]) {units : List PlacedUnit}
    (placed : text.choices.all.mapM (catalogue.place (text.capacity naturals)) = some units)
    (quiet : Core.sample.key ∉ text.speaker.signature.interface.keys)
    (silent : text.decision.signature.interface.keys = [])
    (author : ∀ (together : PlacedUnit.Together text.choices.kinds units)
      [∀ type, SampleableType (CoinOf (PlacedUnit.library together).interpretation type)],
      StageSpoken (PlacedUnit.library together).interpretation text.relation naturals stage
        relation)
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] :
    Honest text naturals a.model relation :=
  .of_stage made last means quiet silent (ofPlaced means placed
    (motive := fun _ a => ∀ [∀ type, SampleableType (CoinOf a.model.interpretation type)],
      StageSpoken a.model.interpretation text.relation naturals stage relation)
    fun together _ samplers => @author together samplers)

end

end QuodSchemes.OverLine
