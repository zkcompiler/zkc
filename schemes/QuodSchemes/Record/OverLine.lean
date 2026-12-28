module

public import QuodSchemes.Record.Placed
public import QuodSchemes.Record
public import Demonstrandum.Publication.Goal
public import Demonstrandum.Bridge.Goal.Route
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Bridge.World.Total
public import Demonstrandum.Semantics.Format
public import Demonstrandum.Semantics.Types.Facts
public import Demonstrandum.Source.Tally.Bounds

/-!
# What is published of a record's scheme over the line alone

A text says a scheme as one record. Where its deployment is over the line with no commitment, one
check of the record at static naturals, a catalogue and what makes provers beside it (`lineReady`,
and `lineProves` beside it for completeness) and the argument of its author give what is published
of its instance: soundness (`sound_of_record`) and completeness (`complete_of_record`), and so the
goals of the record (`published_sound`, `published_complete`). Nothing is given beside the record:
the instance, its prover, the slot, the capacity and the number of blocks are functions of it.
Completeness asks that what makes provers holds the line's unit under its name.

The author argues at whatever assembly the catalogue means by the choices and however its coins are
drawn, about the hearer, the decision and the program that speaks of the record's last protocol:
that the relation computes the published one, and a record of soundness round by round for the
claims that have a witness (`Argues`), or that an honest run passes (`Honest`).

The check decides the form of the protocol and of the relation, and the numbers: that the protocol
has a demand of coins, that a slot has room for each type of coin of it, and that the claim's type
has a value. That the protocol is checked code and that the
verifier cannot stop is part of making the instance (`Quod.Datum.Scheme.of_made`).
-/

namespace QuodSchemes.OverLine

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open Demonstrandum.Source (naturalsOf)

@[expose] public section

/-- Whether a type that is written with these naturals has a value: by its form, or where its form
does not say, position by position. -/
def valuedAt (naturals : List Nat) (type : Ty) : Bool :=
  type.inhabited (fun _ => false) || (type.eval naturals [] []).hasValue

/-- The number of blocks of coins that the last protocol of a record draws at static naturals; zero
where it does not stand at them. -/
def blocks (text : Scheme) (naturals : List Nat) : Nat :=
  ((text.stages.getLast?.bind fun stage =>
    stage.tally Source.blockTally naturals (0, false)).map Source.blocksOf).getD 0

/-- **What is decided of the protocol and the relation of a record**, by their form alone: no
natural is read but their number, and no vocabulary. That the hearer and the decision of the record
are the programs of the protocol at the vocabulary that the catalogue means is not decided here: it
follows from making the instance (`Quod.Datum.Scheme.programs_of_made`). -/
def stageShape (text : Scheme) (naturals : List Nat) : Bool :=
  match text.stages, text.relation.signature.parameters with
  | [stage], [claim, witness] =>
    decide (stage.source.signature.naturals = naturals.length) &&
    decide (naturalsOf stage = naturals.length) &&
    decide (claim = stage.source.signature.claim) &&
    decide (stage.source.signature.output = .tuple []) &&
    decide (text.relation.signature.result = .bool) &&
    claim.isData (fun _ => false) && witness.isData (fun _ => false) &&
    text.hearer.signature.interface.keys.all ([Core.coin.key, Core.receive.key].contains ·) &&
    decide (text.decision.signature.interface.keys = [])
  | _, _ => false

/-- **What is decided of the numbers**: the protocol has a demand of coins, a slot has room for
each type of coin of it, and there is a claim. -/
def numbersFit (sizesOf : Key → Option Nat) (text : Scheme) (naturals : List Nat)
    (width : Nat) : Bool :=
  match text.stages, text.relation.signature.parameters with
  | [stage], [claim, _] =>
    (stage.demand naturals).any (fun demand => demand.types.all (coinReduces sizesOf width)) &&
    valuedAt naturals claim
  | _, _ => false

/-- **What is decided of a record's scheme over the line alone**, at static naturals, a catalogue
and what makes provers beside it: the deployment is over the line alone, the record has an instance,
whose verifier asks nothing of an interaction, asks for an oracle message only by a name that was
issued and runs the code of the model, and the protocol, the relation and the numbers are of the
form above. -/
noncomputable def lineReady (catalogue : Catalogue) (provers : Provers) (text : Scheme)
    (naturals : List Nat) : Bool :=
  overLine catalogue text.choices &&
  match text.made naturals catalogue provers,
      catalogue.assembly text.choices (text.capacity naturals) with
  | some (whole, _), some ⟨_, a⟩ =>
    whole.verifier.alone && Execution.readsRightly whole.verifier &&
    a.model.runsCode false naturals whole.verifier && stageShape text naturals &&
    numbersFit a.model.interpretation.ranks.sizes text naturals (slotOf text.choices)
  | _, _ => false

/-- **What is decided beside it for a goal of completeness**: the prover runs the code of the model,
and the program of the roles that speak takes the claim and a witness of the relation's type, which
has a value, and says, hears a coin and samples, and nothing else. That the prover asks nothing of
an interaction and that the program is the one that the instance is made of follow from making the
instance (`Demonstrandum.CheckedScheme.deployed_alone`, `speaker_of_made`). -/
noncomputable def lineProves (catalogue : Catalogue) (provers : Provers) (text : Scheme)
    (naturals : List Nat) : Bool :=
  match text.made naturals catalogue provers,
      catalogue.assembly text.choices (text.capacity naturals) with
  | some (_, prover), some ⟨_, a⟩ =>
    a.model.runsCode false naturals prover &&
    match text.relation.signature.parameters, text.speaker.signature.parameters with
    | [_, witness], [_, known] =>
      decide (witness = known) && valuedAt naturals witness &&
      text.speaker.signature.interface.keys.all
        ([Core.send.key, Core.getCoin.key, Core.sample.key].contains ·)
    | _, _ => false
  | _, _ => false

/-- Whether a goal is one of a property, over no other problem and with no algorithm. -/
def plainGoal (goal : Goal Resolved) (property : Key) : Bool :=
  decide (goal.property = property) && goal.reductions.isEmpty && goal.construction.isNone

/-- **What an author proves of a record's scheme for soundness**, at a model: the relation computes
the published one, the claims of some predicate are those with a witness, and from a claim outside
it each block of coins is passed with at most a chance, none above the largest. -/
structure Argues (text : Scheme) (naturals : List Nat) {v : Vocabulary} (m : Model v)
    [∀ type, SampleableType (CoinOf m.interpretation type)] {types : Carriers}
    {claim witness : GroundTy} (relation : Relates types claim witness)
    (largest : ENNReal) where
  /-- The relation of the record computes the published one. -/
  computes : Computes m.interpretation text.relation naturals relation
  /-- The claims that the record of soundness holds as true. -/
  valid : El m.interpretation.carrier claim → Prop
  /-- They are the claims that the relation of the record gives a witness. -/
  related : ∀ stated, valid stated ↔ ∃ known : El m.interpretation.carrier witness,
    relates m.interpretation text.relation naturals
      [encode m.interpretation.carrier claim stated,
        encode m.interpretation.carrier witness known]
  /-- The chance at each block of coins. -/
  error : El m.interpretation.carrier claim →
    Path (Val m.interpretation.carrier) (CoinTypeOf v) (CoinOf m.interpretation) → ENNReal
  /-- No chance is above the largest. -/
  below : ∀ stated path, error stated path ≤ largest
  /-- The record of soundness round by round, of the hearer and the decision over values. -/
  record : RoundByRound
    (valueInteraction m.interpretation text.hearer text.decision naturals claim)
    (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _)
    error

/-- **What an author proves of a record's scheme for completeness**, at a model: the relation
computes the published one, and an honest run at a claim and a witness that are related passes. -/
structure Honest (text : Scheme) (naturals : List Nat) {v : Vocabulary} (m : Model v)
    [∀ type, SampleableType (CoinOf m.interpretation type)] {types : Carriers}
    {claim witness : GroundTy} (relation : Relates types claim witness) :
    Prop where
  /-- The relation of the record computes the published one. -/
  computes : Computes m.interpretation text.relation naturals relation
  /-- The program that speaks is heard to the end and the decision passes. -/
  passes : ∀ stated known,
    relates m.interpretation text.relation naturals
        [encode m.interpretation.carrier claim stated,
          encode m.interpretation.carrier witness known] →
      ∀ tape, FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
        ((valueInteraction m.interpretation text.hearer text.decision naturals claim).hearing
          stated)
        (simulateQ (classify m.interpretation)
          (resolved m.interpretation tape
            (Demonstrandum.meaning m.interpretation text.speaker
              (naturals ++ List.range text.roles)
              [encode m.interpretation.carrier claim stated,
                encode m.interpretation.carrier witness known])))
        (fun transcript _ =>
          (valueInteraction m.interpretation text.hearer text.decision naturals claim).accepts
            stated transcript ()) 0

end

public section

variable {catalogue : Catalogue} {provers : Provers} {text : Scheme} {naturals : List Nat}
  {whole : Instance}
  {prover : Resolved} {claim witness : GroundTy} {v : Vocabulary} {a : Assembly v}

/-- A type that is data by its form is data at every natural. -/
theorem isData_eval_closed {type : Ty} (data : type.isData (fun _ => false) = true)
    (naturals : List Nat) : (type.eval naturals [] []).isData = true :=
  isData_eval _ naturals [] (fun _ none => by cases none) type [] data

/-- A type that has a value by its form or position by position has one. -/
theorem hasValue_of_valuedAt {type : Ty} {naturals : List Nat}
    (valued : valuedAt naturals type = true) : (type.eval naturals [] []).hasValue = true := by
  rw [valuedAt, Bool.or_eq_true] at valued
  exact valued.elim (hasValue_eval _ naturals [] (fun _ none => by cases none) type []) id

/-- **What the check of the form says** of a record that passes it: the one protocol and the two
parameters of the relation, and each part as a proposition. Every proof that reads a part of the
check reads it here. -/
theorem of_stageShape (shape : stageShape text naturals = true) :
    ∃ stage claim witness, text.stages = [stage] ∧
      text.relation.signature.parameters = [claim, witness] ∧
      stage.source.signature.naturals = naturals.length ∧ naturalsOf stage = naturals.length ∧
      claim = stage.source.signature.claim ∧ stage.source.signature.output = .tuple [] ∧
      text.relation.signature.result = .bool ∧ claim.isData (fun _ => false) = true ∧
      witness.isData (fun _ => false) = true ∧
      (∀ key ∈ text.hearer.signature.interface.keys, key ∈ [Core.coin.key, Core.receive.key]) ∧
      text.decision.signature.interface.keys = [] := by
  unfold stageShape at shape
  split at shape
  case h_2 => cases shape
  next stage claim witness stages parameters =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨counted, sized⟩, alike⟩, output⟩, boolean⟩, data⟩, dataW⟩, hears⟩, silent⟩ :=
    shape
  exact ⟨stage, claim, witness, stages, parameters, counted, sized, alike, output, boolean, data,
    dataW, hears, silent⟩

/-- A record that passes the check for soundness passes the check of the form. -/
theorem stageShape_of_lineReady (ok : lineReady catalogue provers text naturals = true) :
    stageShape text naturals = true := by
  rw [lineReady, Bool.and_eq_true] at ok
  obtain ⟨-, rest⟩ := ok
  split at rest
  · simp only [Bool.and_eq_true] at rest
    exact rest.1.2
  · cases rest

/-- **The facts of a record's scheme that passes the check**, at the table that the catalogue
means by its choices and at the deployment that it makes of them. -/
theorem facts_of_lineReady
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (ok : lineReady catalogue provers text naturals = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    (typed : parametersAt text.relation naturals = [claim, witness]) :
    ∃ (table : OracleTable v ByteArray (Seed (slotOf text.choices) (text.capacity naturals)))
      (stage : ResolvedDescription), table.assembly = a ∧
      table.charge = queriesOf text.choices ∧ text.stages = [stage] ∧
      LineDeployed (catalogue.deployment provers text.choices (text.capacity naturals)) table
        (text.checkedAt naturals) (purposeOf text.choices) text.choices.format stage text.hearer
        text.decision claim witness ∧
      claim.isData = true ∧ whole.RunsAt catalogue claim a ∧
      (text.checkedAt naturals).GeneratedVerifier v
        (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier
          ⟨claim, .bytes, witness⟩ ∧
      (provers.find? (·.record.name = record.name) = some proving →
        ∀ {speaker : Resolved}, (text.checkedAt naturals).speaker v = some speaker →
        (text.checkedAt naturals).prover v
            (catalogue.deployment provers text.choices (text.capacity naturals)) =
          lineProver (purposeOf text.choices) text.choices.format (slotOf text.choices)
            (text.capacity naturals) stage.source.signature speaker) ∧
      (∀ stated, ((valueInteraction a.model.interpretation text.hearer text.decision naturals
        claim).hearing stated).blocksAtMost (blocks text naturals)) ∧
      ∀ stated, ((valueInteraction a.model.interpretation text.hearer text.decision naturals
        claim).hearing stated).permits (fun type =>
          slotSupports a.model.interpretation (slotOf text.choices) type = true)
          (text.capacity naturals) := by
  obtain ⟨formed, chosen, wide, same, v', a', means', verifies, -, admitted, -⟩ :=
    Scheme.of_made made
  obtain ⟨rfl, equal⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain rfl := eq_of_heq equal
  unfold lineReady at ok
  rw [made, means] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨over, ⟨⟨⟨alone, rightly⟩, runs⟩, shape⟩, fits⟩ := ok
  obtain ⟨table, rfl, charge, installed⟩ := lineTable_of_assembly carried over means
  unfold numbersFit at fits
  obtain ⟨stage, claimTy, witnessTy, stages, parameters, counted, sized, alike, output, boolean,
    data, dataW, hears, silent⟩ := of_stageShape shape
  simp only [stages, parameters] at fits
  obtain ⟨final, ending, heard, decided, -⟩ := Scheme.programs_of_made made means
  rw [stages, List.getLast?_singleton] at ending
  obtain rfl := Option.some.inj ending
  simp only [Bool.and_eq_true] at fits
  obtain ⟨coined, valued⟩ := fits
  have last : (text.checkedAt naturals).claimStage = some stage := by
    simp [CheckedScheme.claimStage, Scheme.checkedAt, stages]
  have bare : (text.checkedAt naturals).setupStage = none := by
    simp [CheckedScheme.setupStage, Scheme.checkedAt, stages]
  have both : [claimTy.eval naturals [] [], witnessTy.eval naturals [] []] =
      [claim, witness] := by
    rw [← typed, parametersAt, parameters]
    rfl
  obtain ⟨rfl, rest⟩ := List.cons.inj both
  obtain ⟨rfl, -⟩ := List.cons.inj rest
  have heard' : (text.checkedAt naturals).hearer v = some text.hearer := by
    rw [CheckedScheme.hearer, last]
    exact heard
  have decided' : (text.checkedAt naturals).decision v = some text.decision := by
    rw [CheckedScheme.decision, last]
    exact decided
  have placed : (text.choices.all.mapM (catalogue.place (text.capacity naturals))).isSome =
      true := by
    obtain ⟨units, here, -⟩ := Catalogue.exists_together means
    rw [here]
    rfl
  have parts := admitted
  simp only [CheckedScheme.admitted, Bool.and_eq_true] at parts
  have checked : stage.checked v = true := by
    have one := List.all_eq_true.mp parts.1.1.1.1.1.1.1.2 stage
      (by change stage ∈ text.stages; rw [stages]; exact List.mem_singleton_self _)
    simp only [CheckedScheme.stageAdmitted, Bool.and_eq_true] at one
    exact one.1.1
  have free : whole.verifier.stopFree = true := by
    have any := parts.2
    rw [verifies] at any
    simp only [Option.any, CheckedScheme.programAdmitted, Bool.and_eq_true] at any
    exact any.2
  have isData := isData_eval_closed data naturals
  have line : LineDeployed (catalogue.deployment provers text.choices (text.capacity naturals))
      table (text.checkedAt naturals) (purposeOf text.choices) text.choices.format stage
      text.hearer text.decision (claimTy.eval naturals [] []) (witnessTy.eval naturals [] []) :=
    { table := installed, bare, last, counted
      generated := (verifier_of_overLine carried over placed bare last decided' heard').trans
        (congrArg (fun count => some (lineEntry _ _ _ _ _ _ count _ _)) counted)
      heard := heard', decided := decided'
      typed := congrArg (fun type : Ty => type.eval naturals [] []) alike
      gives := (congrArg (fun type : Ty => type.eval naturals [] []) output).trans rfl
      relation := ⟨typed, (congrArg (fun type : Ty => type.eval naturals [] []) boolean).trans rfl,
        by simp only [GroundTy.isDataAll, isData, isData_eval_closed dataW naturals,
          Bool.and_self], hasValue_of_valuedAt valued⟩
      hears := hears, quiet := silent }
  have generated := Option.some.inj (verifies.symm.trans line.generated) ▸ line.verifier
  have stageHears : Source.StageHears v stage text.hearer naturals :=
    ⟨checked, heard, sized.symm⟩
  obtain ⟨demand, demanded⟩ : ∃ demand, stage.demand naturals = some demand := by
    cases demanded : stage.demand naturals with
    | none => rw [demanded] at coined; cases coined
    | some demand => exact ⟨demand, rfl⟩
  rw [demanded, Option.any_some] at coined
  have widest : text.capacity naturals = demand.widest := by
    have needed : (text.checkedAt naturals).needs = some (demand.widest, demand.types) := by
      rw [CheckedScheme.needs, last]
      exact congrArg (Option.map _) demanded
    rw [Scheme.capacity, needed]
    rfl
  obtain ⟨-, folded⟩ := Option.ite_none_right_eq_some.mp demanded
  refine ⟨table, stage, rfl, charge, stages, line, isData,
    .of_generated formed (by rw [chosen, wide]; exact means) generated alone rightly free same
      runs, generated,
    fun listed => fun spoke =>
      prover_of_overLine carried over placed bare last decided' listed spoke,
    fun stated => ?_, fun stated => stageHears.permits _ folded widest.ge
      (List.all_eq_true.mp coined) _⟩
  cases folded : stage.tally Source.blockTally naturals (0, false) with
  | none =>
    have counted := stageHears.tally_isSome Source.blockTally_refusesNothing (0, false)
    rw [folded] at counted
    cases counted
  | some last =>
    have counts : blocks text naturals = Source.blocksOf last := by
      simp [blocks, stages, folded]
    rw [counts]
    exact stageHears.blocks _ folded _

/-- **The program of the roles that speak of a record that makes an instance** is what the scheme
at the naturals has at the vocabulary that the catalogue means. -/
theorem speaker_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩) :
    (text.checkedAt naturals).speaker v = some text.speaker := by
  obtain ⟨stage, ending, -, -, spoke⟩ := Scheme.programs_of_made made means
  rw [CheckedScheme.speaker, show (text.checkedAt naturals).claimStage = some stage from ending]
  exact spoke

/-- **Soundness of the instance of a record's scheme over the line alone.** The record passes the
check, its goal is one of soundness with no algorithm, the author argues at whatever assembly the
catalogue means, and the bound, which is the value of the goal's error, is at least the chance at
each block for each query of the hash and each block, over the ratio of a slot. -/
theorem sound_of_record
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (position : Fin text.goals.length)
    (ok : (lineReady catalogue provers text naturals &&
      plainGoal text.goals[position] Property.soundness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (typed : parametersAt text.relation naturals = [claim, witness])
    {types : Carriers} {relation : Relates types claim witness} {largest : ENNReal}
    (argued : ∀ {v : Vocabulary} {a : Assembly v},
      catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
        [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
          Argues text naturals a.model relation largest)
    {bound : Budget → ENNReal}
    (valued : ∀ budget, errorAt naturals budget [] text.goals[position].error =
      some (bound budget))
    (enough : ∀ budget, ((budget (queriesOf text.choices) + blocks text naturals : Nat) : ENNReal) *
      (slotRatio (slotOf text.choices) ^ text.capacity naturals * largest) ≤ bound budget)
    (unrelated : ∃ stated, ∀ known, ¬ relation stated known) (small : bound (fun _ => 0) < 1) :
    whole.Sound catalogue types claim witness relation bound := by
  obtain ⟨shut, goal⟩ := Bool.and_eq_true_iff.mp ok
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, -, -, same, v, a, means, -⟩ := Scheme.of_made made
  have readsBack := (Catalogue.formats_of_assembly means text.choices.format).1
  obtain ⟨table, stage, rfl, charge, -, line, data, runs, generated, -, blocked, -⟩ :=
    facts_of_lineReady carried shut made means typed
  let samplers : ∀ type, SampleableType (CoinOf table.assembly.model.interpretation type) :=
    table.assembly.sampling.uniform
  have argument := argued means
  exact .of_goal runs rfl generated same argument.computes
    (goal_of_line table (text.checkedAt naturals) position goal.1.1 goal.1.2 goal.2 line
      (writeValue_injective _ _ readsBack data) argument.valid argument.record
      (blocks text naturals) blocked largest argument.below argument.related
      (fun budget => ⟨_, valued budget, by rw [charge]; exact enough budget⟩))
    goal.1.1 goal.2 valued unrelated small

/-- **A program that speaks and asks no sample is itself at every tape**, where the record passes
the check for completeness: an author of such a record argues about the program, with no tape. -/
theorem resolved_of_lineProves (proving : lineProves catalogue provers text naturals = true)
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    (quiet : Core.sample.key ∉ text.speaker.signature.interface.keys) (I : Interpretation v)
    (given : List Nat) (arguments : List (Val I.carrier)) (tape : Tape I) :
    resolved I tape (Demonstrandum.meaning I text.speaker given arguments) =
      Demonstrandum.meaning I text.speaker given arguments := by
  cases made : text.made naturals catalogue provers with
  | none => simp [lineProves, made] at proving
  | some pair =>
    obtain ⟨whole, prover⟩ := pair
    exact resolved_of_only quiet
      (CheckedScheme.speaker_only I (speaker_of_made made means) given arguments) tape

/-- **Completeness of the instance of a record's scheme over the line alone, with its prover.** The
record passes both checks, its goal is one of completeness with no algorithm, and the author argues
at whatever assembly the catalogue means. -/
theorem complete_of_record
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (position : Fin text.goals.length)
    (ok : (lineReady catalogue provers text naturals &&
      lineProves catalogue provers text naturals &&
      plainGoal text.goals[position] Property.completeness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (typed : parametersAt text.relation naturals = [claim, witness])
    {types : Carriers} {relation : Relates types claim witness}
    (honest : ∀ {v : Vocabulary} {a : Assembly v},
      catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
        [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
          Honest text naturals a.model relation)
    {bound : Budget → ENNReal}
    (valued : ∀ budget, errorAt naturals budget [] text.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (small : bound (fun _ => 0) < 1) :
    whole.Complete catalogue prover types claim witness relation bound := by
  obtain ⟨both, goal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨shut, proving⟩ := Bool.and_eq_true_iff.mp both
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, -, -, same, v, a, means, -, proves, -⟩ := Scheme.of_made made
  have readsBack := (Catalogue.formats_of_assembly means text.choices.format).1
  unfold lineProves at proving
  rw [made, means] at proving
  simp only [Bool.and_eq_true] at proving
  obtain ⟨running, shape⟩ := proving
  have apart : prover.alone = true := CheckedScheme.deployed_alone made
  have spoke := speaker_of_made made means
  obtain ⟨table, stage, rfl, charge, stages, line, data, runs, generated, sender, -, permitted⟩ :=
    facts_of_lineReady carried shut made means typed
  split at shape
  case h_2 => cases shape
  next claimTy witnessTy saidTy knownTy parameters shaped =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at shape
  obtain ⟨⟨alike, valuedW⟩, sends⟩ := shape
  have both : [claimTy.eval naturals [] [], witnessTy.eval naturals [] []] =
      [claim, witness] := by
    rw [← typed, parametersAt, parameters]
    rfl
  obtain ⟨-, rest⟩ := List.cons.inj both
  obtain ⟨rfl, -⟩ := List.cons.inj rest
  have proved : LineProved (catalogue.deployment provers text.choices (text.capacity naturals))
      table (text.checkedAt naturals) (purposeOf text.choices) text.choices.format stage
      text.hearer text.decision text.speaker saidTy knownTy claim
      (witnessTy.eval naturals [] []) :=
    { toLineDeployed := line, spoke, made := sender listed spoke, offline := rfl, shaped
      known := congrArg (fun type : Ty => type.eval naturals [] []) alike
      valued := hasValue_of_valuedAt valuedW, sends := sends }
  have programs : (text.checkedAt naturals).GeneratedProver v
      (catalogue.deployment provers text.choices (text.capacity naturals)) whole.verifier prover
      ⟨claim, .bytes, witnessTy.eval naturals [] []⟩ :=
    { bare := line.bare, generated := generated.generated, proving := proves
      offline := proved.prover.offline, convention := proved.prover.convention }
  let samplers : ∀ type, SampleableType (CoinOf table.assembly.model.interpretation type) :=
    table.assembly.sampling.uniform
  have argument := honest means
  have counts : text.roles = stage.source.signature.roles.length := by
    simp [Scheme.roles, stages]
  have passes := argument.passes
  rw [counts] at passes
  exact .of_goal runs rfl programs same apart running argument.computes
    (complete_of_line table (text.checkedAt naturals) position goal.1.1 goal.1.2 goal.2 proved
      passes
      (fun _ _ _ _ message _ => readsBack_of_formats readsBack message) permitted
      (fun budget => ⟨_, valued budget⟩))
    goal.1.1 goal.2 valued related small

/-- **The goal of soundness of a record is published of its instance**, whatever the prover is: the
goal at the position, of the record's own relation, at the instance and the naturals that the
record is made at. -/
theorem published_sound
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (position : Fin text.goals.length)
    (ok : (lineReady catalogue provers text naturals &&
      plainGoal text.goals[position] Property.soundness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (typed : parametersAt text.relation naturals = [claim, witness])
    {types : Carriers} {relation : Relates types claim witness} {largest : ENNReal}
    (argued : ∀ {v : Vocabulary} {a : Assembly v},
      catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
        [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
          Argues text naturals a.model relation largest)
    {bound : Budget → ENNReal}
    (valued : ∀ budget, errorAt naturals budget [] text.goals[position].error =
      some (bound budget))
    (enough : ∀ budget, ((budget (queriesOf text.choices) + blocks text naturals : Nat) : ENNReal) *
      (slotRatio (slotOf text.choices) ^ text.capacity naturals * largest) ≤ bound budget)
    (unrelated : ∃ stated, ∀ known, ¬ relation stated known) (small : bound (fun _ => 0) < 1)
    (other : Resolved) :
    GoalPublished catalogue whole other text.relation text.goals[position] := by
  have goal := (Bool.and_eq_true_iff.mp ok).2
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, chosen, wide, same, v, a, means, -⟩ := Scheme.of_made made
  let samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type) :=
    a.sampling.uniform
  exact (GoalPublished.sound_iff goal.1.1 goal.2 (by rw [chosen, wide]; exact means)
    (by rw [same]; exact typed) (by rw [same]; exact (argued means).computes)
    (by rw [same]; exact valued)).mpr
    (sound_of_record carried position ok made typed argued valued enough unrelated small)

/-- **The goal of completeness of a record is published of its instance and its prover**: the goal
at the position, of the record's own relation, at the instance, the prover and the naturals that
the record is made at. -/
theorem published_complete
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (position : Fin text.goals.length)
    (ok : (lineReady catalogue provers text naturals &&
      lineProves catalogue provers text naturals &&
      plainGoal text.goals[position] Property.completeness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (typed : parametersAt text.relation naturals = [claim, witness])
    {types : Carriers} {relation : Relates types claim witness}
    (honest : ∀ {v : Vocabulary} {a : Assembly v},
      catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩ →
        [∀ type, SampleableType (CoinOf a.model.interpretation type)] →
          Honest text naturals a.model relation)
    {bound : Budget → ENNReal}
    (valued : ∀ budget, errorAt naturals budget [] text.goals[position].error =
      some (bound budget))
    (related : ∃ stated known, relation stated known) (small : bound (fun _ => 0) < 1) :
    GoalPublished catalogue whole prover text.relation text.goals[position] := by
  have goal := (Bool.and_eq_true_iff.mp ok).2
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, chosen, wide, same, v, a, means, -⟩ := Scheme.of_made made
  let samplers : ∀ type, SampleableType (CoinOf a.model.interpretation type) :=
    a.sampling.uniform
  exact (GoalPublished.complete_iff goal.1.1 goal.2 (by rw [chosen, wide]; exact means)
    (by rw [same]; exact typed) (by rw [same]; exact (honest means).computes)
    (by rw [same]; exact valued)).mpr
    (complete_of_record carried listed position ok made typed honest valued related small)

end

end QuodSchemes.OverLine
