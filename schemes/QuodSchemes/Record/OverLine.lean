module

public import QuodSchemes.Record.Placed
public import QuodSchemes.Record.Instance
public import Demonstrandum.Publication.Goal
public import Demonstrandum.Bridge.Goal.Route
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Bridge.World.Total
public import Demonstrandum.Semantics.Format
public import Demonstrandum.Semantics.Types.Facts
public import Demonstrandum.Source.Tally.Bounds
import Demonstrandum.Bridge.World.Declared
import QuodLibrary.Transport.Types

/-!
# What is published of a record's scheme over the line alone

A text says a scheme as one record. Where its deployment is over the line with no commitment
(`overLine`), that it makes an instance at a catalogue and what makes provers beside it
(`Quod.Datum.Scheme.made`) and the argument of its author give what is published of the instance:
soundness (`sound_of_record`) and completeness (`complete_of_record`), and so the goals of the
record (`published_sound`, `published_complete`). Nothing is given beside the record: the instance,
its prover, the slot, the capacity and the number of blocks are functions of it. Completeness asks
two things more of the program that speaks (`lineProves`), and that what makes provers holds the
line's unit under its name.

The author argues at whatever assembly the catalogue means by the choices and however its coins are
drawn, about the hearer, the decision and the program that speaks of the record's last protocol:
that the relation computes the published one, and a record of soundness round by round for the
claims that have a witness (`Argues`), or that an honest run passes (`Honest`).

**Nothing is decided of the instance or of what the catalogue means.** Making the instance has
checked the record and its programs, and each thing that the theorems ask of them follows from it:

- the record has one protocol, which stands at the naturals, and the verifier and the prover are
  made of the programs that projection gives of it (`Quod.Datum.Scheme.stage_of_made`,
  `protocol_of_made`);
- the relation is one of its claim, which is data and has a value, and gives a Boolean; since it is
  checked code where no kind of oracle message is declared, its witness is data
  (`typed_of_overLine`);
- the hearer draws coins and receives, and the decision asks nothing, since the line's verifier
  has a place for no more (`QuodLibrary.Transport.asks_of_lineEntry`);
- the model runs both programs (`runsAt_of_made`, `runsProver_of_made`).

**That a slot has room for each coin** follows where what makes provers holds the line's unit under
its name (`deployed_of_overLine`), as completeness asks. Making the instance takes the word of what
makes provers for which coins are drawn, and the line's own unit says what the line does. Soundness
does not ask it: beside another unit, whose word is false, a record can make an instance whose slot
has no room for a coin of the verifier. There the theorem says little, since the verifier rejects
where it comes to such a coin.
-/

namespace QuodSchemes.OverLine

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp

@[expose] public section

/-- The number of blocks of coins that the last protocol of a record draws at static naturals; zero
where it does not stand at them. -/
def blocks (text : Scheme) (naturals : List Nat) : Nat :=
  ((text.stages.getLast?.bind fun stage =>
    stage.tally Source.blockTally naturals (0, false)).map Source.blocksOf).getD 0

/-- **What is decided of the program that speaks, for a goal of completeness**: it takes a witness
of the relation's type, and it says, hears a coin and samples, and does nothing else. Making the
instance checks neither: it compares the claim of the relation with the protocol's and not the
witness, and it leaves what else a prover asks to the caller. -/
def lineProves (text : Scheme) : Bool :=
  match text.relation.signature.parameters, text.speaker.signature.parameters with
  | [_, witness], [_, known] =>
    decide (witness = known) &&
      text.speaker.signature.interface.keys.all
        ([Core.send.key, Core.getCoin.key, Core.sample.key].contains ·)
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

section

variable (carried : catalogue.find? (·.record.name = record.name) = some unit)
  (over : overLine catalogue text.choices = true)
  (made : text.made naturals catalogue provers = some (whole, prover))
  (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
  (takes : parametersAt text.relation naturals = [claim, witness])
include carried over made means takes

/-- **The relation of a record over the line alone** is typed as the games read it: the deployment
declares no kind of oracle message, so the witness is data. -/
theorem typed_of_overLine : (text.checkedAt naturals).RelationTyped claim witness := by
  refine Scheme.typed_of_made (carrier_of_overLine over) made means carried takes ?_
  obtain ⟨-, -, -, -, v', a', means', -, -, admitted, -⟩ := Scheme.of_made made
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  simp only [CheckedScheme.admitted, CheckedScheme.relationShaped, Bool.and_eq_true] at admitted
  have related := admitted.1.1.2
  split at related
  case h_2 => cases related
  simp only [Bool.and_eq_true] at related
  exact Resolved.isData_of_checked (kinds_of_overLine over means) related.1.1.1.1
    (given := naturals) (show _ ∈ parametersAt text.relation naturals by simp [takes])

/-- **A record over the line alone that makes an instance is deployed over the line**: at the table
that the catalogue means by its choices, its scheme is one of the line around its programs, and what
its hearer draws of each claim is in as many blocks as are counted, each within the capacity and of
types that a slot supports where what makes provers has the line's unit under its name. -/
theorem deployed_of_overLine :
    ∃ (table : OracleTable v ByteArray (Seed (slotOf text.choices) (text.capacity naturals)))
      (stage : ResolvedDescription), table.assembly = a ∧
      table.charge = queriesOf text.choices ∧ text.stages = [stage] ∧
      LineDeployed (catalogue.deployment provers text.choices (text.capacity naturals)) table
        (text.checkedAt naturals) (purposeOf text.choices) text.choices.format stage text.hearer
        text.decision claim witness ∧
      (∀ stated, ((valueInteraction a.model.interpretation text.hearer text.decision naturals
        claim).hearing stated).blocksAtMost (blocks text naturals)) ∧
      (provers.find? (·.record.name = record.name) = some proving →
        (text.checkedAt naturals).prover v
            (catalogue.deployment provers text.choices (text.capacity naturals)) =
          lineProver (purposeOf text.choices) text.choices.format (slotOf text.choices)
            (text.capacity naturals) stage.source.signature text.speaker ∧
        ∀ stated, ((valueInteraction a.model.interpretation text.hearer text.decision naturals
          claim).hearing stated).permits (fun type =>
            slotSupports a.model.interpretation (slotOf text.choices) type = true)
            (text.capacity naturals)) := by
  have typed := typed_of_overLine carried over made means takes
  obtain ⟨table, rfl, charge, installed⟩ := lineTable_of_assembly carried over means
  obtain ⟨stage, one⟩ := Scheme.stage_of_made made
  obtain ⟨heard, decided, spoke, counted, sized⟩ := Scheme.protocol_of_made made means one
  obtain ⟨-, -, -, -, v', a', means', -, -, admitted, drawn⟩ := Scheme.of_made made
  obtain ⟨rfl, equal⟩ := Sigma.mk.inj_iff.mp (Option.some.inj (means.symm.trans means'))
  obtain rfl := eq_of_heq equal
  have last : (text.checkedAt naturals).claimStage = some stage := by
    simp [CheckedScheme.claimStage, Scheme.checkedAt, one]
  have bare : (text.checkedAt naturals).setupStage = none := by
    simp [CheckedScheme.setupStage, Scheme.checkedAt, one]
  have decided' : (text.checkedAt naturals).decision v = some text.decision := by
    rw [CheckedScheme.decision, last]
    exact decided
  have heard' : (text.checkedAt naturals).hearer v = some text.hearer := by
    rw [CheckedScheme.hearer, last]
    exact heard
  have spoke' : (text.checkedAt naturals).speaker v = some text.speaker := by
    rw [CheckedScheme.speaker, last]
    exact spoke
  have placed : (text.choices.all.mapM (catalogue.place (text.capacity naturals))).isSome =
      true := by
    obtain ⟨units, here, -⟩ := Catalogue.exists_together means
    rw [here]
    rfl
  have generated := verifier_of_overLine (provers := provers) carried over placed bare last
    decided' heard'
  simp only [CheckedScheme.admitted, CheckedScheme.claimShaped, last, generated, Option.any,
    CheckedScheme.programAdmitted, Bool.and_eq_true, List.all_eq_true] at admitted
  obtain ⟨hears, quiet⟩ := asks_of_lineEntry admitted.2.1
  have stageHears : Source.StageHears v stage text.hearer naturals := by
    have own := admitted.1.1.1.1.1.1.1.2 stage
      (by change stage ∈ text.stages; rw [one]; exact List.mem_singleton_self _)
    simp only [CheckedScheme.stageAdmitted, Bool.and_eq_true] at own
    exact ⟨own.1.1, heard, sized⟩
  refine ⟨table, stage, rfl, charge, one,
    { table := installed, bare, last, counted
      generated := generated.trans
        (congrArg (fun count => some (lineEntry _ _ _ _ _ _ count _ _)) counted)
      heard := heard', decided := decided'
      typed := (Scheme.relation_of_made made one takes).1
      gives := GroundTy.eq_of_same _ _ admitted.1.1.1.1.2.2
      relation := typed, hears := hears, quiet := quiet },
    fun stated => ?_, fun listed => ⟨prover_of_overLine carried over placed bare last decided'
      listed spoke', fun stated => ?_⟩⟩
  · obtain ⟨final, folded⟩ := Option.isSome_iff_exists.mp
      (stageHears.tally_isSome Source.blockTally_refusesNothing (0, false))
    rw [show blocks text naturals = Source.blocksOf final by simp [blocks, one, folded]]
    exact stageHears.blocks _ folded _
  · obtain ⟨transport, line, named, slot, plain⟩ := transport_of_overLine carried over placed
    unfold CheckedScheme.coinsDrawn at drawn
    split at drawn
    case h_2 => cases drawn
    next widest types needed =>
    have wide : text.capacity naturals = widest := by simp [Scheme.capacity, needed]
    rw [CheckedScheme.needs, last, Option.bind_some] at needed
    obtain ⟨demand, demanded, same⟩ := Option.map_eq_some_iff.mp needed
    cases same
    rw [deployment_of_line carried line named slot placed plain listed] at drawn
    exact stageHears.permits _ (Option.ite_none_right_eq_some.mp demanded).2 wide.ge
      (List.all_eq_true.mp drawn) _

end

/-- **Soundness of the instance of a record's scheme over the line alone.** The deployment is over
the line alone, the goal is one of soundness with no algorithm, the author argues at whatever
assembly the catalogue means, and the bound, which is the value of the goal's error, is at least the
chance at each block for each query of the hash and each block, over the ratio of a slot. -/
theorem sound_of_record
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (position : Fin text.goals.length)
    (ok : (overLine catalogue text.choices &&
      plainGoal text.goals[position] Property.soundness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (takes : parametersAt text.relation naturals = [claim, witness])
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
  obtain ⟨over, goal⟩ := Bool.and_eq_true_iff.mp ok
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, -, -, same, v, a, means, -⟩ := Scheme.of_made made
  have readsBack := (Catalogue.formats_of_assembly means text.choices.format).1
  have typed := typed_of_overLine carried over made means takes
  have carrier := carrier_of_overLine over
  have runs := Scheme.runsAt_of_made carrier made means carried typed
  have generated := Scheme.verifier_of_made carrier made means carried typed
  have data := (Bool.and_eq_true_iff.mp typed.data).1
  obtain ⟨table, stage, rfl, charge, -, line, blocked, -⟩ :=
    deployed_of_overLine carried over made means takes
  let samplers : ∀ type, SampleableType (CoinOf table.assembly.model.interpretation type) :=
    table.assembly.sampling.uniform
  have argument := argued means
  exact .of_goal runs rfl generated same argument.computes
    (goal_of_line table (text.checkedAt naturals) position goal.1.1 goal.1.2 goal.2 line
      (writeValue_injective _ _ readsBack data) argument.valid argument.record
      (blocks text naturals) blocked largest argument.below argument.related
      (fun budget => ⟨_, valued budget, by rw [charge]; exact enough budget⟩))
    goal.1.1 goal.2 valued unrelated small

/-- **A program that speaks and asks no sample is itself at every tape**, where the record makes an
instance: an author of such a record argues about the program, with no tape. -/
theorem resolved_of_made (made : text.made naturals catalogue provers = some (whole, prover))
    (means : catalogue.assembly text.choices (text.capacity naturals) = some ⟨v, a⟩)
    (quiet : Core.sample.key ∉ text.speaker.signature.interface.keys) (I : Interpretation v)
    (given : List Nat) (arguments : List (Val I.carrier)) (tape : Tape I) :
    resolved I tape (Demonstrandum.meaning I text.speaker given arguments) =
      Demonstrandum.meaning I text.speaker given arguments := by
  obtain ⟨stage, one⟩ := Scheme.stage_of_made made
  exact resolved_of_only quiet (ResolvedDescription.roleProgram_only I
    (Scheme.protocol_of_made made means one).2.2.1 given arguments) tape

/-- **Completeness of the instance of a record's scheme over the line alone, with its prover.** The
deployment is over the line alone, the program that speaks takes a witness of the relation and asks
nothing beside its messages and samples, the goal is one of completeness with no algorithm, and the
author argues at whatever assembly the catalogue means. -/
theorem complete_of_record
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (position : Fin text.goals.length)
    (ok : (overLine catalogue text.choices && lineProves text &&
      plainGoal text.goals[position] Property.completeness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (takes : parametersAt text.relation naturals = [claim, witness])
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
  obtain ⟨over, proving⟩ := Bool.and_eq_true_iff.mp both
  simp only [plainGoal, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at goal
  obtain ⟨-, -, -, same, v, a, means, -, proves, admitted, -⟩ := Scheme.of_made made
  have readsBack := (Catalogue.formats_of_assembly means text.choices.format).1
  have typed := typed_of_overLine carried over made means takes
  have carrier := carrier_of_overLine over
  have runs := Scheme.runsAt_of_made carrier made means carried typed
  have generated := Scheme.verifier_of_made carrier made means carried typed
  have running := Scheme.runsProver_of_made carrier made means listed
  obtain ⟨table, stage, rfl, charge, stages, line, -, sender⟩ :=
    deployed_of_overLine carried over made means takes
  obtain ⟨sender, permitted⟩ := sender listed
  have spoke : (text.checkedAt naturals).speaker v = some text.speaker := by
    rw [CheckedScheme.speaker, line.last]
    exact (Scheme.protocol_of_made made means stages).2.2.1
  unfold lineProves at proving
  split at proving
  case h_2 => cases proving
  next claimTy witnessTy saidTy knownTy parameters shaped =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
    at proving
  obtain ⟨rfl, sends⟩ := proving
  simp only [CheckedScheme.admitted, proves, Option.all, CheckedScheme.programAdmitted,
    Bool.and_eq_true] at admitted
  obtain ⟨_, _, taken, inhabited⟩ := witness_of_proves (whole := v) (uses := [])
    (decision := text.decision) (sender.symm.trans proves) admitted.1.2.1
  cases shaped.symm.trans taken
  have both : [claimTy.eval naturals [] [], witnessTy.eval naturals [] []] =
      [claim, witness] := by
    rw [← takes, parametersAt, parameters]
    rfl
  obtain ⟨-, rest⟩ := List.cons.inj both
  obtain ⟨rfl, -⟩ := List.cons.inj rest
  have proved : LineProved (catalogue.deployment provers text.choices (text.capacity naturals))
      table (text.checkedAt naturals) (purposeOf text.choices) text.choices.format stage
      text.hearer text.decision text.speaker saidTy witnessTy claim
      (witnessTy.eval naturals [] []) :=
    { toLineDeployed := line, spoke, made := sender, offline := rfl, shaped, known := rfl
      valued := hasValue_eval _ naturals [] (fun _ none => by cases none) witnessTy [] inhabited
      sends := sends }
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
  exact .of_goal runs rfl programs same (CheckedScheme.deployed_alone made) running
    argument.computes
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
    (ok : (overLine catalogue text.choices &&
      plainGoal text.goals[position] Property.soundness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (takes : parametersAt text.relation naturals = [claim, witness])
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
    (by rw [same]; exact takes) (by rw [same]; exact (argued means).computes)
    (by rw [same]; exact valued)).mpr
    (sound_of_record carried position ok made takes argued valued enough unrelated small)

/-- **The goal of completeness of a record is published of its instance and its prover**: the goal
at the position, of the record's own relation, at the instance, the prover and the naturals that
the record is made at. -/
theorem published_complete
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (position : Fin text.goals.length)
    (ok : (overLine catalogue text.choices && lineProves text &&
      plainGoal text.goals[position] Property.completeness) = true)
    (made : text.made naturals catalogue provers = some (whole, prover))
    (takes : parametersAt text.relation naturals = [claim, witness])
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
    (by rw [same]; exact takes) (by rw [same]; exact (honest means).computes)
    (by rw [same]; exact valued)).mpr
    (complete_of_record carried listed position ok made takes honest valued related small)

end

end QuodSchemes.OverLine
