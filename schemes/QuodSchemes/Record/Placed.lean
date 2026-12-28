module

public import QuodLibrary.Transport.Chosen
public import QuodLibrary.Transport.Complete
public import Demonstrandum.Statement.Published.Scheme
public import Demonstrandum.Publication.Services

/-!
# The line where a catalogue places it

A catalogue that holds the line's unit under its name means, by a deployment over the line with no
commitment, an assembly whose one service is the hash of the line, where no other unit that the
deployment uses counts a class of queries. That assembly is a table of the line with the unit
installed (`lineTable_of_assembly`). So the laws of a scheme over the line hold at what the
catalogue means, with no assembly of the scheme's own beside it.

The deployment that the catalogue makes of the choices (`Demonstrandum.Catalogue.deployment`) gives
a scheme the verifier of the line around the programs that projection gives
(`verifier_of_overLine`), and the prover of the line where what makes provers beside the catalogue
holds the line's unit under its name (`prover_of_overLine`). The purpose and the format are those of
the choices, and the slot is the one number that the use of the transport takes: the unit is placed
at no other list of arguments.
-/

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum QuodLibrary.Transport

@[expose] public section

/-- Whether a use is of a unit of the catalogue that counts no class of queries. Such a unit has no
service. -/
def countsNothing (catalogue : Catalogue) (use : UnitUse) : Bool :=
  (catalogue.find? (·.record.name = use.unit)).all (·.record.classes.isEmpty)

/-- **Whether choices are over the line alone**, at a catalogue: the unit that carries has the name
of the line's, nothing is committed to, and no other use is of a unit that counts a class of
queries. -/
def overLine (catalogue : Catalogue) (choices : DeploymentChoices) : Bool :=
  decide (choices.carrier.transport?.map (·.unit) = some record.name) &&
    choices.commitments.isEmpty && choices.uses.all (countsNothing catalogue)

/-- The bytes of a slot that choices over the line give: the one number of the transport. -/
def slotOf (choices : DeploymentChoices) : Nat :=
  match choices.carrier with
  | .line _ transport => transport.arguments.headD 0
  | _ => 0

/-- The purpose that choices over a line give. -/
def purposeOf (choices : DeploymentChoices) : List UInt8 :=
  match choices.carrier with
  | .line purpose _ => purpose
  | _ => []

/-- The class of the queries of the hash of the line, under the key of the transport's use. -/
def queriesOf (choices : DeploymentChoices) : Key :=
  match choices.carrier with
  | .line _ transport => transport.key.counted hashClass
  | _ => hashClass

end

public section

variable {catalogue : Catalogue} {capacity : Nat} {choices : DeploymentChoices}

/-- Choices over the line alone are carried by the line's unit. -/
theorem carrier_of_overLine (over : overLine catalogue choices = true) :
    choices.carrier.transport?.map (·.unit) = some record.name := by
  simp only [overLine, Bool.and_eq_true, decide_eq_true_eq] at over
  exact over.1.1

/-- What choices over the line alone are. -/
theorem of_overLine (over : overLine catalogue choices = true) :
    ∃ transport, choices.carrier = .line (purposeOf choices) transport ∧
      transport.unit = record.name ∧ queriesOf choices = transport.key.counted hashClass ∧
      choices.commitments = [] ∧ choices.uses.all (countsNothing catalogue) = true ∧
      choices.all = transport :: choices.uses := by
  have carries := carrier_of_overLine over
  simp only [overLine, Bool.and_eq_true, List.isEmpty_iff] at over
  obtain ⟨⟨-, plain⟩, silent⟩ := over
  cases carried : choices.carrier with
  | transcript | channel => rw [carried] at carries; cases carries
  | line purpose transport =>
    rw [carried] at carries
    refine ⟨transport, by simp [purposeOf, carried], Option.some.inj carries,
      by simp [queriesOf, carried], plain, silent, ?_⟩
    simp [DeploymentChoices.all, DeploymentChoices.parts, carried, plain, Carrier.transport?,
      Function.comp_def]

/-- The transport of choices over the line takes one number, the bytes of a slot, where the
catalogue places it: the line's unit has a meaning at no other list of arguments. -/
theorem slot_of_placed (carried : catalogue.find? (·.record.name = record.name) = some unit)
    {transport : UnitUse} (carrier : choices.carrier = .line (purposeOf choices) transport)
    (named : transport.unit = record.name) {supplied : PlacedUnit}
    (placed : catalogue.place capacity transport = some supplied) :
    transport.arguments = [slotOf choices] ∧
      supplied = QuodLibrary.Transport.placed (slotOf choices) capacity transport.key := by
  rw [Catalogue.place, named, carried, Option.bind_some] at placed
  obtain ⟨width, given, -, rfl⟩ := placed_of_meaning placed
  have slot : slotOf choices = width := by simp [slotOf, carrier, given]
  rw [slot]
  exact ⟨given, rfl⟩

/-- Where nothing is committed to, the vocabulary that a catalogue means by the choices declares no
kind of oracle message: a commitment has the kind that it serves, and no unit declares one. -/
theorem kinds_of_overLine (over : overLine catalogue choices = true) {v : Vocabulary}
    {a : Assembly v} (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    v.kinds = [] := by
  obtain ⟨-, -, -, -, plain, -⟩ := of_overLine over
  obtain ⟨_, -, _, rfl, -⟩ := Catalogue.exists_together means
  change choices.kinds = []
  simp [DeploymentChoices.kinds, plain]

/-- A unit that counts no class of queries has no service. -/
theorem services_of_countsNothing {use : UnitUse} (quiet : countsNothing catalogue use = true)
    {placed : PlacedUnit} (places : catalogue.place capacity use = some placed) {v : Vocabulary}
    (I : Interpretation v) {services : List (Ideal.Recipe I)}
    (served : placed.services I = some services) : services = [] := by
  obtain ⟨entry, named, lawful⟩ := Catalogue.lawful_of_place places
  have none : entry.record.classes = [] := by
    simpa [countsNothing, named] using quiet
  have counted := lawful.counted I services served
  rw [none, List.map_nil, List.map_eq_nil_iff] at counted
  exact counted

/-- Units that count no class of queries have no service together. -/
theorem allServices_of_countsNothing : {uses : List UnitUse} → {placed : List PlacedUnit} →
    uses.all (countsNothing catalogue) = true → uses.mapM (catalogue.place capacity) = some placed →
    {v : Vocabulary} → (I : Interpretation v) → {services : List (Ideal.Recipe I)} →
    PlacedUnit.allServices I placed = some services → services = []
  | [], _, _, here, _, _, _, served => by
    cases here
    exact (Option.some.inj served).symm
  | use :: uses, _, quiet, here, _, I, _, served => by
    simp only [List.all_cons, Bool.and_eq_true] at quiet
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at here
    obtain ⟨first, found, rest, others, rfl⟩ := here
    unfold PlacedUnit.allServices at served
    split at served
    · next ours yours =>
      cases served
      rw [services_of_countsNothing quiet.1 found I ours,
        allServices_of_countsNothing quiet.2 others I yours]
      rfl
    · cases served

/-- **What a catalogue means by choices over the line alone is a table of the line**, with the
line's unit installed, whose queries are counted under the key of the transport's use. -/
theorem lineTable_of_assembly
    (carried : catalogue.find? (·.record.name = record.name) = some unit)
    (over : overLine catalogue choices = true) {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    ∃ table : OracleTable v ByteArray (Seed (slotOf choices) capacity), table.assembly = a ∧
      table.charge = queriesOf choices ∧ LineTable table := by
  obtain ⟨transport, carrier, named, counted, -, silent, all⟩ := of_overLine over
  have valid := Catalogue.valid_of_assembly means
  obtain ⟨placed, here, together, rfl, services, served, rfl⟩ := Catalogue.exists_together means
  rw [all] at here
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at here
  obtain ⟨first, found, rest, others, rfl⟩ := here
  obtain ⟨-, rfl⟩ := slot_of_placed carried carrier named found
  unfold PlacedUnit.allServices at served
  split at served
  case h_2 => cases served
  next ours yours =>
  cases served
  obtain rfl := allServices_of_countsNothing silent others _ yours
  obtain ⟨found, rfl⟩ := services_of_placed _ ours
  refine ⟨lineTable (PlacedUnit.library together) (PlacedUnit.sampling together) transport.key
    (transport.key.counted hashClass) found, rfl, counted.symm, ?_⟩
  exact lineTable_installs _ found rfl valid List.mem_cons_self

variable {v : Vocabulary} {scheme : CheckedScheme} {stage : ResolvedDescription}
  {provers : Provers}
  (carried : catalogue.find? (·.record.name = record.name) = some unit)
  (over : overLine catalogue choices = true)
  (placed : (choices.all.mapM (catalogue.place capacity)).isSome = true)
  (bare : scheme.setupStage = none) (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision)
include carried over placed

/-- What a catalogue that places the units of choices over the line alone has of its transport. -/
theorem transport_of_overLine :
    ∃ transport, choices.carrier = .line (purposeOf choices) transport ∧
      transport.unit = record.name ∧ transport.arguments = [slotOf choices] ∧
      choices.commitments = [] := by
  obtain ⟨transport, line, named, -, plain, -, all⟩ := of_overLine over
  rw [all, List.mapM_cons, Option.bind_eq_bind] at placed
  obtain ⟨_, here⟩ := Option.isSome_iff_exists.mp placed
  obtain ⟨_, found, -⟩ := Option.bind_eq_some_iff.mp here
  exact ⟨transport, line, named, (slot_of_placed carried line named found).1, plain⟩

include bare last decided

/-- **The verifier that a catalogue makes of a scheme at choices over the line alone** is the
wrapper of the line around the hearer and the decision of the claim's stage, at the purpose, the
format and the slot of the choices. Nothing is asked of what makes provers. -/
theorem verifier_of_overLine {hearing : Resolved} (heard : scheme.hearer v = some hearing) :
    scheme.verifier v (catalogue.deployment provers choices capacity) =
      some (lineEntry (purposeOf choices) choices.format (slotOf choices) capacity hearing decision
        stage.source.signature.naturals [stage.source.signature.claim,
          stage.source.signature.transcript, stage.source.signature.output] []) := by
  obtain ⟨transport, line, named, slot, plain⟩ := transport_of_overLine carried over placed
  simp [CheckedScheme.verifier, last, heard, decided, CheckedScheme.context, bare,
    Catalogue.deployment, verifier_of_line carried line named slot placed plain, Programs.ofStage]

/-- **The prover that a catalogue makes of a scheme at choices over the line alone**, where what
makes provers holds the line's unit under its name, is the sender of the line around the program of
the roles that speak. -/
theorem prover_of_overLine
    (listed : provers.find? (·.record.name = record.name) = some proving) {speaker : Resolved}
    (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (catalogue.deployment provers choices capacity) =
      lineProver (purposeOf choices) choices.format (slotOf choices) capacity
        stage.source.signature speaker := by
  obtain ⟨transport, line, named, slot, plain⟩ := transport_of_overLine carried over placed
  rw [deployment_of_line carried line named slot placed plain listed]
  exact generated_lineProver scheme bare last decided spoke

end

end QuodSchemes.OverLine
