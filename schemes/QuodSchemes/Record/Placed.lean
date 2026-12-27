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
the choices, and the slot is the one number that the use of the transport takes.
-/

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum QuodLibrary.Transport

@[expose] public section

/-- Whether a use is of a unit of the catalogue that counts no class of queries. Such a unit has no
service. -/
def countsNothing (catalogue : Catalogue) (use : UnitUse) : Bool :=
  (catalogue.find? (·.record.name = use.unit)).all (·.record.classes.isEmpty)

/-- **Whether choices are over the line alone**, at a catalogue: the carrier is a line whose
transport has the name of the line's unit and takes one number, nothing is committed to, and no
other use is of a unit that counts a class of queries. -/
def overLine (catalogue : Catalogue) (choices : DeploymentChoices) : Bool :=
  (match choices.carrier with
    | .line _ transport => decide (transport.unit = record.name) && transport.arguments.length == 1
    | _ => false) &&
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

/-- What choices over the line alone are. -/
theorem of_overLine (over : overLine catalogue choices = true) :
    ∃ transport, choices.carrier = .line (purposeOf choices) transport ∧
      transport.unit = record.name ∧ transport.arguments = [slotOf choices] ∧
      queriesOf choices = transport.key.counted hashClass ∧ choices.commitments = [] ∧
      choices.uses.all (countsNothing catalogue) = true ∧
      choices.all = transport :: choices.uses := by
  unfold overLine at over
  simp only [Bool.and_eq_true, List.isEmpty_iff] at over
  obtain ⟨⟨line, plain⟩, silent⟩ := over
  split at line
  case h_2 => cases line
  next purpose transport carried =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at line
  obtain ⟨named, one⟩ := line
  obtain ⟨width, slot⟩ := List.length_eq_one_iff.mp one
  refine ⟨transport, by simp [purposeOf, carried], named, by simp [slotOf, carried, slot],
    by simp [queriesOf, carried], plain, silent, ?_⟩
  simp [DeploymentChoices.all, DeploymentChoices.parts, carried, plain, Carrier.transport?,
    Function.comp_def]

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
  obtain ⟨transport, -, named, slot, counted, -, silent, all⟩ := of_overLine over
  have valid := Catalogue.valid_of_assembly means
  obtain ⟨placed, here, together, rfl, services, served, rfl⟩ := Catalogue.exists_together means
  rw [all] at here
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at here
  obtain ⟨first, found, rest, others, rfl⟩ := here
  obtain ⟨width, given, -, rfl⟩ : ∃ width, transport.arguments = [width] ∧ width ≠ 0 ∧
      first = QuodLibrary.Transport.placed width capacity transport.key := by
    rw [Catalogue.place, named, carried, Option.bind_some] at found
    exact placed_of_meaning found
  obtain rfl : width = slotOf choices := List.head_eq_of_cons_eq (given.symm.trans slot)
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
  (sizes : Key → Option Nat) (bare : scheme.setupStage = none)
  (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision)
include carried over placed bare last decided

/-- **The verifier that a catalogue makes of a scheme at choices over the line alone** is the
wrapper of the line around the hearer and the decision of the claim's stage, at the purpose, the
format and the slot of the choices. Nothing is asked of what makes provers. -/
theorem verifier_of_overLine {hearing : Resolved} (heard : scheme.hearer v = some hearing) :
    scheme.verifier v (catalogue.deployment provers choices capacity sizes) =
      some (lineEntry (purposeOf choices) choices.format (slotOf choices) capacity hearing decision
        stage.source.signature.naturals [stage.source.signature.claim,
          stage.source.signature.transcript, stage.source.signature.output] []) := by
  obtain ⟨transport, line, named, slot, -, plain, -, -⟩ := of_overLine over
  simp [CheckedScheme.verifier, last, heard, decided, CheckedScheme.context, bare,
    Catalogue.deployment, verifier_of_line carried line named slot placed plain, Programs.ofStage]

/-- **The prover that a catalogue makes of a scheme at choices over the line alone**, where what
makes provers holds the line's unit under its name, is the sender of the line around the program of
the roles that speak. -/
theorem prover_of_overLine
    (listed : provers.find? (·.record.name = record.name) = some proving) {speaker : Resolved}
    (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (catalogue.deployment provers choices capacity sizes) =
      lineProver (purposeOf choices) choices.format (slotOf choices) capacity
        stage.source.signature speaker := by
  obtain ⟨transport, line, named, slot, -, plain, -, -⟩ := of_overLine over
  rw [deployment_of_line carried line named slot placed plain listed sizes]
  exact generated_lineProver scheme bare last decided spoke

end

end QuodSchemes.OverLine
