module

public import QuodLibrary.Transport.Proving
public import QuodLibrary.Transport.Unit

/-!
# What a catalogue makes of choices over the line

An author writes a deployment as choices, by the names of units, and the statement of a goal reads
one as what it makes of programs. Here the two are brought together at the line. A catalogue that
holds the line's unit under its name, with what makes provers beside it, makes of choices over the
line the deployment over the line at their purpose and their format, with slots of the one number
that their transport takes:

- with no commitment (`lineDeployment`), where they commit to nothing (`deployment_of_line`);

- with commitments (`committedDeployment`), where they commit to some kind, at the vocabulary that
  their units declare together and at the uses that these units give a prover
  (`deployment_of_commitments`).

So a goal that is stated at one of these two is stated at what the choices mean. Of the choices it
is asked that the catalogue places each unit that they use. What the choices say that is in neither
deployment is which functions answer the operations of the units, and the other units that are used:
they say what the operations mean, and are of the assembly.

About the verifier alone nothing is asked of what makes provers (`verifier_of_line`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {catalogue : Catalogue} {choices : DeploymentChoices} {capacity width : Nat}
  {purpose : List UInt8} {transport : UnitUse}
  (carried : catalogue.find? (·.record.name = record.name) = some unit)
  (carrier : choices.carrier = .line purpose transport) (named : transport.unit = record.name)
  (given : transport.arguments = [width])
  (places : (choices.all.mapM (catalogue.place capacity)).isSome = true)
include carried carrier named given places

/-- Where a catalogue places each unit of choices over the line, it places the line's unit at the
slot of the choices, which has some bytes. -/
theorem place_of_carrier : width ≠ 0 ∧
    catalogue.place capacity transport = some (placed width capacity transport.key) := by
  obtain ⟨units, here⟩ := Option.isSome_iff_exists.mp places
  simp only [DeploymentChoices.all, DeploymentChoices.parts, carrier, Carrier.transport?,
    Option.toList, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at here
  obtain ⟨first, found, -⟩ := here
  rw [found]
  rw [Catalogue.place, named, carried, Option.bind_some] at found
  obtain ⟨_, same, positive, rfl⟩ := placed_of_meaning found
  obtain rfl := List.head_eq_of_cons_eq (given.symm.trans same)
  exact ⟨positive, rfl⟩

/-- What makes provers has at the transport of such choices what the line makes of the program that
speaks. -/
theorem runs_of_carrier {provers : Provers}
    (listed : provers.find? (·.record.name = record.name) = some proving) :
    provers.place capacity transport = some { proves := some (proves width capacity) } := by
  have positive := (place_of_carrier carried carrier named given places).1
  rw [Provers.place, named, listed, Option.bind_some]
  simp [proving, provingAt, given, positive]

section Alone

variable (alone : choices.commitments = [])
include alone

/-- **The verifier that a catalogue makes at choices over the line alone** is the wrapper of the
line around the programs. -/
theorem verifier_of_line (programs : Programs) :
    catalogue.verifier choices capacity programs =
      some (lineEntry purpose choices.format width capacity programs.hearer programs.decision
        programs.naturals [programs.claim, programs.transcript, programs.output] []) := by
  obtain ⟨units, here⟩ := Option.isSome_iff_exists.mp places
  have uses : catalogue.uses (PlacedUnit.vocabulary choices.kinds units) choices capacity =
      some [] := by simp [Catalogue.uses, alone]
  exact Catalogue.verifier_of_placed carrier here uses
    (place_of_carrier carried carrier named given places).2 rfl programs

/-- **What a catalogue makes of choices over the line alone is the deployment over the line**, at
their purpose, their format and their slot. -/
theorem deployment_of_line {provers : Provers}
    (listed : provers.find? (·.record.name = record.name) = some proving)
    (sizes : Key → Option Nat) :
    catalogue.deployment provers choices capacity sizes =
      lineDeployment purpose choices.format width capacity sizes := by
  obtain ⟨units, here⟩ := Option.isSome_iff_exists.mp places
  have runs := runs_of_carrier carried carrier named given places listed
  have decodes : provers.decodes choices capacity sizes = coinReduces sizes width := by
    funext type
    simp [Provers.decodes, carrier, runs, proves]
  simp [Catalogue.deployment, lineDeployment, decodes,
    verifier_of_line carried carrier named given places alone, Catalogue.prover, carrier, here,
    Catalogue.committingUses, alone, runs, proves, wrappedProver, DeploymentChoices.kinds]

end Alone

omit places in
/-- **What a catalogue makes of choices over the line that commit to some kind is the deployment
over the line with commitments**, at the vocabulary that their units declare together and at the
uses that these units give a prover. -/
theorem deployment_of_commitments {provers : Provers}
    (listed : provers.find? (·.record.name = record.name) = some proving)
    {units : List PlacedUnit} (here : choices.all.mapM (catalogue.place capacity) = some units)
    {uses : List CommittingUse}
    (found : catalogue.committingUses provers (PlacedUnit.vocabulary choices.kinds units) choices
      capacity = some uses) (some_ : uses ≠ []) (sizes : Key → Option Nat) :
    catalogue.deployment provers choices capacity sizes =
      committedDeployment (PlacedUnit.vocabulary choices.kinds units) uses purpose choices.format
        width capacity sizes := by
  have places : (choices.all.mapM (catalogue.place capacity)).isSome = true := by rw [here]; rfl
  have at_ := (place_of_carrier carried carrier named given places).2
  have runs := runs_of_carrier carried carrier named given places listed
  have checked := Catalogue.uses_of_committingUses found
  have each : ∀ use ∈ uses, use.code.serves (PlacedUnit.vocabulary choices.kinds units) use.kind =
      true ∧ use.committing.serves use.code (PlacedUnit.vocabulary choices.kinds units) use.kind =
        true := by
    intro use member
    obtain ⟨place, below, rfl⟩ := List.mem_iff_getElem.mp member
    obtain ⟨long, all⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp found)
    have gives := Catalogue.of_committingUseOf (all place (long ▸ below) below)
    exact ⟨(Catalogue.of_useOf gives.1).2.1, gives.2.1⟩
  have served := List.all_eq_true.mpr fun use member => (each use member).1
  have both : uses.all (fun use =>
      use.code.serves (PlacedUnit.vocabulary choices.kinds units) use.kind &&
        use.committing.serves use.code (PlacedUnit.vocabulary choices.kinds units) use.kind) =
      true :=
    List.all_eq_true.mpr fun use member => by simp only [(each use member).1, (each use member).2,
      Bool.and_self]
  have decodes : provers.decodes choices capacity sizes = coinReduces sizes width := by
    funext type
    simp [Provers.decodes, carrier, runs, proves]
  have empty : uses.isEmpty = false := by simpa using some_
  have empty' : (checkedUses uses).isEmpty = false := by simpa [checkedUses] using some_
  have keys : choices.kinds.map (·.key) = uses.map (·.kind.key) := by
    rw [← Catalogue.kinds_of_uses checked, checkedUses, List.map_map, List.map_map]
    rfl
  simp only [Catalogue.deployment, committedDeployment, Catalogue.verifier, Catalogue.prover,
    decodes, carrier, here, checked, found, at_, runs, placed, wraps, wrapped, proves,
    wrappedProver, empty, empty', served, both, keys, Option.bind_some, Bool.not_false,
    Bool.and_true]
  rfl

end

end QuodLibrary.Transport
