module

public import QuodSchemes.OpenedEntry.Generated
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route

/-!
# An entry opened: the registry

The installation of the assembly, the admission of the scheme and the coverage of its goals,
checked independently of the proof of the goal. The scheme has no naturals, so each is decided
by the kernel at the scheme itself.

The table of the assembly is the view of its two services, the line's hash and the tree's hash
(`table`), whose assembly is the scheme's: the proof of the goal is stated at it. The library's
readers read the scheme's deployment with the reader of the tree provider (`found`).
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum QuodLibrary.Tree
open QuodSchemes.OpenedEntry.Generated

public section

/-! ## The assembly -/

theorem names : assembly.names = request := rfl

theorem assembly_valid : assembly.valid = true := by decide +kernel

/-- The assembly's names name no unit twice. -/
theorem distinct : assembly.names.units.Nodup := by
  rw [names]
  decide

/-- The library's readers read the scheme's deployment with the reader of the tree provider at
one slot of one byte and three coins, digests of one byte, one handle and one opening. -/
theorem found : library.deploymentReaders.find? (·.reads scheme.deployment) =
    some (providerReader 1 3 1 1 1) := rfl

/-- The view of the assembly's two services: the line's hash, and the tree's hash at its leaves
and its nodes. -/
@[expose] noncomputable def table :
    ProviderTable vocabulary ByteArray (QuodLibrary.Transport.Seed 1 3) (Asked 1) (Digest 1) where
  library := library
  sampling := sampling
  lineName := lineService
  lineCharge := lineCharge
  linePorts := [QuodLibrary.Transport.port 1 3]
  linePort := QuodLibrary.Transport.linePort library.interpretation lineFound
  hashName := hashService
  hashCharge := hashCharge
  hashPorts := [leafPort 1, nodePort 1]
  hashPort := treePort library.interpretation leafFound nodeFound

/-- The table's assembly is the scheme's. -/
theorem table_assembly : table.assembly = assembly := rfl

/-! ## Admission and coverage -/

/-- The scheme is admitted at the registry of the assembly's deployments. -/
theorem admitted : scheme.admitted vocabulary assembly.deployments = true := by
  decide +kernel

/-- The model covers the goal of soundness. -/
theorem covered : model.covers assembly.deployments scheme ⟨0, by decide⟩ = true := by
  decide +kernel

/-- The model covers the goal of completeness. -/
theorem coveredComplete : model.covers assembly.deployments scheme ⟨1, by decide⟩ = true := by
  decide +kernel

/-! ## The statement -/

theorem statement_iff (candidate : ModelRequest) (position : Fin scheme.goals.length) :
    statement candidate position ↔
      candidate = request ∧ model.covers assembly.deployments scheme position = true ∧
        GoalStatement assembly.deployments model scheme position := by
  unfold statement
  rw [Assembly.statement_iff distinct, names, assembly_valid,
    show assembly.model = model from rfl, admitted]
  simp

end

end QuodSchemes.OpenedEntry
