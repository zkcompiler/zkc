module

public import QuodSchemes.OpenedEntry.Generated
public import QuodLibrary.Transport.Opening.Generated
public import Demonstrandum.Bridge.Opening.Services
public import Demonstrandum.Bridge.World.Assembly
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Bridge.Goal.Route

/-!
# An entry opened: the registry

The installation of the assembly, the admission of the scheme and the coverage of its goals,
checked independently of the proof of the goal. The scheme has no naturals, so each is decided
by the kernel at the scheme itself.

The table of the assembly is the view of its two services, the line's hash and the tree's hash
(`treeHash`, `table`), whose assembly is the scheme's: the proof of the goal is stated at it. The
cells of the line and the class that the tree's queries are counted under are apart (`apart`).

Every registry whose readers read the scheme's deployment with the reader of commitments gives the
generated verifier and prover, with the types that the games write by (`programs`). The library's
readers do (`found`), so the registry of the assembly is one.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Demonstrandum.Opening Quod.Datum QuodLibrary.Transport
open QuodLibrary (Digest)
open QuodLibrary.HashTree (Asked leafPort nodePort treePort)

public section

/-! ## The assembly -/

theorem names : assembly.names = request := rfl

theorem assembly_valid : assembly.valid = true := by decide +kernel

/-- The assembly's names name no unit twice. -/
theorem distinct : assembly.names.units.Nodup := by
  rw [names]
  decide

/-- The library's readers read the scheme's deployment with the reader of commitments at one slot of
32 bytes and three coins that serves the tree. -/
theorem found : library.deploymentReaders.find? (·.reads scheme.deployment) =
    some (commitmentReader slot 3 served) := by
  have line : (lineReader slot 3).reads scheme.deployment = false := rfl
  have tree : (commitmentReader slot 3 served).reads scheme.deployment = true := by decide +kernel
  rw [show library.deploymentReaders = [lineReader slot 3, commitmentReader slot 3 served] from rfl,
    List.find?_cons, line, List.find?_cons, tree]

/-- The class under which the game of the commitment counts the queries of the tree's hash. -/
@[expose] def treeCounted : Key := key% "nodes"

/-- The name of the unit that owns the tree's hashes. -/
abbrev treeOwner : UnitName := (QuodLibrary.HashTree.declarations entries.key digest).name

/-- The tree's hash as a service: a random function at the bytes of a leaf and at two digests. -/
@[expose] noncomputable def treeHash : HashService library.interpretation where
  Input := Asked digest
  Digest := Digest digest
  name := hashService
  charge := hashCharge
  counted := treeCounted
  ports := [leafPort treeOwner entries.key digest, nodePort treeOwner entries.key digest]
  port := treePort library.interpretation leafFound nodeFound

/-- The view of the assembly's two services: the line's hash, and the tree's hash at its leaves
and its nodes. -/
@[expose] noncomputable def table : ServiceTable vocabulary ByteArray (Seed slot 3) where
  library := library
  sampling := sampling
  lineName := lineService
  lineCharge := lineCharge
  linePorts := [port slot 3]
  linePort := linePort library.interpretation lineFound
  hashes := [treeHash]

/-- The interpretation of the scheme's library, as the table holds it. -/
noncomputable abbrev L := table.library.interpretation

/-- The cells of the line and the class of the tree's queries are apart. -/
theorem apart : (cells :: table.hashes.map (·.counted)).Nodup := by
  rw [show table.hashes.map (·.counted) = [treeCounted] from rfl]
  decide +kernel

/-- The table's assembly is the scheme's. -/
theorem table_assembly : table.assembly = assembly := rfl

/-- **The generated verifier and prover** of the scheme, at every registry whose readers read its
deployment with the reader of commitments at one slot of 32 bytes and three coins that serves the
tree: a Boolean claim, the bytes of a proof, and the vector as the witness. -/
theorem programs {readers : List DeploymentReader} {sizes : Key → Option Nat}
    (found : readers.find? (·.reads scheme.deployment) = some (commitmentReader slot 3 served)) :
    scheme.GeneratedProver vocabulary (.ofReaders readers sizes) verifierCode proverCode
      ⟨.bool, .bytes, vector.eval [] [] []⟩ :=
  (CheckedScheme.GeneratedVerifier.of_types rfl
    ((generated_committedVerifier scheme _ rfl found rfl rfl (stagePrograms.scheme_decision rfl)
      used (stagePrograms.scheme_hearer rfl) (by decide +kernel)).trans verifierCode_inHand)
    rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl).prover
    ((generated_committedProver scheme _ rfl found rfl rfl (stagePrograms.scheme_decision rfl)
      used (stagePrograms.scheme_speaker rfl)).trans proverCode_inHand)
    nofun rfl rfl rfl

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
