module

public import QuodLibrary.Transport.Opening.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# The programs that a registry generates at the reader of commitments

Where the reader that a registry gives for a scheme's deployment is the reader of the line with
commitments (`commitmentReader`), and the scheme has no setup stage, the scheme's verifier is the
verifier in hand at the uses of its deployment (`generated_committedVerifier`), and its prover is
the sender in hand at the uses as a prover has them (`generated_committedProver`), around the
programs that projection gives of its last stage. The laws are at a registry with any sizes of
ranked primitive types, which the reader's programs do not read.

The deployment that an author's choices ask for (`commitmentDeployment?`) is one that this reader
reads, and it gives each kind the unit of its use at the arguments of its use
(`commitmentDeployment?_reads`). A use has a provider exactly where the reader finds its unit at
these arguments (`providerOf?_isSome`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {v : Vocabulary} (scheme : CheckedScheme) (readers : List DeploymentReader)
  {sizes : Key → Option Nat} {purpose : List UInt8} {profile width capacity : Nat}
  {served : List ServedUnit} {providers : List ProviderChoice}
  (deployed : scheme.deployment = commitmentDeployment purpose profile width capacity providers)
  (found : readers.find? (·.reads scheme.deployment) =
    some (commitmentReader width capacity served))
  (bare : scheme.setupStage = none) {stage : ResolvedDescription}
  (last : scheme.claimStage = some stage) {decision : Resolved}
  (decided : scheme.decision v = some decision)

include deployed found in
/-- The registry's reader of the scheme's deployment is the reader of commitments. -/
theorem reader_committed :
    (Deployments.ofReaders readers sizes).reader? scheme.deployment =
      some (commitmentReader width capacity served) := by
  change (Deployments.ofReaders readers).reader? scheme.deployment = _
  rw [Deployments.reader?_ofReaders _ _ (by simp [deployed, commitmentDeployment,
    Deployment.direct]) (by simp [deployed, commitmentDeployment, Deployment.channel]), found]

include deployed found bare last decided in
/-- **The verifier that a registry generates at the reader of commitments is the verifier in hand
at the uses of the deployment**, where the reader serves each kind that the deployment gives a
provider. -/
theorem generated_committedVerifier {uses : List Use}
    (chosen : usesOf served v profile providers = some uses) {hearer : Resolved}
    (heard : scheme.hearer v = some hearer)
    (serves : (providers.all fun choice =>
      (v.kind? choice.kind).any
        ((commitmentReader width capacity served).serves
          (commitmentDeployment purpose profile width capacity providers))) = true) :
    scheme.verifier v (.ofReaders readers sizes) =
      committedVerifier v uses purpose profile width capacity
        (.ofStage stage.source.signature hearer decision) := by
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  have reader := reader_committed scheme readers (sizes := sizes) deployed found
  rw [deployed] at reader
  simp only [CheckedScheme.verifier, last, heard, decided, Option.bind_eq_bind, Option.bind_some,
    Deployments.verifier, deployed, reader, empty]
  rw [show (commitmentDeployment purpose profile width capacity providers).providers = providers
    from rfl, ite_eq_left serves]
  simp [commitmentDeployment, commitmentReader, chosen]

include deployed found bare last decided in
/-- **The prover that a registry generates at the reader of commitments is the sender in hand at
the uses of the deployment**, as a prover has them. -/
theorem generated_committedProver {uses : List CommittingUse}
    (chosen : committingUsesOf served v profile providers = some uses) {speaker : Resolved}
    (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (.ofReaders readers sizes) =
      committedProver v uses purpose profile width capacity stage.source.signature decision
        speaker := by
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  have reader := reader_committed scheme readers (sizes := sizes) deployed found
  rw [deployed] at reader
  simp only [CheckedScheme.prover, last, decided, spoke, Option.bind_eq_bind, Option.bind_some,
    Deployments.prover, deployed, reader, empty]
  simp [commitmentDeployment, commitmentReader, chosen]

/-! ## The deployment that choices ask for -/

/-- **A use of a commitment has a provider exactly where the reader finds its unit at its
arguments**, under some name of a hash. -/
theorem providerOf?_isSome {served : List ServedUnit} {use : UnitUse} :
    (providerOf? served use).isSome = true ↔ ∃ hash entry,
      servedBy served ⟨use.key, use.unit.key, hash⟩ = some entry ∧
        entry.arguments = use.arguments := by
  simp only [providerOf?, List.find?_isSome, List.mem_map, Option.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨entry, -, rfl⟩, found, reads, same⟩
    exact ⟨entry.hash, found, reads, same⟩
  · rintro ⟨hash, entry, reads, same⟩
    have named := List.find?_some reads
    simp only [Bool.and_eq_true, beq_iff_eq] at named
    exact ⟨_, ⟨entry, List.mem_of_find?_eq_some reads, rfl⟩, entry, named.2.symm ▸ reads, same⟩

/-- **The reader reads the deployment that choices ask for**, at the slot of their transport and at
the capacity, and gives each kind the unit of its use at the arguments of its use. -/
theorem commitmentDeployment?_reads {served : List ServedUnit} {choices : DeploymentChoices}
    {capacity : Nat} {deployment : Deployment}
    (asked : commitmentDeployment? served choices capacity = some deployment) :
    ∃ width, choices.carrier.transport?.map (·.arguments) = some [width] ∧
      (commitmentReader width capacity served).reads deployment = true ∧
      choicesOf served deployment.providers =
        some (choices.commitments.map fun use =>
          ⟨use.kind.key, use.unit.key, use.arguments⟩) := by
  have each : ∀ (uses : List UnitUse) (providers : List ProviderChoice),
      uses.mapM (providerOf? served) = some providers →
        (providers.all fun choice => (servedBy served choice).isSome) = true ∧
          choicesOf served providers =
            some (uses.map fun use => ⟨use.key, use.unit.key, use.arguments⟩) := by
    intro uses
    induction uses with
    | nil =>
      rintro _ ⟨⟩
      exact ⟨rfl, rfl⟩
    | cons use rest others =>
      intro providers found
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at found
      obtain ⟨choice, chosen, left, found, rfl⟩ := found
      obtain ⟨reads, taken⟩ := others left found
      have there := List.find?_some chosen
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some chosen)
      obtain ⟨entry, served, same⟩ := (Option.any_eq_true _ _).mp there
      refine ⟨by simp [served, reads], ?_⟩
      simp only [choicesOf, List.mapM_cons, served, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, beq_iff_eq.mp same]
      rw [show List.mapM _ left = _ from taken]
      rfl
  unfold commitmentDeployment? at asked
  split at asked
  · rename_i carried committed
    obtain ⟨providers, found, rfl⟩ := Option.map_eq_some_iff.mp asked
    obtain ⟨reads, taken⟩ := each _ _ found
    refine ⟨_, by rw [carried]; rfl, ?_, committed ▸ taken.trans (congrArg some List.map_map)⟩
    cases providers with
    | nil => simp [choicesOf] at taken
    | cons choice rest =>
      simpa [commitmentReader, commitmentReads, commitmentDeployment] using reads
  · cases asked

end

end QuodLibrary.Transport
