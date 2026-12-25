module

public import QuodLibrary.Transport.Opening.Wrapper
public import Demonstrandum.Statement.Scheme

/-!
# The programs that a registry generates at the reader of commitments

Where the reader that a registry gives for a scheme's deployment is the reader of the line with
commitments (`commitmentReader`), and the scheme has no setup stage, the scheme's verifier is the
verifier in hand at the uses of its deployment (`generated_committedVerifier`), and its prover is
the sender in hand at the same uses (`generated_committedProver`), around the programs that
projection gives of its last stage. The laws are at a registry with any sizes of ranked primitive
types, which the reader's programs do not read.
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
  (decided : scheme.decision v = some decision) {uses : List Use}
  (chosen : usesOf served (Deployment.codeVocabulary decision) profile providers = some uses)

include deployed found in
/-- The registry's reader of the scheme's deployment is the reader of commitments. -/
theorem reader_committed :
    (Deployments.ofReaders readers sizes).reader? scheme.deployment =
      some (commitmentReader width capacity served) := by
  change (Deployments.ofReaders readers).reader? scheme.deployment = _
  rw [Deployments.reader?_ofReaders _ _ (by simp [deployed, commitmentDeployment,
    Deployment.direct]) (by simp [deployed, commitmentDeployment, Deployment.channel]), found]

include deployed found bare last decided chosen in
/-- **The verifier that a registry generates at the reader of commitments is the verifier in hand
at the uses of the deployment**, where the reader serves each kind that the deployment gives a
provider. -/
theorem generated_committedVerifier {hearer : Resolved} (heard : scheme.hearer v = some hearer)
    (serves : (providers.all fun choice =>
      ((Deployment.codeVocabulary decision).kind? choice.kind).any
        ((commitmentReader width capacity served).serves
          (commitmentDeployment purpose profile width capacity providers))) = true) :
    scheme.verifier v (.ofReaders readers sizes) =
      committedVerifier uses purpose profile width capacity stage.source.signature hearer
        decision := by
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  have reader := reader_committed scheme readers (sizes := sizes) deployed found
  rw [deployed] at reader
  simp only [CheckedScheme.verifier, last, heard, decided, Option.bind_eq_bind, Option.bind_some,
    Deployments.verifier, deployed, reader, empty]
  rw [show (commitmentDeployment purpose profile width capacity providers).providers = providers
    from rfl, ite_eq_left serves]
  simp [commitmentDeployment, commitmentReader, chosen]

include deployed found bare last decided chosen in
/-- **The prover that a registry generates at the reader of commitments is the sender in hand at
the uses of the deployment.** -/
theorem generated_committedProver {speaker : Resolved} (spoke : scheme.speaker v = some speaker) :
    scheme.prover v (.ofReaders readers sizes) =
      committedProver uses purpose profile width capacity stage.source.signature decision
        speaker := by
  have empty : scheme.context = [] := by simp [CheckedScheme.context, bare]
  have reader := reader_committed scheme readers (sizes := sizes) deployed found
  rw [deployed] at reader
  simp only [CheckedScheme.prover, last, decided, spoke, Option.bind_eq_bind, Option.bind_some,
    Deployments.prover, deployed, reader, empty]
  simp [commitmentDeployment, commitmentReader, chosen]

end

end QuodLibrary.Transport
