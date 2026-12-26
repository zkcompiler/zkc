module

public import Demonstrandum.Bridge.Goal.Generated
public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.RepeatedRound.Installation

/-!
# The repeated round as an instance

The deployment that the text chooses (`Rounds.choices`), closed at the library's catalogue at
blocks of one coin, is `deployment`, and with a count of rounds, a top value of a challenge and the
generated verifier it is the instance `deployed`. The catalogue gives the deployment the scheme's
vocabulary and assembly, by computation in the kernel (`meant`).

At every count of rounds and every top value the instance is well formed (`formed`), its verifier is
the one that is generated from the scheme, beside the generated prover (`programs`), and the
scheme's relation computes that the claim is true (`computes`). This module names no digest, so it
builds where a program is another than the one whose digest is published
(`QuodSchemes.RepeatedRound.Published`).
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum
open QuodSchemes.RepeatedRound.Protocol (challengeSize)

@[expose] public section

/-- The deployment closed at the library's catalogue, at blocks of one coin. -/
def deployment : ClosedDeployment :=
  (Rounds.choices.close QuodLibrary.catalogue.records 1).get (by decide +kernel)

/-- **The instance** at a count of rounds and a top value of a challenge. -/
def deployed (count top : Nat) : Quod.Datum.Instance :=
  ⟨languageVersion, deployment, [count, top], verifierCode⟩

/-- What the deployment places: the transport alone. -/
def units : List PlacedUnit := [QuodLibrary.Transport.placed 1 1 lineUse.key]

end

public section

theorem closes : Rounds.choices.close QuodLibrary.catalogue.records 1 = some deployment :=
  (Option.some_get _).symm

/-- The deployment carries the generated verifier: it is the line's, at the scheme's purpose. -/
theorem carried : QuodLibrary.catalogue.carries Rounds.choices 1 verifierCode = true := by
  decide +kernel

/-- The function that the deployment names answers the hash of the line. -/
theorem answered : HashRule.answerAll (QuodLibrary.catalogue.owned deployment) = true := by
  decide +kernel

/-- **The instance is made from the choices of the text**, at blocks of one coin. -/
theorem deployment_choices : deployment.choices = Rounds.choices ∧ deployment.capacity = 1 := by
  decide +kernel

theorem together : PlacedUnit.Together units := .of_found rfl

/-- **The catalogue gives the deployment the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : QuodLibrary.catalogue.assembly deployment.choices deployment.capacity =
    some ⟨vocabulary, assembly⟩ := by
  rw [deployment_choices.1, deployment_choices.2]
  exact Catalogue.assembly_of_together (placed := units) rfl together rfl (services := [service])
    rfl (PlacedUnit.sampling_eq together plain sampling) assembly_valid

theorem formed (count top : Nat) :
    (deployed count top).wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close closes, deployment_choices, carried, answered]

/-- The generated verifier and prover, and the types of a claim, of a proof and of a witness, at
every count of rounds and every top value. -/
theorem programs (count top : Nat) :
    (scheme count top).GeneratedProver vocabulary assembly.deployments verifierCode proverCode
      ⟨.bool, .bytes, .bounded (challengeSize top)⟩ :=
  ⟨rfl, Generated.generated count top read, Generated.proved count top read, nofun,
    Generated.proverInputs count top read⟩

/-- The scheme's relation computes that the claim is true. -/
theorem computes (count top : Nat) :
    Computes assembly.model.interpretation Rounds.relation [count, top] (types := plainCarriers)
      (claim := .bool) (witness := .bounded (challengeSize top)) fun claim _ => claim = true := by
  have carriers : plainCarriers = assembly.model.interpretation.carrier := rfl
  refine ⟨carriers, fun (stated : Bool) known => ?_⟩
  have value := Generated.relation_meaning (I := assembly.model.interpretation) count top stated
    (encode _ (.bounded (challengeSize top)) (carriers ▸ known))
  constructor
  · intro same
    have both := value.symm.trans same
    rw [OracleComp.pure_inj] at both
    injection both
  · intro same
    exact value.trans (congrArg pure (congrArg Val.bool same))

end

end QuodSchemes.RepeatedRound
