module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.RepeatedRound.Code
public import QuodSchemes.RepeatedRound.Installation

/-!
# The repeated round as an instance

The deployment that the text chooses (`Rounds.choices`), closed at the library's catalogue at
blocks of one coin, is `deployment`, and with a count of rounds, a top value of a challenge and the
generated verifier it is the instance `deployed`. The catalogue places the transport alone
(`units`). What it means by the deployment (`meant`) is the scheme's assembly without the reader of
the line's deployment, which the scheme's own statements resolve, so the two have one model
(`model_eq`).

At every count of rounds and every top value the instance is well formed (`formed`), its verifier is
the one that is generated from the scheme (`programs`, of `Installation`), and the scheme's relation
computes that the claim is true (`computes`). This module names no digest, so it builds where a
program is another than the one whose digest is published (`QuodSchemes.RepeatedRound.Published`).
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

/-- The scheme's assembly with no reader of a deployment: a unit of a catalogue supplies none. -/
def deployedAssembly : Assembly vocabulary where
  library := { library with
    units := [{ QuodLibrary.Transport.entry _ 1 1 with deploymentReaders := [] }]
    supplied := rfl }
  sampling := sampling
  services := [service]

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

theorem together : PlacedUnit.Together [] units := .of_found rfl

/-- **What the deployment means.** -/
theorem meant : QuodLibrary.catalogue.assembly deployment.choices deployment.capacity =
    some ⟨vocabulary, deployedAssembly⟩ := by
  rw [deployment_choices.1, deployment_choices.2]
  exact Catalogue.assembly_of_together (choices := Rounds.choices) (placed := units) rfl together
    (services := [service]) rfl (PlacedUnit.sampling_eq together plain sampling) assembly_valid

/-- **The model of the deployment is the scheme's.** -/
theorem model_eq : deployedAssembly.model = assembly.model := rfl

theorem formed (count top : Nat) :
    (deployed count top).wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close closes, deployment_choices, carried, answered]

/-- The scheme's relation computes that the claim is true. -/
theorem computes (count top : Nat) :
    Computes assembly.model.interpretation Rounds.relation [count, top] (types := plainCarriers)
      (claim := .bool) (witness := .bounded (challengeSize top)) fun claim _ => claim = true := by
  have carriers : plainCarriers = assembly.model.interpretation.carrier := rfl
  refine ⟨carriers, fun (stated : Bool) known => ?_⟩
  have value := relation_meaning (I := assembly.model.interpretation) count top stated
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
