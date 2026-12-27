module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.OpenedEntry.Installation
public import QuodSchemes.OpenedEntry.Relation

/-!
# The opened entry as an instance

The deployment that the text chooses (`QuodSchemes.OpenedEntry.choices`), closed at the library's
catalogue at blocks of three coins, is `deployment`: the line at the scheme's purpose, and the tree
over a hash of its own as the commitment to the kind of the entries, which the deployment holds. With
the generated verifier it is the instance `deployed`. The scheme has no naturals, so there is one.

The catalogue places the transport and the tree (`units`), and what it means by the deployment
(`meant`) is the scheme's assembly without the readers of the line's deployment, which the scheme's
own statements resolve, so the two have one model (`model_eq`). The instance is well formed
(`formed`): the deployment closes, the functions that it names answer the hash of the line and the
two of the tree, and it carries the verifier that is generated from the scheme (`programs`, of
`Installation`), with the check of the commitment that it names.

The scheme's relation computes that the claim is true and each of the four naturals is zero
(`computes`). It is said of the claim and the witness alone: that the tree says its digests in a
primitive type of the deployment is in no statement. This module names no digest, so it builds where
a program is another than the one whose digest is published (`QuodSchemes.OpenedEntry.Published`).
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- The deployment closed at the library's catalogue, at blocks of three coins. -/
def deployment : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records 3).get (by decide +kernel)

/-- **The instance**: the scheme has no naturals. -/
def deployed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], verifierCode⟩

/-- What the deployment places: the transport and the tree. -/
def units : List PlacedUnit :=
  (choices.all.mapM (QuodLibrary.catalogue.place 3)).get (by decide +kernel)

theorem together : PlacedUnit.Together choices.kinds units := .of_found (by decide +kernel)

/-- What the catalogue means by the deployment: the library of its units, with the draws and the
services of the scheme's assembly. -/
def deployedAssembly : Assembly vocabulary :=
  ⟨PlacedUnit.library together, sampling, assembly.services⟩

end

public section

theorem closes : choices.close QuodLibrary.catalogue.records 3 = some deployment :=
  (Option.some_get _).symm

/-- **The instance is made from the choices of the text**, at blocks of three coins. -/
theorem deployment_choices : deployment.choices = choices ∧ deployment.capacity = 3 := by
  decide +kernel

/-- **What the deployment means.** -/
theorem meant : QuodLibrary.catalogue.assembly deployment.choices deployment.capacity =
    some ⟨vocabulary, deployedAssembly⟩ := by
  rw [deployment_choices.1, deployment_choices.2]
  exact Catalogue.assembly_of_together (choices := choices) (placed := units) rfl together
    (services := assembly.services) rfl (PlacedUnit.sampling_eq together plain sampling)
    (by decide +kernel)

/-- **The model of the deployment is the scheme's.** -/
theorem model_eq : deployedAssembly.model = assembly.model := rfl

/-- The deployment carries the generated verifier: it is the line's, at the scheme's purpose, with
the check of the tree. -/
theorem carried : QuodLibrary.catalogue.carries choices 3 verifierCode = true := by
  decide +kernel

/-- The functions that the deployment names answer the hash of the line and the two of the tree. -/
theorem answered : HashRule.answerAll (QuodLibrary.catalogue.owned deployment) = true := by
  decide +kernel

theorem formed : deployed.wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close closes, deployment_choices, carried, answered]

/-- **The scheme's relation computes** that the claim is true and each of the four naturals is
zero. -/
theorem computes : Computes assembly.model.interpretation scheme.relation scheme.naturals
    (types := plainCarriers) (claim := .bool) (witness := .sequence 4 fun _ => .nat)
    fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0 :=
  ⟨trivial, fun _ => trivial, Relation.relates_iff⟩

end

end QuodSchemes.OpenedEntry
