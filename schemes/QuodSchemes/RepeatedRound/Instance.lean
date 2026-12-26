module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodSchemes.RepeatedRound.Installation
import Demonstrandum.Bridge.World.Total

/-!
# The repeated round as an instance

The deployment that the text chooses (`Rounds.choices`), closed at the library's catalogue at
blocks of one coin, is `deployment`, and with a count of rounds, a top value of a challenge and the
generated verifier it is the instance `deployed`. The catalogue gives the deployment the scheme's
vocabulary and assembly, by computation in the kernel (`meant`).

What a published statement asks of an instance, of a prover and of a relation holds here at every
count of rounds and every top value (`runsAt`, `proves`, `computes`), each decided by the kernel at
no natural. This module names no digest, so it builds where a program is another than the one whose
digest is published (`QuodSchemes.RepeatedRound.Published`).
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

end

public section

theorem closes : Rounds.choices.close QuodLibrary.catalogue.records 1 = some deployment :=
  (Option.some_get _).symm

/-- The deployment carries the generated verifier: it is the line's, at the scheme's purpose. -/
theorem carried : QuodLibrary.catalogue.carries Rounds.choices 1 verifierCode = true := by
  decide +kernel

/-- The function that the deployment names is known. -/
theorem named : HashRule.known Rounds.choices = true := by decide +kernel

/-- **The instance is made from the choices of the text**, at blocks of one coin. -/
theorem deployment_choices : deployment.choices = Rounds.choices ∧ deployment.capacity = 1 := by
  decide +kernel

/-- What the transport supplies at its use. -/
def placed : PlacedUnit :=
  (QuodLibrary.catalogue.place 1 lineUse).get (by decide +kernel)

/-- **The catalogue gives the deployment the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : QuodLibrary.catalogue.assembly deployment.choices deployment.capacity =
    some ⟨vocabulary, assembly⟩ := by
  rw [deployment_choices.1, deployment_choices.2]
  exact Catalogue.assembly_of_valid (placed := [placed]) (together := assembly) rfl rfl
    assembly_valid

theorem formed (count top : Nat) :
    (deployed count top).wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close closes, deployment_choices, carried, named]

/-- Every run of the generated verifier ends with a verdict, at every count and every top value: it
is checked code that makes no handle, nothing in its reach stops a run, and the model answers every
operation that it may ask. -/
theorem verifier_total (count top : Nat) :
    model.total verifierCode [count, top] .bool .bytes := by
  have runs := verifier_runs count top
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at runs
  exact model.total_of_stopFree verifierCode [count, top] .bool .bytes runs.1.1
    (by decide +kernel) (by decide +kernel) runs.1.2 rfl rfl runs.2

/-- The generated verifier runs alone. -/
theorem verifier_alone : verifierCode.alone = true := by decide +kernel

/-- What is asked of the instance holds at every count of rounds and every top value. -/
theorem runsAt (count top : Nat) :
    (deployed count top).RunsAt QuodLibrary.catalogue .bool assembly where
  formed := formed count top
  meant := meant
  verifies := ⟨verifier_runs count top, verifier_alone, rfl, rfl⟩
  total := verifier_total count top

/-- The generated prover runs alone. -/
theorem prover_alone : proverCode.alone = true := by decide +kernel

/-- The generated prover is a program of the model at every count and every top value. -/
theorem proves (count top : Nat) : assembly.model.IsProgram proverCode [count, top]
    [.bytes, .bool, .bounded (challengeSize top)] .bytes :=
  ⟨prover_runs count top, prover_alone, rfl, rfl⟩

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
