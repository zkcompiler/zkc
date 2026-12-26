module

public import Demonstrandum.Statement.Published

/-!
# The verdict of an instance

Whoever holds an instance runs its verifier on the bytes of a claim and the bytes of a proof, at the
tag of the instance, and each hash is the function that the deployment names. `Instance.verdict` is
what this gives: true for an acceptance, false for a rejection. It is what a verifier outside Lean
is compared with. That such a verifier computes it is not proved.

**There is no verdict**

- where the instance is not well formed (`Instance.wellFormed`), where its deployment has no model,
  and where its verifier is not a program of that model that takes a tag, a claim and the bytes of a
  proof and gives the empty tuple (`Model.IsProgram`). A verifier that gives a Boolean has none,
  since its false would count as an acceptance;
- where the bytes of the claim are not the bytes of a value of its type;
- where the run ends with a stop, or asks an operation that no function answers, such as a draw.

A statement about the instance (`Demonstrandum.Sound`, `Demonstrandum.Complete`) asks the first of
it, and that each run of the verifier ends with an acceptance or a rejection, which is not decided
here. It is about the same code at a random function in the place of each hash.
`Demonstrandum.Publication.Verdict` says how the two runs stand to each other. That the functions
are as good as random ones is an assumption, and no theorem says it.

A verdict is at a catalogue, which gives the units of the deployment their meaning. It is read at
the library's, as a statement is (`Demonstrandum.Statement.Published`).

The tag is that of a run with no output of a setup (`Quod.Datum.runTag`).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

/-- **What the functions that a deployment names answer** to an operation of its units. -/
def Catalogue.answers (catalogue : Catalogue) (deployment : ClosedDeployment)
    (I : Interpretation v) : AnswerFunction I :=
  HashRule.answers I (catalogue.owned deployment)

/-- What the verifier of an instance is given: the tag of a run, a claim and the bytes of a
proof. -/
def _root_.Quod.Datum.Instance.given (deployed : Instance) {carrier : Carriers} {claim : GroundTy}
    (stated : El carrier claim) (proof : List UInt8) : ElAll carrier [.bytes, claim, .bytes] :=
  (⟨(runTag deployed.digest []).write.toArray⟩, stated, ⟨proof.toArray⟩, ())

/-- Whether code is a program of a model is decided. -/
instance (model : Model v) (code : Resolved) (naturals : List Nat) (takes : List GroundTy)
    (gives : GroundTy) : Decidable (model.IsProgram code naturals takes gives) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **The verdict of an instance** on the bytes of a claim and the bytes of a proof, where the
functions that its deployment names answer: whether the verifier accepts. None where it gives no
verdict. -/
def _root_.Quod.Datum.Instance.verdict (catalogue : Catalogue) (deployed : Instance)
    (claim proof : List UInt8) : Option Bool :=
  if deployed.wellFormed catalogue then
    match catalogue.assembly deployed.deployment.choices deployed.deployment.capacity,
        parametersAt deployed.verifier deployed.naturals with
    | some ⟨_, a⟩, [.bytes, type, .bytes] =>
      let I := a.model.interpretation
      if a.model.IsProgram deployed.verifier deployed.naturals [.bytes, type, .bytes]
          (.tuple []) then
        match readValue I.formats deployed.deployment.choices.format type claim with
        | some (stated, []) =>
          ((meaning I deployed.verifier deployed.naturals
            (encodeAll I.carrier _ (deployed.given stated proof))).answered
              (catalogue.answers deployed.deployment I)).bind Demonstrandum.verdict
        | _ => none
      else none
    | _, _ => none
  else none

end

end Demonstrandum
