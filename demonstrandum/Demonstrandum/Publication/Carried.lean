module

public import Demonstrandum.Publication
public import Demonstrandum.Publication.Services
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.World.Ownership

/-!
# The verifier that a deployment carries

A verifier that a deployment carries asks operations of the services alone
(`Catalogue.asks_services`), and no service answers an operation of the core
(`Catalogue.available_of_provided`). So three things that are asked of a verifier's code hold of
every verifier that a deployment carries, at every catalogue, and no kernel has to decide them:

- it asks nothing of an interaction, so it runs alone (`Catalogue.alone_of_carries`);
- it asks for no oracle message, so for none by a name that was not issued
  (`Catalogue.readsRightly_of_carries`);
- the model answers what it asks (`Catalogue.covers_of_carries`).

**What is asked of an instance** (`Instance.RunsAt`) then follows from its scheme: that the scheme
is admitted, and that its verifier has the types of the games at the scheme's naturals
(`Instance.RunsAt.of_admitted`). Nothing is said of the prover, which a deployment does not carry.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- An operation that a service can answer is none of an interaction: those are the core's. -/
theorem Ownership.not_isInteraction {key : OperationKey} (own : available key = true) :
    Core.isInteraction key = false := by
  cases key with
  | ofKind => cases own
  | declared key =>
    have other : ∀ taken : Key, available (.declared taken) = false → key ≠ taken := by
      rintro taken none rfl
      exact Bool.false_ne_true (none.symm.trans own)
    simp [Core.isInteraction, Core.publicPart, other key% "send" rfl, other key% "coin" rfl,
      other key% "receive" rfl, other key% "getCoin" rfl, Core.sendTo, Core.receiveFrom,
      other key% "sendTo" rfl, other key% "receiveFrom" rfl]

variable {catalogue : Catalogue} {v : Vocabulary} {a : Assembly v}

namespace Catalogue

variable {choices : DeploymentChoices} {capacity : Nat} {verifier : Resolved}
  (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
include means

/-- **No service of a deployment answers an operation of the core.** -/
theorem available_of_provided {key : OperationKey}
    (provided : key ∈ a.model.ideals.flatMap (·.provides)) : Ownership.available key = true := by
  obtain ⟨service, installed, provides⟩ := List.mem_flatMap.mp provided
  exact Ownership.noncore (Assembly.routes (valid_of_assembly means))
    (List.mem_map_of_mem (f := Ideal.service) installed) provides

variable (carried : catalogue.carries choices capacity verifier = true)
include carried

/-- **A verifier that a deployment carries runs alone**: it asks nothing of an interaction. -/
theorem alone_of_carries : verifier.alone = true :=
  List.all_eq_true.mpr fun _ asked => congrArg (!·) <|
    Ownership.not_isInteraction (available_of_provided means (asks_services means carried _ asked))

/-- **A verifier that a deployment carries asks for no oracle message**, so for none by a name that
was not issued. -/
theorem readsRightly_of_carries : Execution.readsRightly verifier = true := by
  have none : verifier.signature.interface.keys.any Execution.queriesKind = false :=
    List.any_eq_false.mpr fun key asked => by
      have own := available_of_provided means (asks_services means carried key asked)
      cases key with
      | ofKind => cases own
      | declared => exact Bool.false_ne_true
  simp [Execution.readsRightly, none]

/-- **The model of a deployment answers what a verifier that the deployment carries asks.** -/
theorem covers_of_carries : Execution.covers v a.model.serviceKeys verifier = true := by
  simp only [Execution.covers, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro key served
    simp only [Model.serviceKeys, List.cons_append, List.nil_append, List.mem_cons] at served
    rcases served with rfl | rfl | rfl | provided
    · rfl
    · rfl
    · rfl
    · have own := available_of_provided means provided
      cases key with
      | ofKind => cases own
      | declared => rfl
  · intro key asked
    simp only [Model.serviceKeys, List.contains_iff_mem, List.mem_append]
    exact .inr (.inr (.inr (.inr (asks_services means carried key asked))))

end Catalogue

/-- **What is asked of an instance holds at the assembly that the catalogue gives its deployment**,
where some deployment admits a scheme and makes the instance's verifier of it, and the verifier
takes as many naturals as the scheme has. -/
theorem _root_.Quod.Datum.Instance.RunsAt.of_admitted {deployed : Instance}
    {scheme : CheckedScheme} {deployment : Deployment} {claim witness : GroundTy}
    (formed : deployed.wellFormed catalogue = true)
    (meant : catalogue.assembly deployed.deployment.choices deployed.deployment.capacity =
      some ⟨v, a⟩)
    (verifier : scheme.GeneratedVerifier v deployment deployed.verifier ⟨claim, .bytes, witness⟩)
    (admitted : scheme.admitted v deployment = true)
    (naturals : deployed.naturals = scheme.naturals)
    (counted : scheme.naturals.length = deployed.verifier.signature.naturals) :
    deployed.RunsAt catalogue claim a := by
  have carried := (Bool.and_eq_true_iff.mp formed).2
  have programs := (Bool.and_eq_true_iff.mp admitted).2
  simp only [verifier.generated, Option.any, CheckedScheme.programAdmitted, Bool.and_eq_true]
    at programs
  refine .of_generated formed meant verifier (Catalogue.alone_of_carries meant carried)
    (Catalogue.readsRightly_of_carries meant carried) programs.2 naturals ?_
  simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨programs.1, counted⟩, Catalogue.covers_of_carries meant carried⟩

end

end Demonstrandum
