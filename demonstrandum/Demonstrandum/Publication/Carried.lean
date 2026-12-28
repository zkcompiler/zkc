module

public import Demonstrandum.Bridge.World.Safety
public import Demonstrandum.Publication.Services
import Demonstrandum.Bridge.World.Declared
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.World.Ownership

/-!
# The programs that a deployment runs

What is asked of a program's code, beside that it is checked, holds of every program of a
deployment, at every catalogue, and no kernel has to decide it.

**The model of a deployment runs every checked program that runs alone**
(`Catalogue.runsCode_of_checked`). Checked code asks declared operations. One of an interaction it
does not ask, where it runs alone, the store answers the query of an oracle message, and every
operation that a unit of the deployment declares is one of a service. So it is with a verifier and
with a prover.

**A verifier that a deployment carries** asks operations of the services alone
(`Catalogue.asks_services`), and no service answers an operation of the core:

- it asks nothing of an interaction, so it runs alone (`Catalogue.alone_of_carries`);
- it asks for no oracle message, so for none by a name that was not issued
  (`Catalogue.readsRightly_of_carries`).

What is asked of an instance (`Instance.RunsAt`) then follows from the admission of its scheme
(`Instance.RunsAt.of_admitted`, in `Demonstrandum.Publication`).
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

/-- **The model of a deployment runs every checked program that runs alone**, at as many naturals as
the program takes. -/
theorem runsCode_of_checked {statement : Bool} {code : Resolved} {naturals : List Nat}
    (checked : code.checked v statement = true) (alone : code.alone = true)
    (counted : naturals.length = code.signature.naturals) :
    a.model.runsCode statement naturals code = true := by
  simp only [Model.runsCode, Execution.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨checked, counted⟩, fun key served => ?_, fun key asked => ?_⟩
  · simp only [Model.serviceKeys, List.cons_append, List.nil_append, List.mem_cons] at served
    rcases served with rfl | rfl | rfl | provided
    · rfl
    · rfl
    · rfl
    · have own := available_of_provided means provided
      cases key with
      | ofKind => cases own
      | declared => rfl
  · have apart : Core.isInteraction key = false := by
      simpa using List.all_eq_true.mp alone key asked
    simp only [Model.serviceKeys, List.contains_iff_mem, List.mem_append, List.mem_singleton]
    rcases Resolved.asks_of_checked checked asked apart with
      rfl | stored | ⟨declaration, member, rfl⟩
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inl stored
    · obtain ⟨placed, found, rfl, -⟩ := placed_of_assembly means
      obtain ⟨data, here, owned⟩ := List.mem_flatMap.mp (mem_orderBy.mp member)
      obtain ⟨unit, inside, rfl⟩ := List.mem_map.mp here
      obtain ⟨use, listed, places⟩ := (mem_placed_iff found).mp inside
      exact .inr (.inr (.inr (.inr
        (provided_of_assembly means listed places (List.mem_map_of_mem owned)))))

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

end Catalogue

end

end Demonstrandum
