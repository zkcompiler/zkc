module

import Demonstrandum.Publication.Carried

/-!
# The operations of an interaction are no service's

What a verifier that a deployment carries asks, a service answers, and no service answers an
operation of the core (`Demonstrandum.Ownership.not_isInteraction`). The four operations of an
interaction are among those of the core. The sample of a prover is one too, and it is of no
interaction, so the converse fails. `QuodSchemesTests.Record.Instance` has the facts about the
programs that a deployment runs, at a verifier that is carried, at a prover, which is not, and at a
program that the model does not run.
-/

namespace DemonstrandumTests.Publication.Carried

open Demonstrandum Quod.Datum

-- An operation that a unit declares is of no interaction.
example : Core.isInteraction (.declared key% "tree.leaf") = false :=
  Ownership.not_isInteraction (by decide +kernel)

/-- **The operations of the core**: whether each is of an interaction, and whether a service can
answer it. -/
theorem core : [Core.send, Core.coin, Core.receive, Core.getCoin, Core.sample].map (fun operation =>
      (Core.isInteraction operation.key, Ownership.available operation.key)) =
    [(true, false), (true, false), (true, false), (true, false), (false, false)] := by
  decide +kernel

-- No service answers an operation of a kind of oracle message.
example (kind : Key) : Ownership.available (.ofKind kind .send) = false ∧
    Ownership.available (.ofKind kind .query) = false := ⟨rfl, rfl⟩

end DemonstrandumTests.Publication.Carried
