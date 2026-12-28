module

import Demonstrandum.Publication.Carried
import DemonstrandumTests.Bridge.World.UnderProvider

/-!
# What no service answers

What a verifier that a deployment carries asks, a service answers. No service answers an operation
of the core, or one of a kind of oracle message (`core`, `ofKind`).

The operations of an interaction are among these (`Demonstrandum.Ownership.not_isInteraction`): six
of the core's seven, and the sending and the receiving of a message. The converse fails: the sample
of a prover and the query of a message are of no interaction, and no service answers them. So a
verifier that is carried runs alone, and it asks for no message by a name that was not issued. A
program that asks for one at a handle that it made itself does not read the table of messages
rightly, and no deployment carries it (`leaking_apart`).

`QuodSchemesTests.Record.Instance` has the facts about the programs that a deployment runs: at a
verifier that is carried, at a prover, which is not, and at a program that does not run alone and
that the model does not run.
-/

namespace DemonstrandumTests.Publication.Carried

open Demonstrandum Quod.Datum
open DemonstrandumTests.Bridge.World.UnderProvider (leakingInHand leaking_reads)

-- An operation that a unit declares is of no interaction.
example : Core.isInteraction (.declared key% "tree.leaf") = false :=
  Ownership.not_isInteraction (by decide +kernel)

/-- **Every operation of the core**: whether it is of an interaction, and whether a service can
answer it. -/
theorem core : Core.vocabulary.operations.map (fun operation =>
      (operation.key, Core.isInteraction operation.key, Ownership.available operation.key)) =
    [(Core.coin.key, true, false), (Core.send.key, true, false), (Core.sample.key, false, false),
      (Core.sendTo.key, true, false), (Core.getCoin.key, true, false),
      (Core.receive.key, true, false), (Core.receiveFrom.key, true, false)] := by
  decide +kernel

/-- **Every operation of a kind of oracle message**, in the same way. -/
theorem ofKind (kind : Key) : [KindOperation.send, .receive, .query].map (fun operation =>
      (Core.isInteraction (.ofKind kind operation), Ownership.available (.ofKind kind operation))) =
    [(true, false), (true, false), (false, false)] := rfl

-- A kind gives these three operations and no other.
example (operation : KindOperation) : operation ∈ [KindOperation.send, .receive, .query] := by
  cases operation <;> decide

/-- **No deployment carries code that asks for a message at a handle that it made.** -/
theorem leaking_apart {catalogue : Catalogue} {choices : DeploymentChoices} {capacity : Nat}
    {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩) :
    catalogue.carries choices capacity leakingInHand = false :=
  Bool.eq_false_iff.mpr fun carried => Bool.false_ne_true
    (leaking_reads.symm.trans (Catalogue.readsRightly_of_carries means carried))

end DemonstrandumTests.Publication.Carried
