module

public import QuodLibrary.Transport.Unit
public import Demonstrandum.Statement.Catalogue.Prover

/-!
# The prover's part of the line

What the transport makes of the program that speaks (`proves`), beside the meaning of its unit: the
sender of the line at the purpose, the format, the slot and the capacity, around the program alone
where the deployment commits to nothing, and with the package that commits and presents where it
commits to something. It starts its line as the verifier in the same place does: from the purpose,
and then from the tag, the naturals and the claim. A coin is drawn from a slot, where the slot
reduces to its type (`Demonstrandum.coinReduces`).

A prover of the line speaks to nobody. It asks the hash of the line, what the programs of the
commitments ask to commit and to present, and what the program that speaks asks beside its
interaction, such as a sample (`asks_of_proves`). It is made at the settings that the unit takes,
and at no other (`proves_iff`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

@[expose] public section

/-- The prover that the line makes, at a slot and a capacity: the sender around the program that
speaks alone where nothing is committed to, and the sender that commits where something is. -/
def wrappedProver (width capacity : Nat) (whole : Vocabulary) (uses : List CommittingUse)
    (purpose : List UInt8) (format : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  if uses.isEmpty then lineProver purpose format width capacity signature speaker
  else committedProver whole uses purpose format width capacity signature decision speaker

/-- **What the line makes of the program that speaks**, at a slot and a capacity. -/
def proves (width capacity : Nat) : Proves where
  prover := wrappedProver width capacity
  decodes sizes := coinReduces sizes width

/-- What a prover runs of the unit at a use: none for slots of no bytes, which it does not
take. -/
def provingAt (use : UnitUse) (capacity : Nat) : Option PlacedProver :=
  match use.arguments with
  | [width] => if width = 0 then none else some { proves := some (proves width capacity) }
  | _ => none

end

public section

/-- **A prover of the line asks** the hash of the line, what the programs of the commitments ask to
commit and to present, and what the program that speaks asks. None of it is an interaction. -/
theorem asks_of_proves {width capacity : Nat} {whole : Vocabulary} {uses : List CommittingUse}
    {purpose : List UInt8} {format : Nat} {signature : DescriptionSignature}
    {decision speaker made : Resolved}
    (makes : wrappedProver width capacity whole uses purpose format signature decision speaker =
      some made) :
    ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false ∧
      (key = (hash width capacity).key ∨ key ∈ proversAsk uses ∨
        key ∈ speaker.signature.interface.keys) := by
  intro key asked
  unfold wrappedProver at makes
  split at makes
  · unfold lineProver at makes
    split at makes <;> cases makes
    have among : key = (hash width capacity).key ∨
        key ∈ speaker.signature.interface.keys ∧ Core.isInteraction key = false := by
      simpa [senderInstance, lineSender, leftOf, Resolved.signature, Signature.atInstance,
        Interface.at, InterfaceUse.read] using asked
    rcases among with rfl | ⟨spoken, local_⟩
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨local_, .inr (.inr spoken)⟩
  · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    unfold committedProverIn at makes
    split at makes <;> cases makes
    have among : key = (hash width capacity).key ∨
        ((key = Core.send.key ∨ key ∈ proversAsk uses) ∧ Core.isInteraction key = false) ∨
          key ∈ speaker.signature.interface.keys ∧ Core.isInteraction key = false := by
      simpa [senderInHand, senderDef, leftOf, committingPackage, Package.signature,
        Resolved.signature, Signature.atInstance, Interface.at] using asked
    rcases among with rfl | ⟨rfl | committed, local_⟩ | ⟨spoken, local_⟩
    · exact ⟨rfl, .inl rfl⟩
    · cases local_
    · exact ⟨local_, .inr (.inl committed)⟩
    · exact ⟨local_, .inr (.inr spoken)⟩

/-- What a prover runs of the unit at a use is of the bytes of a slot that the use gives. -/
theorem proves_of_provingAt {capacity : Nat} {use : UnitUse} {placed : PlacedProver}
    (runs : provingAt use capacity = some placed) :
    ∃ width, use.arguments = [width] ∧ width ≠ 0 ∧
      placed = { proves := some (proves width capacity) } := by
  unfold provingAt at runs
  split at runs
  · next width given =>
    split at runs <;> cases runs
    exact ⟨width, given, ‹_›, rfl⟩
  · cases runs

/-- What the line makes is what is asked beside the record of its unit. -/
theorem lawful_proves {width capacity : Nat} {use : UnitUse} (given : use.arguments = [width])
    (positive : width ≠ 0) :
    PlacedProver.Lawful { proves := some (proves width capacity) } record use capacity where
  alone := by
    rintro _ ⟨⟩ _ _ _ _ _ _ _ _ makes key asked
    exact (asks_of_proves makes key asked).1
  asks := by
    rintro _ ⟨⟩ _ uses _ _ _ _ _ _ makes key asked
    rcases (asks_of_proves makes key asked).2 with rfl | committed | spoken
    · refine .inl ⟨declarations width capacity, ?_, List.mem_cons_self⟩
      simp only [record, given]
      exact ite_eq_right positive
    · exact .inr (.inl (List.mem_flatMap.mp committed))
    · exact .inr (.inr spoken)

/-- **The transport makes provers where its meaning makes verifiers**, at every use and every
capacity, and nowhere else. -/
theorem proves_iff (use : UnitUse) (capacity : Nat) :
    ((provingAt use capacity).bind (·.proves)).isSome =
      ((meaning use capacity).bind (·.wraps)).isSome := by
  obtain ⟨_, _, arguments, _⟩ := use
  match arguments with
  | [] | _ :: _ :: _ => rfl
  | [width] =>
    by_cases empty : width = 0
    · simp [provingAt, meaning, empty]
    · simp [provingAt, meaning, empty, placed]

end

@[expose] public section

/-- The unit with what a prover runs of it. -/
def proving : ProvingUnit where
  record := record
  runs := provingAt
  lawful use capacity placed runs := by
    obtain ⟨width, given, positive, rfl⟩ := proves_of_provingAt runs
    exact lawful_proves given positive

end

end QuodLibrary.Transport
