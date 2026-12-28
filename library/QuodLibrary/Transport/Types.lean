module

public import QuodLibrary.Transport.Proving
public import Demonstrandum.Statement.Games
import QuodLibrary.Transport.Sender
import Demonstrandum.Semantics.Types.Instantiate

/-!
# What the programs of the line take and give

The verifier and the prover that the line makes of the programs of a scheme have the types of the
games, whatever the deployment commits to. At naturals the verifier takes a tag, a claim and the
bytes of a proof, and gives the output of the protocol (`types_of_wraps`). The prover takes a tag, a
claim and a witness, which is what the program that speaks takes beside the claim, and gives the
bytes of a proof (`types_of_proves`). Each takes as many naturals as the protocol.

**What their check says of what they are made of.** A verifier of the line is a wrapper of fixed
code around two programs, and the check of code in hand asks that what it is around fits the header
of the wrapper. So where the verifier is checked, the claim is data and has a value
(`claim_of_wraps`), and where nothing is committed to, the program that hears draws coins and
receives and asks nothing else, and the decision asks nothing (`asks_of_lineEntry`). Where a prover
is checked, the witness that it takes has a value (`witness_of_proves`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

public section

variable {width capacity : Nat} {whole : Vocabulary} {purpose : List UInt8} {format : Nat}

/-- **What a verifier of the line takes and gives**, whatever is committed to: at as many naturals
as the programs, a tag, their claim and the bytes of a proof, and their output. -/
theorem types_of_wraps {uses : List Use} {programs : Programs} {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made)
    (naturals : List Nat) : made.signature.naturals = programs.naturals ∧
      parametersAt made naturals = [.bytes, programs.claim.eval naturals [] [], .bytes] ∧
        made.signature.result.eval naturals [] [] = programs.output.eval naturals [] [] := by
  unfold wrapped at makes
  split at makes
  · cases makes
    exact ⟨rfl, lineInstance_types ..⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp makes
    refine ⟨rfl, ?_⟩
    simp only [committedVerifierIn, verifierInHand, parametersAt, Resolved.signature,
      Signature.atInstance, verifierDef, List.map_cons, List.map_nil, Ty.eval_atInstance_unscoped]
    exact ⟨rfl, rfl⟩

/-- **What a prover of the line takes and gives**, whatever is committed to: at as many naturals as
the protocol, a tag, its claim and the witness of the program that speaks, and bytes. -/
theorem types_of_proves {uses : List CommittingUse} {signature : DescriptionSignature}
    {decision speaker made : Resolved}
    (makes : wrappedProver width capacity whole uses purpose format signature decision speaker =
      some made) (naturals : List Nat) : made.signature.naturals = signature.naturals ∧
      ∃ stated witness, speaker.signature.parameters = [stated, witness] ∧
        parametersAt made naturals =
          [.bytes, signature.claim.eval naturals [] [], witness.eval naturals [] []] ∧
        made.signature.result.eval naturals [] [] = .bytes := by
  unfold wrappedProver at makes
  split at makes
  · unfold lineProver at makes
    split at makes
    · next stated witness parameters =>
      cases makes
      exact ⟨rfl, stated, witness, parameters, senderInstance_types ..⟩
    · cases makes
  · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    unfold committedProverIn at makes
    split at makes
    · next stated witness _ _ _ parameters _ =>
      cases makes
      refine ⟨rfl, stated, witness, parameters, ?_⟩
      simp only [senderInHand, parametersAt, Resolved.signature, Signature.atInstance, senderDef,
        List.map_cons, List.map_nil, Ty.eval_atInstance_unscoped]
      exact ⟨rfl, rfl⟩
    · cases makes

/-! ## What the check of the two says -/

/-- **A checked verifier of the line is of a claim that is data and has a value**, whatever is
committed to. -/
theorem claim_of_wraps {uses : List Use} {programs : Programs} {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made)
    {v : Vocabulary} (checked : made.checked v = true) :
    programs.claim.isData (fun _ => false) = true ∧
      programs.claim.inhabited (fun _ => false) = true := by
  have fits : ∃ header : Header, ∃ interfaces slots packages,
      header.families.head? = some ⟨0, .data⟩ ∧ header.fits v programs.naturals
        [programs.claim, programs.transcript, programs.output] interfaces slots packages = true := by
    unfold wrapped at makes
    split at makes
    · cases makes
      simp only [lineEntry, lineInstance, Resolved.checked, Bool.and_eq_true] at checked
      exact ⟨_, _, _, _, rfl, checked.1.1.2⟩
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp makes
      simp only [committedVerifierIn, verifierInHand, Resolved.checked, Bool.and_eq_true] at checked
      exact ⟨_, _, _, _, rfl, checked.1.1.2⟩
  obtain ⟨header, _, _, _, first, fitted⟩ := fits
  obtain ⟨others, families⟩ := List.head?_eq_some_iff.mp first
  simp only [Header.fits, families, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
    TypeClass.admitsWritten] at fitted
  have claimed := fitted.1.1.1.1.1.1.2.1.2
  exact ⟨claimed.2, claimed.1⟩

/-- **A checked prover of the line takes a witness that has a value**, whatever is committed to. -/
theorem witness_of_proves {uses : List CommittingUse} {signature : DescriptionSignature}
    {decision speaker made : Resolved}
    (makes : wrappedProver width capacity whole uses purpose format signature decision speaker =
      some made) {v : Vocabulary} (checked : made.checked v = true) :
    ∃ stated witness, speaker.signature.parameters = [stated, witness] ∧
      witness.inhabited (fun _ => false) = true := by
  unfold wrappedProver at makes
  split at makes
  · unfold lineProver at makes
    split at makes
    · next stated witness parameters =>
      cases makes
      simp only [senderInstance, lineSender, Resolved.checked, Header.fits, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, TypeClass.admitsWritten] at checked
      exact ⟨stated, witness, parameters, checked.1.1.2.1.1.1.1.1.1.2.2.1.2.1⟩
    · cases makes
  · obtain ⟨_, -, makes⟩ := Option.bind_eq_some_iff.mp makes
    unfold committedProverIn at makes
    split at makes
    · next stated witness _ _ _ parameters _ =>
      cases makes
      simp only [senderInHand, senderDef, Resolved.checked, Header.fits, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, TypeClass.admitsWritten] at checked
      exact ⟨stated, witness, parameters, checked.1.1.2.1.1.1.1.1.1.2.2.1.2.1⟩
    · cases makes

/-- **What the two programs of a checked verifier of the line ask**, where nothing is committed to:
the one that hears draws coins and receives, and the decision asks nothing. Each fills a slot of the
wrapper, which leaves nothing else open. -/
theorem asks_of_lineEntry {hearing decision : Resolved} {naturals : Nat}
    {claim transcript output : Ty} {v : Vocabulary}
    (checked : (lineEntry purpose format width capacity hearing decision naturals
      [claim, transcript, output] []).checked v = true) :
    (∀ key ∈ hearing.signature.interface.keys, key ∈ [Core.coin.key, Core.receive.key]) ∧
      decision.signature.interface.keys = [] := by
  simp only [lineEntry, lineInstance, lineVerifier, Resolved.checked, Header.fits,
    List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Signature.fills, Interface.within,
    List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨-, -, -, hears⟩, ⟨-, -, -, decides⟩, -⟩ := checked.1.1.2.1.1.2
  exact ⟨hears, List.eq_nil_iff_forall_not_mem.mpr fun key asked => by
    simpa [Signature.atInstance, decisionSlot, Interface.at, InterfaceUse.read] using
      decides key asked⟩

end

end QuodLibrary.Transport
