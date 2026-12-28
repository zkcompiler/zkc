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

end

end QuodLibrary.Transport
