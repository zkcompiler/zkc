module

public import QuodLibrary.Transport.Opening.Wrapper
import Quod.Datum.Check.Least

/-!
# The header of the wrappers over the line with commitments

A deployment over the line with commitments chooses the header of its two wrappers from the
vocabulary that it is given (`wrapperVocabulary`). A program is not refused for that choice: where
the wrapper with the whole vocabulary in its header is checked code, the wrapper that the deployment
makes is (`committedVerifier_checked`, `committedProver_checked`). So a scheme may use whatever its
vocabulary declares, in its claim and in what its stage gives, and the header leaves out what
nothing under it mentions.

Three items stand under the header, and each passes its check with it where it does with the whole
vocabulary, since the header declares what the item mentions (`Def.check_iff`, `Package.check_iff`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum QuodLibrary.Commitment

section

variable {whole : Vocabulary} {width capacity : Nat} {uses : List Use} {items : List Mention}

/-- What is mentioned under the header is in scope of it where it is in scope of the whole
vocabulary. -/
theorem wrapperVocabulary_declares {mentions : List Mention}
    (under : ∀ mention ∈ mentions, mention ∈ items)
    (declared : mentions.all whole.declaresMention = true) :
    mentions.all (wrapperVocabulary whole width capacity uses items).declaresMention = true :=
  List.all_eq_true.mpr fun _ named =>
    Vocabulary.declares_mentioned (List.all_eq_true.mp declared _ named) fun _ declares same =>
      Vocabulary.mem_mentioned declares
        (same ▸ List.mem_append_left _ (List.mem_append_left _ (under _ named)))

/-- A definition under the header passes the check with it. -/
theorem def_check {code : Def} {statement : Bool}
    (under : ∀ mention ∈ code.mentions, mention ∈ items)
    (checked : ({ code with vocabulary := whole } : Def).check statement = .ok ()) :
    ({ code with vocabulary := wrapperVocabulary whole width capacity uses items } : Def).check
      statement = .ok () :=
  (Def.check_iff checked (Vocabulary.holds_mentioned
    (Vocabulary.holds_self (Def.vocabulary_checked checked)) _)).mpr
      ⟨Vocabulary.mentioned_check (Def.vocabulary_checked checked) _,
        wrapperVocabulary_declares under (Def.mentions_declared checked)⟩

/-- A package under the header passes the check with it. -/
theorem package_check {code : Package} {statement : Bool}
    (under : ∀ mention ∈ code.mentions, mention ∈ items)
    (checked : ({ code with vocabulary := whole } : Package).check statement = .ok ()) :
    ({ code with vocabulary := wrapperVocabulary whole width capacity uses items } : Package).check
      statement = .ok () :=
  (Package.check_iff checked (Vocabulary.holds_mentioned
    (Vocabulary.holds_self (Package.vocabulary_checked checked)) _)).mpr
      ⟨Vocabulary.mentioned_check (Package.vocabulary_checked checked) _,
        wrapperVocabulary_declares under (Package.mentions_declared checked)⟩

end

public section

variable {whole : Vocabulary} {uses : List Use} {purpose : List UInt8}
  {profile width capacity : Nat} {signature : DescriptionSignature} {decision : Resolved}
  {statement : Bool}

/-- **The header refuses no verifier**: where the verifier in hand is checked code with the whole
vocabulary in the header of its wrapper, the one that a deployment makes is. -/
theorem committedVerifier_checked {programs : Programs} {verifier : Resolved} {reader : Def}
    (plain : plainSetups programs.naturals programs.claim uses = some reader)
    (checked : (committedVerifierIn whole uses purpose profile width capacity programs
      reader).checked whole statement = true)
    (given : committedVerifier whole uses purpose profile width capacity programs =
      some verifier) :
    verifier.checked whole statement = true := by
  rw [committedVerifier, plain, Option.map_some, Option.some.injEq] at given
  subst given
  simp only [committedVerifierIn, verifierInHand, checkingInHand, Resolved.checked, checkedAll,
    checkedPackages, ResolvedPackage.checked, Bool.and_eq_true, Check.passed_iff] at checked ⊢
  obtain ⟨⟨⟨⟨held, wrapper⟩, fits⟩, hears, decides, numbers,
    ⟨⟨⟨⟨-, reads⟩, readerFits⟩, readerSlots⟩, readerPackages⟩, done⟩,
    line, ⟨⟨⟨⟨-, keeps⟩, keeperFits⟩, keeperSlots⟩, keeperPackages⟩, ended⟩ := checked
  have kept := Vocabulary.holds_mentioned (held : whole.holds whole = true)
  exact ⟨⟨⟨⟨kept _, def_check (code := verifierDef .none _ _ _ _ _ _ _)
      (fun _ named => List.mem_append_left _ (List.mem_append_left _ named)) wrapper⟩, fits⟩,
    hears, decides, numbers,
    ⟨⟨⟨⟨kept _, def_check (fun _ named => List.mem_append_right _ named) reads⟩, readerFits⟩,
      readerSlots⟩, readerPackages⟩, done⟩,
    line, ⟨⟨⟨⟨kept _, package_check (code := checkingPackage .none uses)
      (fun _ named => List.mem_append_left _ (List.mem_append_right _ named)) keeps⟩, keeperFits⟩,
      keeperSlots⟩, keeperPackages⟩, ended⟩

/-- **The header refuses no prover**: where the sender in hand is checked code with the whole
vocabulary in the header of its wrapper, the one that a deployment makes is. -/
theorem committedProver_checked {uses : List CommittingUse} {speaker sender prover : Resolved}
    {reader : Def}
    (plain : plainSetups signature.naturals signature.claim (checkedUses uses) = some reader)
    (whole_given : committedProverIn whole uses purpose profile width capacity signature decision
      speaker reader = some sender)
    (checked : sender.checked whole statement = true)
    (given : committedProver whole uses purpose profile width capacity signature decision speaker =
      some prover) :
    prover.checked whole statement = true := by
  rw [committedProver, plain, Option.bind_some] at given
  unfold committedProverIn at whole_given given
  split at given
  · rename_i takes gives
    simp only [takes, gives, Option.some.injEq] at whole_given given
    subst whole_given given
    simp only [senderInHand, committingInHand, Resolved.checked, checkedAll, checkedPackages,
      ResolvedPackage.checked, Bool.and_eq_true, Check.passed_iff] at checked ⊢
    obtain ⟨⟨⟨⟨held, wrapper⟩, fits⟩, speaks, decides, numbers,
      ⟨⟨⟨⟨-, reads⟩, readerFits⟩, readerSlots⟩, readerPackages⟩, done⟩,
      line, ⟨⟨⟨⟨-, keeps⟩, keeperFits⟩, keeperSlots⟩, keeperPackages⟩, ended⟩ := checked
    have kept := Vocabulary.holds_mentioned (held : whole.holds whole = true)
    exact ⟨⟨⟨⟨kept _, def_check (code := senderDef .none _ _ _ _ _ _ _ _)
        (fun _ named => List.mem_append_left _ (List.mem_append_left _ named)) wrapper⟩, fits⟩,
      speaks, decides, numbers,
      ⟨⟨⟨⟨kept _, def_check (fun _ named => List.mem_append_right _ named) reads⟩, readerFits⟩,
        readerSlots⟩, readerPackages⟩, done⟩,
      line, ⟨⟨⟨⟨kept _, package_check (code := committingPackage .none uses)
        (fun _ named => List.mem_append_left _ (List.mem_append_right _ named)) keeps⟩,
        keeperFits⟩, keeperSlots⟩, keeperPackages⟩, ended⟩
  · cases given

end

end QuodLibrary.Transport
