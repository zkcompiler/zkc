module

public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Round.Means
public import QuodSchemes.RepeatedRound.Protocol

/-!
# A round repeated: the author's part of the round

What the author of a round says of it, of values of the types of its description. The wire, the
hearing and the decision are read off the description (`Demonstrandum.Source.Round`). What is left
is the meaning of the check (`passes_meaning`), which says what the decision gives
(`round_gives`), and the two conditions and the one error of the round (`roundArgument`): the
claim is true, and after the challenge the claim is true or the value said is the challenge.

The library gives that the code is the round read off the description (`round_code`), what the
decision of the code gives (`round_decides`), and what the loop asks of the round that it calls
(`round_callable`). The loop takes the export of the code from the author's part
(`Demonstrandum.Source.Round.Argument.detailed`), with the author's error (`roundArgument_within`).
-/

namespace QuodSchemes.RepeatedRound.Protocol

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {I : Interpretation vocabulary}

/-- The description is of one round that commits to nothing. -/
theorem round_isPlain : Round.isPlain Round.linked = true := by decide +kernel

/-- **The code of a round is the round read off its description**, at every size. -/
theorem round_code (top : Nat) : Round.Code I roundExport [top] :=
  .of_plain roundExport rfl round_isPlain

/-- **What the decision of a round gives**: whether the claim holds or the two values are the
same. The check gives it (`passes_meaning`), and the computation after it gives the empty tuple. -/
theorem round_gives {At : OracleLabel → Type} (behind : Round.Behind I At) (top : Nat)
    (claim : Bool) (said drawn : Fin (challengeSize top)) :
    Round.gives behind Round.linked [top] claim (said, drawn, ()) =
      some (claim || said == drawn) :=
  Round.gives_of_outcomes behind [some (.bool (claim || said == drawn)), some (.tuple [])]
    (And.intro (Round.valueOf_of_pure (passes_meaning top claim said drawn))
      (And.intro (Round.valueOf_pure _ _) trivial)) rfl

/-- **The decision of a round**, as the code computes it: at a Boolean claim and two values below
the size, the output claim that the claim holds or the values are the same. It is what the
decision read off the description gives (`round_gives`), since the decision performs nothing. -/
theorem round_decides (top : Nat) (claim : Bool) (said drawn : Fin (challengeSize top)) :
    linkedDecision I Round.linked [top] (.bool claim) (.tuple [.nat said.val, .nat drawn.val]) =
      pure (.bool (claim || said == drawn)) :=
  Round.decision_of_gives roundExport rfl round_isPlain (Round.nothingKnown I) claim
    (said, drawn, ()) (round_gives _ top claim said drawn)

/-- The conditions of a round: the claim is true, and after the challenge the claim is true or the
value said is the challenge. -/
def roundPoints {At : OracleLabel → Type} (top : Nat) (claim : Bool) :
    Round.Points I At false (Round.wire Round.linked [top]) :=
  (claim = true, fun (said : Fin (challengeSize top)) =>
    (claim = true, fun (drawn : Fin (challengeSize top)) => claim = true ∨ said = drawn))

section Soundness

variable [∀ type, SampleableType (CoinOf I type)]

/-- A uniform challenge is a given value with one in the size. -/
theorem challenge_guessed (top : Nat)
    (coin : GroundTy.isCoin vocabulary.coinType (.bounded (challengeSize top)) = true)
    (said : Fin (challengeSize top)) :
    Pr{let drawn ← $ᵗ (CoinOf I ⟨.bounded (challengeSize top), coin⟩)}[said = drawn] ≤
      1 / (challengeSize top : ENNReal) := by
  refine le_of_eq (Eq.trans (prEvent_congr _ _ _ fun drawn => eq_comm) ?_)
  refine (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf I ⟨.bounded (challengeSize top), coin⟩) said).trans ?_
  show ((Nat.card (Fin (challengeSize top)) : Nat) : ENNReal)⁻¹ = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div]

/-- **The author's part**: a claim that holds after a round held before it, but for one challenge
in the size. -/
noncomputable def roundArgument {At : OracleLabel → Type} (behind : Round.Behind I At)
    (top : Nat) : Round.Argument behind Round.linked [top]
      (fun claim : Bool => claim = true) (fun output : Bool => output = true) where
  points := roundPoints top
  errors := (1 / (challengeSize top : ENNReal), ())
  start _ held := held
  sound _ said := ⟨id, fun coins fails => (Round.prEvent_after_last _ _).trans_le
    ((prEvent_mono _ _ _ fun _ held => held.resolve_left fails).trans
      (challenge_guessed top coins.1 said)), fun _ => trivial⟩
  finish claim := fun (said, drawn, ()) output accepted held => by
    have passes := Option.some.inj ((round_gives behind top claim said drawn).symm.trans accepted)
    exact (Bool.or_eq_true_iff.mp (passes.trans held)).imp_right beq_iff_eq.mp

/-- The error of a round is one in the size, at its one block. -/
theorem roundArgument_within {At : OracleLabel → Type} (behind : Round.Behind I At) (top : Nat) :
    (roundArgument behind top).errors.Within (1 / (challengeSize top : ENNReal)) :=
  ⟨le_rfl, trivial⟩

end Soundness

/-- **What the loop asks of the round**, at every reading, everything kept and every claim. -/
theorem round_callable {Message Inner Kept : Type} (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) (top : Nat) (claim : Val I.carrier × Kept) :
    roundExport.CallableAt I read keeping [top] claim :=
  Round.callableAt_of_plain roundExport rfl round_isPlain read keeping claim

/-- **A round starts with a value heard**, as its first step says. -/
theorem round_hears {Message Inner Kept : Type} (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) (top : Nat) (claim : Val I.carrier × Kept) :
    ∃ next, (roundExport.detailedAt I read keeping [top]).hearing claim = .hear next :=
  (round_callable read keeping top claim).starts

end

end QuodSchemes.RepeatedRound.Protocol
