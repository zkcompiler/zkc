module

public import ZkcFormal.Committed.WrittenReduction
public import ZkcFormal.Committed.ExtractionReduction
public import ZkcFormal.Committed.HashOnly
public import ZkcFormal.Committed.HashCount
public import ZkcFormal.Transfer

@[expose] public section

/-!
The theorem of `committed`: a reader that checks openings against a commitment module is sound
in the committed game when the written verifier (the same reader under the ideal service, with
a table in the place of each token) is sound for every keyed table, and the module has an
extraction bound.

- `commitStep` proves the statement `CommitStep` of `ZkcFormal/Committed/Statement.lean` for
  every commitment module. The committed game is run with a flag for "a check passed on an
  opening that disagrees with the extraction" (`committedGameChecked`). A win without the flag
  is a win of the written verifier (`term1_le_written`); the flag is the module's extraction
  event (`term2_le_extract`); the bound is their sum.
- `written_of_roundByRound` gives the hypothesis about the written verifier from a
  round-by-round judgment of it, by `ZkcFormal.Transfer.transferByCoins`.
- `committed_of_roundByRound` is the two composed: from a round-by-round judgment of the
  written verifier and the module's extraction bound to the committed bound
  `(Q + k) · error + unheardError + εS ((Q + 1) · (inputs + sent)) (Qh + own)`.
- A module's extraction bound need only be shown of a game over the hash alone, for a
  computation with the hash and the naming of tokens: the adversary's uniform choices are fixed
  (`Commitment.extracts_of_fixed`, `ZkcFormal/Committed/FixedChoices.lean`), and the lazy oracle
  and the cache over a uniform hash give one distribution (`Commitment.extracts_of_hashGame`,
  `ZkcFormal/Committed/CacheOverlay.lean` and `HashOnly.lean`). `ZkcFormal/Tree.lean` has the
  module of a hash tree, whose bound is shown so.
- The hypothesis on the reader's hash queries follows from a count of its requests and a bound
  on the checks that its requests can be (`committedRun_hashBound`,
  `ZkcFormal/Committed/HashCount.lean`).
-/

namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal Classical

/-- **The theorem of `committed`**, for every commitment module. -/
theorem commitStep {V : Vocabulary} {M : Model V} (S : Commitment M) : CommitStep S := by
  intro Ins InsW Out Code _ _ dec T draws I holds reader valid rejected lost
    εw εS inputs sent own hDet hInputs hSent hNoPair hKnown hholds hHoldsLen hOwn
    hWritten hExtracts Q Qh adversary hQ hQh
  rw [prEvent_randomOracleLoggedRun_fst]
  rw [← fst_map_committedGameChecked (T := T) (S := S) (draws := draws) holds reader adversary]
  rw [simulateQ_map, StateT.run_map]
  simp only [Functor.map_map]
  have hSplit :
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (committedGameChecked T S draws holds reader adversary)).run ∅}[
          CommittedWins I.beside valid rejected lost r.1.1] ≤
      Pr{let r ← (simulateQ (ofFn (CCell T S)).romImpl
            (committedGameChecked T S draws holds reader adversary)).run ∅}[
          (CommittedWins I.beside valid rejected lost r.1.1 ∧ r.1.2 = false) ∨ r.1.2 = true] := by
    refine prEvent_mono _ _ _ fun r hr => ?_
    cases hbad : r.1.2 with
    | false => exact Or.inl ⟨hr, rfl⟩
    | true => exact Or.inr rfl
  refine hSplit.trans ((prEvent_or_le _ _ _).trans ?_)
  exact add_le_add
    (term1_le_written hDet hInputs hSent hNoPair hKnown hholds hWritten Q adversary hQ)
    (term2_le_extract hInputs hSent hKnown hHoldsLen hOwn hExtracts Q Qh adversary hQ hQh)

/-- **The written verifier's soundness from its round-by-round judgment**: the transfer's
conclusion, taken at the written verifier, is the hypothesis that `CommitStep` asks about the
written stage, for every table whose key determines its view. None of the hypotheses mentions
the table. -/
theorem written_of_roundByRound {V : Vocabulary} {M : Model V} (S : Commitment M)
    {Ins InsW Out Code : Type} [Fintype Code] [Nonempty Code] (dec : Decoding M Code)
    (draws : LawDraws M) (I : S.Tokens Ins InsW) (reader : Ins → Program M Out)
    (valid rejected : InsW → Prop) (lost : InsW → Out → Prop)
    (heard unheard δ : Occurrence → ℝ≥0∞) (error unheardError : ℝ≥0∞) (k : ℕ)
    (judgment : RoundByRound M (S.written I reader) draws rejected lost heard unheard)
    (ratio : letI := SampleableType.ofFintype Code; HeardRatio dec draws δ (S.written I reader))
    (above : ∀ at_, heard at_ * (1 + δ at_) ≤ error)
    (heardAtMost : ∀ insw, HeardAtMost k (S.written I reader insw))
    (within : ∀ insw, UnheardWithin unheard unheardError (S.written I reader insw))
    (uniform : UniformLaws draws) :
    ∀ Tw : KeyedTable M InsW dec, Tw.Determines →
      Sound Tw draws (S.written I reader) valid rejected lost
        (fun Q => (Q + k : ℕ) * error + unheardError) :=
  fun Tw determines =>
    transferByCoins M (S.written I reader) Code dec Tw draws valid rejected lost heard unheard δ
      error unheardError k determines judgment ratio above heardAtMost within uniform

/-- **The committed reader's soundness from the written verifier's round-by-round judgment
and the module's extraction bound.** -/
theorem committed_of_roundByRound {V : Vocabulary} {M : Model V} (S : Commitment M)
    {Ins InsW Out Code : Type} [Fintype Code] [Nonempty Code] (dec : Decoding M Code)
    (T : KeyedTable M Ins dec) (draws : LawDraws M) (I : S.Tokens Ins InsW)
    (holds : T.Key → List (S.Cfg × S.Digest)) (reader : Ins → Program M Out)
    (valid rejected : InsW → Prop) (lost : InsW → Out → Prop)
    (εS : ℕ → ℕ → ℝ≥0∞) (inputs sent own : ℕ)
    (heard unheard δ : Occurrence → ℝ≥0∞) (error unheardError : ℝ≥0∞) (k : ℕ)
    (determines : T.Determines)
    (inputsLe : ∀ ins, (I.inputs ins).length ≤ inputs)
    (sentLe : ∀ ins, CountedAtMost (I.isToken) sent (reader ins))
    (noPair : ∀ ins, CountedAtMost (I.isPair) 0 (reader ins))
    (known : ∀ ins, I.ChecksKnown (I.inputs ins) (reader ins))
    (holdsKey : ∀ ins view s, holds (T.key ins view s) =
      if (tokensOf I ins view).length ≤ inputs + sent then tokensOf I ins view else [])
    (holdsLe : ∀ key, (holds key).length ≤ inputs + sent)
    (hashLe : ∀ ins messages,
      IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) own)
    (judgment : RoundByRound M (S.written I reader) draws rejected lost heard unheard)
    (ratio : letI := SampleableType.ofFintype Code; HeardRatio dec draws δ (S.written I reader))
    (above : ∀ at_, heard at_ * (1 + δ at_) ≤ error)
    (heardAtMost : ∀ insw, HeardAtMost k (S.written I reader insw))
    (within : ∀ insw, UnheardWithin unheard unheardError (S.written I reader insw))
    (uniform : UniformLaws draws)
    (extracts : S.Extracts εS) :
    CommittedSound T S draws holds I.beside reader valid rejected lost
      fun Q Qh => ((Q + k : ℕ) * error + unheardError) +
        εS ((Q + 1) * (inputs + sent)) (Qh + own) :=
  commitStep S Ins InsW Out Code dec T draws I holds reader valid rejected lost
    (fun Q => (Q + k : ℕ) * error + unheardError) εS inputs sent own determines inputsLe sentLe
    noPair known holdsKey holdsLe hashLe
    (written_of_roundByRound S dec draws I reader valid rejected lost heard unheard δ error
      unheardError k judgment ratio above heardAtMost within uniform)
    extracts

end ZkcFormal.Committed
