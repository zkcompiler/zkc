module

public import ZkcFormal.Transfer.Statement
public import ZkcFormal.Written.Fees

@[expose] public section

/-!
A judgment by fees is a round-by-round judgment.

The published bound of a written goal is proved from the judgment by fees (`Fees.judgment`):
along every run, each effect pays a fee for the replies that it excludes, within what its
occurrence is allowed, and the fees add up to at most a budget. The transfer to the keyed game
asks a round-by-round judgment (`RoundByRound`). The first gives the second
(`roundByRound_of_fees`): doom is "judged by fees, within some budget, to end lost", and the
error of a coin is any number at or above the allowance of its occurrence, one for a coin that
someone hears and one for a coin that nobody hears. So a protocol is judged once at `written`,
and the judgment that its published goal rests on is the premise of the transfer
(`roundByRound_of_judgedUnder`).

The hypothesis beside the judgment is on the coins that the verifier asks (`CoinsWithin`): each
has a sampler, since a judgment by fees may charge nothing at a coin without one and the game
cannot draw it; and its allowance is within the error of its kind. The two errors are apart
because the transfer multiplies the error of a heard coin by the adversary's queries and adds
the error of a coin that nobody hears once.
-/


namespace ZkcFormal.Transfer
open Zkc.Core Zkc.Subject OracleComp ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open ZkcFormal.Written.Goal.Internal
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins Out : Type}

/-- **Every coin that a process asks has a sampler, and its allowance is within the error of
its kind**: `heard` where someone hears the coin, `unheard` where nobody does. -/
def CoinsWithin (draws : LawDraws M) (allowance : Occurrence → ℚ≥0)
    (heard unheard : Occurrence → ℝ≥0∞) (p : Program M Out) : Prop :=
  ∀ law hearers at_ operands payload τ,
    Asks (.own (.coin law) hearers at_ operands payload τ) p →
    (∃ draw, draws law operands payload τ = some draw) ∧
      toProbability (allowance at_) ≤ (if hearers = [] then unheard at_ else heard at_)

/-- **Doom by fees**: what is left of the run is judged by fees, within some budget, to end
lost, and its coins have samplers and allowances within the errors. -/
def FeeDoomed (draws : LawDraws M) (allowance : Occurrence → ℚ≥0)
    (heard unheard : Occurrence → ℝ≥0∞) (lost : Ins → Out → Prop)
    (ins : Ins) (p : Program M Out) : Prop :=
  (∃ budget, p.interpret (Fees.judgment draws allowance) (fun out _ => lost ins out)
    (fun _ _ => True) budget) ∧ CoinsWithin draws allowance heard unheard p

/-- **A judgment by fees is a round-by-round judgment.** For a family of processes whose
rejected statements are judged by fees, each within a budget, to end lost, under samplers that
give what the world permits, and whose asked coins have samplers and allowances within
`heard` and `unheard`: the family has a round-by-round judgment with those errors. -/
noncomputable def roundByRound_of_fees (verifier : Ins → Program M Out) (draws : LawDraws M)
    (rejected : Ins → Prop) (lost : Ins → Out → Prop) (allowance : Occurrence → ℚ≥0)
    (heard unheard : Occurrence → ℝ≥0∞) (budget : Ins → ℚ≥0)
    (judged : ∀ ins, rejected ins →
      (verifier ins).interpret (Fees.judgment draws allowance) (fun out _ => lost ins out)
        (fun _ _ => True) (budget ins))
    (served : Served (lawSamplers M draws) (Permitted M))
    (within : ∀ ins, rejected ins → CoinsWithin draws allowance heard unheard (verifier ins)) :
    RoundByRound M verifier draws rejected lost heard unheard where
  doomed := FeeDoomed draws allowance heard unheard lost
  start ins rej := ⟨⟨budget ins, judged ins rej⟩, within ins rej⟩
  kept := by
    intro ins op k doomed notCoin reply replied
    obtain ⟨⟨b, fee, bad, _, pays, next⟩, coins⟩ := doomed
    have notBad : ¬ bad reply := by
      rcases pays.1 with ⟨_, nothing⟩ | ⟨draw, has, _⟩
      · exact nothing reply
      · rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
          simp [lawSamplers, isCoin] at has notCoin
    refine ⟨⟨b - fee, next reply ?_ notBad⟩, fun law hearers at_ operands payload τ asks =>
      coins law hearers at_ operands payload τ (.later op k reply asks)⟩
    rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
    · exact trivial
    · exact replied
    · simp [isCoin] at notCoin
    · exact replied
    · exact replied
    · exact trivial
    · exact trivial
  coin := by
    intro ins law hearers at_ operands payload τ k doomed
    obtain ⟨⟨b, fee, bad, _, ⟨pays, feeLe⟩, next⟩, coins⟩ := doomed
    obtain ⟨⟨draw, has⟩, allowed⟩ := coins law hearers at_ operands payload τ (.here k)
    refine ⟨draw, has, ?_⟩
    have sampler : lawSamplers M draws (.own (.coin law) hearers at_ operands payload τ) =
        some draw := has
    have mono : Pr{let value ← draw}[¬FeeDoomed draws allowance heard unheard lost ins (k value)] ≤
        Pr{let value ← draw}[bad value] := by
      apply prEvent_mono_of_support
      intro v drawn notDoomed
      by_contra notBad
      exact notDoomed ⟨⟨b - fee, next v
        (served.allowed_of_drawn (.own (.coin law) hearers at_ operands payload τ) draw sampler
          v drawn) notBad⟩, fun law' hearers' at' operands' payload' τ' asks =>
        coins law' hearers' at' operands' payload' τ' (.later _ k v asks)⟩
    have paid : Pr{let value ← draw}[bad value] ≤ toProbability fee := by
      rcases pays with ⟨_, nothing⟩ | ⟨draw', has', le⟩
      · rw [prEvent_eq_zero_of_forall_mem_support draw bad fun v _ => nothing v]
        exact zero_le
      · rw [sampler] at has'
        cases has'
        exact le
    have capped : toProbability fee ≤ toProbability (allowance at_) :=
      toProbability_mono feeLe
    exact mono.trans (paid.trans (capped.trans allowed))
  ended := by
    intro ins out doomed
    obtain ⟨⟨_, lostAt⟩, _⟩ := doomed
    exact lostAt

variable (M) {pkg : Package V} {scheme : WrittenRoot pkg} (app : ShortApplication scheme)
  (draws : LawDraws M)

/-- **A written goal's judgment by fees is a round-by-round judgment of its verifier**, at a
path. The family is the installed verifier at the inputs that the goal's telescope ranges over;
a rejected statement is one that the goal rejects; the verifier never returns at doom; and the
errors are any that the allowances of its coins at that path are within. -/
noncomputable def roundByRound_of_judgedUnder {allowance : List Frame → Occurrence → ℚ≥0}
    {budget : ℚ≥0} (judged : Fees.JudgedUnder M app draws allowance budget) (path : List Frame)
    (heard unheard : Occurrence → ℝ≥0∞)
    (served : Served (lawSamplers M draws) (Permitted M))
    (within : ∀ xs, Given M scheme.verifier scheme.entry.header.ins xs →
      Soundness.Rejected M app pkg.installed app.relation.member xs →
      CoinsWithin draws (allowance path) heard unheard
        (roleMeaning M pkg.installed scheme.entry.member scheme.verifier path xs)) :
    RoundByRound M
      (fun ins : {xs // Given M scheme.verifier scheme.entry.header.ins xs} =>
        roleMeaning M pkg.installed scheme.entry.member scheme.verifier path ins.1)
      draws (fun ins => Soundness.Rejected M app pkg.installed app.relation.member ins.1)
      (fun _ _ => False) heard unheard :=
  roundByRound_of_fees _ draws _ _ (allowance path) heard unheard (fun _ => budget)
    (fun ins rejected => inputs_given M _ _ _ (judged path) ins.1 ins.2 rejected) served
    (fun ins rejected => within ins.1 ins.2 rejected)

end ZkcFormal.Transfer
