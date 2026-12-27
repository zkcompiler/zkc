module

public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Theory.Speaking.Bound

/-!
# One run at chosen coins

A bound of zero on a speaker holds at every choice of its coins
(`Demonstrandum.FailsAtMost.chosen`). So one choice at which the hearing does not take what the
speaker says refutes the bound, and the kernel computes that one run (`takes`).
-/

namespace DemonstrandumTests

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A choice of a value of each type of a challenge or of a sample, which at one type is `value`. -/
noncomputable def choosing {v : Vocabulary} {I : Interpretation v}
    [∀ type, SampleableType (CoinOf I type)] {coin : CoinTypeOf v} (value : CoinOf I coin)
    (type : CoinTypeOf v) : CoinOf I type :=
  if same : type = coin then same ▸ value
  else Classical.choice (SampleableType.nonempty (CoinOf I type))

variable {ι CoinType Message Transcript α : Type} {own : OracleSpec.{0, 0} ι}
  {Coin : CoinType → Type} [DecidableEq CoinType]

/-- Whether a speaker at chosen challenges, no operation of its own answered, says and awaits what
a hearing hears, up to a transcript that a test takes. -/
def takes (hearing : Hearing Message CoinType Coin Transcript) (test : Transcript → Bool)
    (choose : (type : CoinType) → Coin type) (speaker : Speaking own Message Coin α) : Bool :=
  match Speaking.said (⟨fun _ => none⟩ : QueryImpl own Option) (fun _ type => some (choose type))
      speaker [] with
  | some (_, path) =>
    match hearing.advance path with
    | some (.done transcript) => test transcript
    | _ => false
  | none => false

/-- **What passes with no error is taken at every choice of the challenges**, by every test that
takes what the bound says of a transcript. So one choice at which it is not taken refutes the
bound. -/
theorem takes_of_passes [∀ type, SampleableType (Coin type)]
    {hearing : Hearing Message CoinType Coin Transcript} {speaker : Speaking own Message Coin α}
    {good : Transcript → α → Prop}
    (passes : FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly hearing speaker good 0)
    {test : Transcript → Bool}
    (takesGood : ∀ transcript mine, good transcript mine → test transcript = true)
    (choose : (type : CoinType) → Coin type) : takes hearing test choose speaker = true := by
  obtain ⟨mine, path, transcript, ended, reached, holds⟩ :=
    FailsAtMost.chosen passes fun _ => choose
  unfold takes
  rw [ended]
  simp only [reached, takesGood _ _ holds]

end

end DemonstrandumTests
