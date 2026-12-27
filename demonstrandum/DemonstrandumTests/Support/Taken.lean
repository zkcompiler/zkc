module

public import Demonstrandum.Bridge.Opening.Grounds
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Source.Round.Prover
public import Demonstrandum.Theory.Speaking.Bound

/-!
# One run at chosen coins

A bound of zero on a speaker holds at every choice of its coins
(`Demonstrandum.FailsAtMost.chosen`). So one choice at which the hearing does not take what the
speaker says refutes the bound, and the kernel computes that one run (`takes`). Of the speaking
roles of a round it is the run at chosen samples and chosen challenges (`takesRound`), and one that
is refused does not pass the round (`not_passes`).

A round that commits is run at what a deployment has at each label. The tests have a stand-in for
one (`standIn`), at which no commitment is made or opened.
-/

namespace DemonstrandumTests

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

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

/-! ## The run of the speaking roles of a round -/

section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {At : OracleLabel → Type}

/-- What a deployment over a commitment has at each label, for a test of a prover alone: the
commitments and the openings are Booleans, at the labels that are served. Nothing makes a commitment
of a payload or opens one, so what is tested of a round there is that its labels are served and that
the formats read back the values that it says. -/
def standIn (serves : OracleLabel → Bool) : Opening.Grounds :=
  ⟨fun _ => .bool, fun _ => .bool, serves⟩

/-- Whether the run of the speaking roles of a description, at a writing, at a tape of samples and
at chosen challenges, no other operation of their own answered, is taken by the hearing of its round
and by the decision there. -/
def takesRound (writing : Round.Writing I Message At) (root : ResolvedDescription)
    (sizes addresses : List Nat) (tape : Tape I) (choose : (type : CoinTypeOf v) → CoinOf I type)
    (claim : El I.carrier (Round.claimType root sizes))
    (witnesses : ElAll I.carrier (Round.witnessTypes root sizes)) : Bool :=
  takes (Round.hears writing.reading writing.behind.name (benchOf I root sizes)
      (Round.scaleOf root sizes) (Round.publicView root).body.steps [] [encode I.carrier _ claim])
    (fun values => (Round.gives writing.behind root sizes claim values).isSome) choose
    ((·.1) <$> writing.run tape (root.run I (Round.speakers root) (sizes ++ addresses)
      (encode I.carrier _ claim :: encodeAll I.carrier _ witnesses)) 0)

/-- **A run that is refused does not pass the round**, whatever is asked of what it returns. -/
theorem not_passes [∀ type, SampleableType (CoinOf I type)]
    {writing : Round.Writing I Message At} {exported : Exported v} {sizes addresses : List Nat}
    {tape : Tape I} {choose : (type : CoinTypeOf v) → CoinOf I type}
    {claim : El I.carrier (Round.claimType exported.description sizes)}
    {witnesses : ElAll I.carrier (Round.witnessTypes exported.description sizes)}
    (refused : takesRound writing exported.description sizes addresses tape choose claim witnesses =
      false)
    (holds : El I.carrier (Round.outputType exported.description sizes) →
      ElAll I.carrier (Round.resultTypes exported.description sizes) → Prop) :
    ¬ Round.Passes writing exported sizes addresses (fixedly ⟨fun _ => none⟩) tape claim witnesses
      holds := fun passes =>
  Bool.false_ne_true (refused.symm.trans (takes_of_passes passes
    (fun _ _ ⟨_, _, _, gave, _⟩ => congrArg Option.isSome gave) choose))

end

end

end DemonstrandumTests
