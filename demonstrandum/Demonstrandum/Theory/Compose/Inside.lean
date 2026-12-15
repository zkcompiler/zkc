module

public import Demonstrandum.Theory.Compose.InStep
public import Demonstrandum.Theory.Compose.Export
import VCVio.EvalDist.ProbabilityBounds

/-!
# One interaction inside another

Two interactions at one claim type and one output type, whose transcripts may differ, are
compared through their hearings. One is inside the other at a claim (`Interaction.InsideAt`)
where the two hearings at that claim are in step and whatever the first accepts at an end the
second accepts at the paired end, the end that the same path reaches; it is inside the other
(`Interaction.Inside`) where it is so at every claim, and the two agree (`Interaction.Agree`)
where each is inside the other. An output function selects (`Interaction.Selects`) where, at
every end that a path reaches, it gives the output that the interaction accepts there; it is
fixed by acceptance (`Interaction.Fixes`) where it does so at every transcript, reached or not,
which is what an output read off the decision does.

A record carries along the relation, with nothing added:

- a round-by-round record of an interaction is a record of every interaction inside it, with the
  same candidates, backward maps and errors (`RoundByRound.ofInside`, `Export.ofInside`): the
  paths and the blocks are the same, and an end that the inner one accepts the outer one accepts;
- a record of completeness carries the other way, to an interaction that the source is inside,
  at a stronger input relation, where the output function of the target gives the output of the
  source at the paired ends at which the source passes (`Complete.ofInside`); an output function
  of the target that selects does so (`Complete.ofInsideSelects`).

The transports that the composition had before are these, with no hypothesis added: an
interaction that hears alike and accepts no more is inside (`Interaction.inside_of_fewer`, with
`RoundByRound.ofFewer_eq`), one that hears alike and accepts no less has the other inside it
(`Interaction.inside_of_more`, with `Complete.ofMore_eq`), and an interaction with its transcript
through a function with a left inverse agrees with it
(`Interaction.throughTranscript_inside`, `Interaction.inside_throughTranscript`, with the three
equations of `throughTranscript`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim First Second Third Output : Type}

/-! ## The relations -/

/-- **One interaction inside another at a claim**: the two hearings at the claim are in step, and
whatever the first accepts at an end the second accepts at the paired end. -/
def Interaction.InsideAt (claim : Claim) (inner : Interaction Message CoinType Coin Claim First Output)
    (outer : Interaction Message CoinType Coin Claim Second Output) : Prop :=
  Hearing.InStep (fun transcript later => ∀ output, inner.accepts claim transcript output →
      outer.accepts claim later output) (inner.hearing claim) (outer.hearing claim)

/-- **One interaction inside another**: at every claim. -/
def Interaction.Inside (inner : Interaction Message CoinType Coin Claim First Output)
    (outer : Interaction Message CoinType Coin Claim Second Output) : Prop :=
  ∀ claim, inner.InsideAt claim outer

/-- Two interactions agree at a claim where each is inside the other there. -/
def Interaction.AgreeAt (claim : Claim) (first : Interaction Message CoinType Coin Claim First Output)
    (second : Interaction Message CoinType Coin Claim Second Output) : Prop :=
  first.InsideAt claim second ∧ second.InsideAt claim first

/-- **Two interactions agree** where each is inside the other. -/
def Interaction.Agree (first : Interaction Message CoinType Coin Claim First Output)
    (second : Interaction Message CoinType Coin Claim Second Output) : Prop :=
  first.Inside second ∧ second.Inside first

/-- An output function **selects** where, at every end that a path reaches, it gives the output
that the interaction accepts there. -/
def Interaction.Selects [DecidableEq CoinType]
    (interaction : Interaction Message CoinType Coin Claim First Output)
    (output : Claim → First → Output) : Prop :=
  ∀ claim path transcript result, (interaction.hearing claim).advance path = some (.done transcript) →
    interaction.accepts claim transcript result → output claim transcript = result

/-- An output function **fixed by acceptance**: at every transcript, the output that the
interaction accepts there, wherever it accepts one. -/
def Interaction.Fixes (interaction : Interaction Message CoinType Coin Claim First Output)
    (output : Claim → First → Output) : Prop :=
  ∀ claim transcript result, interaction.accepts claim transcript result →
    output claim transcript = result

/-- An output function fixed by acceptance selects. -/
theorem Interaction.Fixes.selects [DecidableEq CoinType]
    {interaction : Interaction Message CoinType Coin Claim First Output}
    {output : Claim → First → Output} (fixes : interaction.Fixes output) :
    interaction.Selects output :=
  fun claim _ transcript result _ accepted => fixes claim transcript result accepted

section Relations

variable {first : Interaction Message CoinType Coin Claim First Output}
  {second : Interaction Message CoinType Coin Claim Second Output}
  {third : Interaction Message CoinType Coin Claim Third Output} {claim : Claim}

theorem Interaction.InsideAt.refl (interaction : Interaction Message CoinType Coin Claim First Output)
    (claim : Claim) : interaction.InsideAt claim interaction :=
  (Hearing.InStep.refl _).weaken fun _ _ same _ accepted => same ▸ accepted

theorem Interaction.InsideAt.trans (inner : first.InsideAt claim second)
    (outer : second.InsideAt claim third) : first.InsideAt claim third :=
  Hearing.InStep.trans inner outer fun _ _ _ left right output accepted => right output (left output accepted)

theorem Interaction.Inside.refl (interaction : Interaction Message CoinType Coin Claim First Output) :
    interaction.Inside interaction :=
  fun claim => .refl interaction claim

theorem Interaction.Inside.trans (inner : first.Inside second) (outer : second.Inside third) :
    first.Inside third :=
  fun claim => (inner claim).trans (outer claim)

theorem Interaction.AgreeAt.refl (interaction : Interaction Message CoinType Coin Claim First Output)
    (claim : Claim) : interaction.AgreeAt claim interaction :=
  ⟨.refl interaction claim, .refl interaction claim⟩

theorem Interaction.Agree.refl (interaction : Interaction Message CoinType Coin Claim First Output) :
    interaction.Agree interaction :=
  ⟨.refl interaction, .refl interaction⟩

theorem Interaction.Agree.symm (agree : first.Agree second) : second.Agree first :=
  ⟨agree.2, agree.1⟩

theorem Interaction.Agree.trans (left : first.Agree second) (right : second.Agree third) :
    first.Agree third :=
  ⟨left.1.trans right.1, right.2.trans left.2⟩

theorem Interaction.Agree.at (agree : first.Agree second) (claim : Claim) :
    first.AgreeAt claim second :=
  ⟨agree.1 claim, agree.2 claim⟩

theorem Interaction.agree_of_agreeAt (each : ∀ claim, first.AgreeAt claim second) :
    first.Agree second :=
  ⟨fun claim => (each claim).1, fun claim => (each claim).2⟩

/-- Agreement at a claim is one hearing in step, at the relation that the two accept the same
outputs at the paired ends. -/
theorem Interaction.agreeAt_iff [DecidableEq CoinType] : first.AgreeAt claim second ↔
    Hearing.InStep (fun transcript later => ∀ output, first.accepts claim transcript output ↔
      second.accepts claim later output) (first.hearing claim) (second.hearing claim) := by
  constructor
  · rintro ⟨inner, outer⟩
    refine Hearing.inStep_iff.mpr ⟨inner.shape_eq, fun path transcript later left right => ?_⟩
    intro output
    obtain ⟨_, found, forth⟩ := inner.endAt path right
    obtain ⟨_, found', back⟩ := outer.endAt path left
    rw [left] at found
    rw [right] at found'
    cases found
    cases found'
    exact ⟨forth output, back output⟩
  · intro inStep
    exact ⟨inStep.weaken fun _ _ same output => (same output).mp,
      inStep.swap.weaken fun _ _ same output => (same output).mpr⟩

end Relations

/-! ## Records along the relation -/

section Records

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {Witness OutputWitness Candidate : Type}
  {inner : Interaction Message CoinType Coin Claim First Output}
  {outer : Interaction Message CoinType Coin Claim Second Output}
  {relationIn : Claim → Witness → Prop} {relationOut : Output → OutputWitness → Prop}
  {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
  {error : Claim → Path Message CoinType Coin → ENNReal}

/-- **A record carries to an interaction inside**: the same predicate, backward maps and errors.
An end that the inner one accepts with an output the outer one accepts at the end that the same
path reaches, and the coins of each block have the same law on the two. -/
def RoundByRound.ofInside (inside : inner.Inside outer)
    (sound : RoundByRound outer relationIn relationOut back error) :
    RoundByRound inner relationIn relationOut back error where
  holds := sound.holds
  start := sound.start
  heard := sound.heard
  finish claim path transcript result witness reached accepted related := by
    obtain ⟨later, found, carries⟩ := (inside claim).swap.endAt path reached
    exact sound.finish claim path later result witness found (carries result accepted) related
  bound claim path hearing reached atCoin := by
    obtain ⟨before, found, paired⟩ := (inside claim).swap.follow path reached
    have coinBefore := congrArg Hearing.atCoin paired.shape_eq
    simp only [Hearing.shape, Hearing.atCoin_map, atCoin] at coinBefore
    refine le_trans (le_of_eq (paired.block_prEvent fun drawn =>
      ∃ candidate, sound.holds claim (path ++ drawn) candidate ∧
        ¬ ∃ before, back.along claim path drawn candidate = some before ∧
          sound.holds claim path before).symm) ?_
    exact sound.bound claim path before found coinBefore

/-- **An export carries to an interaction inside**, with the same candidates, backward maps and
errors. -/
def Export.ofInside (inside : inner.Inside outer) (evidence : Export outer relationIn relationOut) :
    Export inner relationIn relationOut where
  Candidate := evidence.Candidate
  back := evidence.back
  error := evidence.error
  record := evidence.record.ofInside inside

/-- **A record of completeness carries to an interaction that the source is inside**, at a
stronger input relation, where the output function of the target gives the source's output at
the paired ends at which the source accepts its own: the prover, the witness carried and the
error are the same. -/
def Complete.ofInside {readInner : Claim → First → Output} {readOuter : Claim → Second → Output}
    {relationOther : Claim → Witness → Prop} {failure : ENNReal}
    (inside : inner.Inside outer)
    (complete : Complete inner readInner relationIn relationOut failure)
    (outputs : ∀ claim path transcript later,
      (inner.hearing claim).advance path = some (.done transcript) →
      (outer.hearing claim).advance path = some (.done later) →
      inner.accepts claim transcript (readInner claim transcript) →
        readOuter claim later = readInner claim transcript)
    (stronger : ∀ claim witness, relationOther claim witness → relationIn claim witness) :
    Complete outer readOuter relationOther relationOut failure where
  speak := complete.speak
  carry := complete.carry
  fails claim witness related := by
    refine le_trans ((inside claim).honest_le (complete.speak claim witness) _ _ ?_ ?_)
      (complete.fails claim witness (stronger claim witness related))
    · simp [Interaction.passes]
    · intro path transcript later left right carries failed passed
      apply failed
      obtain ⟨accepted, outputWitness, carried, holds⟩ := passed
      have same := outputs claim path transcript later left right accepted
      exact ⟨same ▸ carries _ accepted, outputWitness, carried, same ▸ holds⟩

/-- **A record of completeness carries to an interaction that the source is inside** where the
output function of the target selects. -/
def Complete.ofInsideSelects {readInner : Claim → First → Output}
    {readOuter : Claim → Second → Output} {failure : ENNReal} (inside : inner.Inside outer)
    (complete : Complete inner readInner relationIn relationOut failure)
    (selects : outer.Selects readOuter) :
    Complete outer readOuter relationIn relationOut failure :=
  complete.ofInside inside (fun claim path transcript later left right accepted => by
    obtain ⟨_, found, carries⟩ := (inside claim).endAt path right
    rw [left] at found
    cases found
    exact selects claim path later _ right (carries _ accepted)) fun _ _ held => held

end Records

/-! ## The transports before, as cases -/

section Transports

variable {interaction : Interaction Message CoinType Coin Claim First Output}
  {other : Interaction Message CoinType Coin Claim First Output}

/-- An interaction that hears alike and accepts no more at the ends that a path reaches is
inside. -/
theorem Interaction.inside_of_fewer [DecidableEq CoinType]
    (same : ∀ claim, other.hearing claim = interaction.hearing claim)
    (fewer : ∀ claim path transcript result,
      (interaction.hearing claim).advance path = some (.done transcript) →
      other.accepts claim transcript result → interaction.accepts claim transcript result) :
    other.Inside interaction := fun claim => by
  unfold Interaction.InsideAt
  rw [same claim]
  exact (Hearing.InStep.refl _).reached.weaken fun _ _ ⟨equal, path, reached, _⟩ result accepted =>
    equal ▸ fewer claim path _ result reached accepted

/-- An interaction that hears alike and accepts no less at the ends that a path reaches has
this one inside it. -/
theorem Interaction.inside_of_more [DecidableEq CoinType]
    (same : ∀ claim, other.hearing claim = interaction.hearing claim)
    (more : ∀ claim path transcript result,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript result → other.accepts claim transcript result) :
    interaction.Inside other := fun claim => by
  unfold Interaction.InsideAt
  rw [same claim]
  exact (Hearing.InStep.refl _).reached.weaken fun _ _ ⟨equal, path, reached, _⟩ result accepted =>
    equal ▸ more claim path _ result reached accepted

/-- An interaction with its transcript through a function with a left inverse is inside the
interaction. -/
theorem Interaction.throughTranscript_inside {Later : Type} (change : First → Later)
    (restore : Later → First) (inverse : ∀ transcript, restore (change transcript) = transcript) :
    (interaction.throughTranscript change restore).Inside interaction := fun claim =>
  (Hearing.inStep_map (interaction.hearing claim) change).weaken
    fun later transcript changed result accepted => by
      subst changed
      simpa [Interaction.throughTranscript, inverse] using accepted

/-- An interaction is inside itself with its transcript through a function with a left
inverse. -/
theorem Interaction.inside_throughTranscript {Later : Type} (change : First → Later)
    (restore : Later → First) (inverse : ∀ transcript, restore (change transcript) = transcript) :
    interaction.Inside (interaction.throughTranscript change restore) := fun claim =>
  (Hearing.inStep_map (interaction.hearing claim) change).swap.weaken
    fun transcript later changed result accepted => by
      subst changed
      simpa [Interaction.throughTranscript, inverse] using accepted

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {Witness OutputWitness Candidate : Type} {relationIn : Claim → Witness → Prop}
  {relationOut : Output → OutputWitness → Prop}
  {back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate}
  {error : Claim → Path Message CoinType Coin → ENNReal}

/-- `RoundByRound.ofFewer` is the record carried to an interaction inside. -/
theorem RoundByRound.ofFewer_eq (sound : RoundByRound interaction relationIn relationOut back error)
    (same : ∀ claim, other.hearing claim = interaction.hearing claim)
    (fewer : ∀ claim path transcript result,
      (interaction.hearing claim).advance path = some (.done transcript) →
      other.accepts claim transcript result → interaction.accepts claim transcript result) :
    sound.ofFewer same fewer = sound.ofInside (Interaction.inside_of_fewer same fewer) :=
  rfl

/-- `Complete.ofMore` is the record carried to an interaction that the source is inside, at the
same output function. -/
theorem Complete.ofMore_eq {read : Claim → First → Output} {relationOther : Claim → Witness → Prop}
    {failure : ENNReal} (complete : Complete interaction read relationIn relationOut failure)
    (same : ∀ claim, other.hearing claim = interaction.hearing claim)
    (more : ∀ claim path transcript result,
      (interaction.hearing claim).advance path = some (.done transcript) →
      interaction.accepts claim transcript result → other.accepts claim transcript result)
    (weaker : ∀ claim witness, relationOther claim witness → relationIn claim witness) :
    complete.ofMore same more weaker = complete.ofInside (Interaction.inside_of_more same more)
      (fun claim path transcript later left right _ => by
        rw [same claim, left] at right
        cases right
        rfl) weaker :=
  rfl

/-- `RoundByRound.throughTranscript` is the record carried to an interaction inside. -/
theorem RoundByRound.throughTranscript_eq {Later : Type}
    (sound : RoundByRound interaction relationIn relationOut back error) (change : First → Later)
    (restore : Later → First) (inverse : ∀ transcript, restore (change transcript) = transcript) :
    sound.throughTranscript change restore inverse =
      sound.ofInside (Interaction.throughTranscript_inside change restore inverse) :=
  rfl

/-- `Export.throughTranscript` is the export carried to an interaction inside. -/
theorem Export.throughTranscript_eq {Later : Type} (evidence : Export interaction relationIn relationOut)
    (change : First → Later) (restore : Later → First)
    (inverse : ∀ transcript, restore (change transcript) = transcript) :
    evidence.throughTranscript change restore inverse =
      evidence.ofInside (Interaction.throughTranscript_inside change restore inverse) :=
  rfl

/-- `Complete.throughTranscript` is the record carried to an interaction that the source is
inside, at the output read off the restored transcript. -/
theorem Complete.throughTranscript_eq {Later : Type} {read : Claim → First → Output}
    {failure : ENNReal} (complete : Complete interaction read relationIn relationOut failure)
    (change : First → Later) (restore : Later → First)
    (inverse : ∀ transcript, restore (change transcript) = transcript) :
    complete.throughTranscript change restore inverse =
      complete.ofInside (Interaction.inside_throughTranscript change restore inverse)
        (fun claim path transcript later left right _ => by
          simp only [Interaction.throughTranscript, Hearing.advance_map, left, Option.map_some,
            Hearing.map, Option.some.injEq] at right
          cases right
          simp [inverse]) fun _ _ held => held :=
  rfl

end Transports

end

end Demonstrandum
