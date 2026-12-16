module

public import Demonstrandum.Theory.Speaking
public import Demonstrandum.Theory.Compose.Iterate
public import Demonstrandum.Theory.Compose.InStep
public import Demonstrandum.Theory.Bounds
import Demonstrandum.Theory.StateRestoration.Replay
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The chance that a speaker does not pass a hearing

A speaker's run ends at a result and a path, or with nothing where an own operation or the
source of coins gives none. An end passes a hearing at a condition (`Ends`, in
`Demonstrandum.Theory.Speaking`) where the run returned, its path ends the hearing at a
transcript, and the condition holds of the transcript and the result. A speaker fails a hearing
with at most a chance (`FailsAtMost`) where the chance
that its run does not pass is at most that, the own operations answered by a handler and the
coins drawn from a source that does not read the path. Completeness of a prover at a claim is
such a bound with the condition that the verifier accepts the transcript; the condition may
also say what the prover returned, which is what a prover that follows needs of it.

The bound composes as the hearings do. A speaker and then another, against a hearing and then
what follows its transcript, fail with at most the sum of the two chances
(`FailsAtMost.seq`): the second bound is owed at every transcript and result of the first
that pass, so what crosses the seam is in that premise and in no side condition. A step that
returns at once after a bound keeps the chance (`FailsAtMost.andThen`). Rounds of a speaker with
a state, against the rounds of a body (`Interaction.iterate`), fail with at most the number of
rounds times the chance of a round (`FailsAtMost.rounds`), each round owed at the rounds that
are run and at the states of an invariant of the claim and the speaker's state. The leaves are
a speaker that returns (`FailsAtMost.pure`), a value said to a node that hears
(`FailsAtMost.say`) and a coin awaited at a node that draws a coin of its type, at the uniform
source (`FailsAtMost.coin`).

A bound carries along the hearing: to a weaker condition and a larger chance
(`FailsAtMost.mono`), to the hearing with its transcript through a function (`FailsAtMost.map`),
to a result through a function (`FailsAtMost.mapResult`), and to every hearing in step
(`FailsAtMost.inStep`), since the two follow the same paths to related ends.

A bound of zero is a statement at every run: with the own operations answered by one function
and the coins by any chooser that reads the path, the run passes (`FailsAtMost.chosen`), for
such a run is an end of the run at the uniform source (`Speaking.said_chosen_mem`). This is the
form in which a line reads a perfect bound: its coins are chosen by a table of seeds.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {ι : Type}
  {own : OracleSpec.{0, 0} ι} {α β Transcript Later : Type}

section Bound

variable [DecidableEq CoinType]

/-- The uniform source of coins. -/
def uniformly [∀ type, SampleableType (Coin type)] (type : CoinType) :
    OptionT ProbComp (Coin type) :=
  OptionT.lift ($ᵗ (Coin type))

/-- **A speaker fails a hearing with at most a chance**, at a source of coins that does not
read the path. -/
def FailsAtMost (answer : QueryImpl own (OptionT ProbComp))
    (source : (type : CoinType) → OptionT ProbComp (Coin type))
    (hearing : Hearing Message CoinType Coin Transcript) (speaker : Speaking own Message Coin α)
    (good : Transcript → α → Prop) (error : ENNReal) : Prop :=
  Pr{let ended ← (Speaking.said answer (fun _ => source) speaker []).run}[
    ¬ Ends hearing good ended] ≤ error

/-! ## What a bound carries to -/

/-- A bound with a weaker condition and a larger error. -/
theorem FailsAtMost.mono {α Transcript : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {speaker : Speaking own Message Coin α}
    {good better : Transcript → α → Prop} {error larger : ENNReal}
    (bound : FailsAtMost answer source hearing speaker good error)
    (weaker : ∀ path transcript result, hearing.advance path = some (.done transcript) →
      good transcript result → better transcript result)
    (le : error ≤ larger) : FailsAtMost answer source hearing speaker better larger := by
  refine ((prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans bound).trans
    le
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp passed
  exact Ends.some_iff.mpr ⟨transcript, reached, weaker path transcript result reached holds⟩

/-- A bound at a hearing with its transcript through a function. -/
theorem FailsAtMost.map {α Transcript Later : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {speaker : Speaking own Message Coin α}
    {good : Transcript → α → Prop} {error : ENNReal}
    (bound : FailsAtMost answer source hearing speaker good error) (change : Transcript → Later) :
    FailsAtMost answer source (hearing.map change) speaker
      (fun later result => ∃ transcript, change transcript = later ∧ good transcript result)
      error := by
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans bound
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp passed
  refine Ends.some_iff.mpr ⟨change transcript, ?_, transcript, rfl, holds⟩
  rw [Hearing.advance_map, reached]
  rfl

/-- A bound of a speaker whose result goes through a function. -/
theorem FailsAtMost.mapResult {α β Transcript : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {speaker : Speaking own Message Coin α}
    {good : Transcript → β → Prop} {error : ENNReal} (change : α → β)
    (bound : FailsAtMost answer source hearing speaker
      (fun transcript result => good transcript (change result)) error) :
    FailsAtMost answer source hearing (change <$> speaker) good error := by
  unfold FailsAtMost at bound ⊢
  have run : (Speaking.said answer (fun _ => source) (change <$> speaker) []).run =
      (Option.map fun out => (change out.1, out.2)) <$>
        (Speaking.said answer (fun _ => source) speaker []).run := by
    simp only [Speaking.said, simulateQ_map, StateT.run_map, OptionT.run_map]
  rw [run, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans bound
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  · obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp passed
    exact Ends.some_iff.mpr ⟨transcript, reached, holds⟩

/-- **A bound carries to a hearing in step**: the same speaker, the same error, the condition at
the paired end. -/
theorem FailsAtMost.inStep {α Transcript Later : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} {related : Transcript → Later → Prop}
    {speaker : Speaking own Message Coin α} {good : Transcript → α → Prop} {error : ENNReal}
    (inStep : Hearing.InStep related hearing other)
    (bound : FailsAtMost answer source hearing speaker good error) :
    FailsAtMost answer source other speaker
      (fun later result => ∃ transcript, related transcript later ∧ good transcript result)
      error := by
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans bound
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp passed
  obtain ⟨later, found, paired⟩ := inStep.swap.endAt path reached
  exact Ends.some_iff.mpr ⟨later, found, transcript, paired, holds⟩

/-! ## The leaves -/

/-- A speaker that returns at once ends a hearing that is done. -/
theorem FailsAtMost.pure {α Transcript : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)} {transcript : Transcript}
    {result : α} {good : Transcript → α → Prop} (holds : good transcript result) :
    FailsAtMost answer source (.done transcript : Hearing Message CoinType Coin Transcript)
      (Pure.pure result : Speaking own Message Coin α) good 0 := by
  unfold FailsAtMost
  have run : (Speaking.said answer (fun _ => source)
      (Pure.pure result : Speaking own Message Coin α) []).run = Pure.pure (some (result, [])) := by
    simp [Speaking.said]
  rw [run, nonpos_iff_eq_zero, prEvent_eq_zero_iff]
  intro ended inside
  simp only [support_pure, Set.mem_singleton_iff] at inside
  subst inside
  exact not_not.mpr (Ends.some_iff.mpr ⟨transcript, rfl, holds⟩)

/-- **A value said passes a node that hears**, and then the rest against what follows the
value. -/
theorem FailsAtMost.say {α Transcript : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {next : Message → Hearing Message CoinType Coin Transcript} {message : Message}
    {rest : Unit → Speaking own Message Coin α} {good : Transcript → α → Prop} {error : ENNReal}
    (bound : FailsAtMost answer source (next message) (rest ()) good error) :
    FailsAtMost answer source (.hear next)
      (liftM ((wireSpec Message Coin + own).query (.inl (.say message))) >>= rest) good
      error := by
  unfold FailsAtMost at bound ⊢
  rw [Speaking.said_say, List.nil_append, Speaking.said_from, OptionT.run_map, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans bound
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  · obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp passed
    exact Ends.some_iff.mpr ⟨transcript, reached, holds⟩

/-- **A coin awaited passes a node that draws a coin of its type**, at the uniform source, and
then the rest against what follows each value. -/
theorem FailsAtMost.coin [∀ type, SampleableType (Coin type)] {α Transcript : Type}
    {answer : QueryImpl own (OptionT ProbComp)}
    {type : CoinType} {next : Coin type → Hearing Message CoinType Coin Transcript}
    {rest : Coin type → Speaking own Message Coin α} {good : Transcript → α → Prop}
    {error : ENNReal}
    (bound : ∀ value, FailsAtMost answer uniformly (next value) (rest value) good error) :
    FailsAtMost answer uniformly (.coin type next)
      (liftM ((wireSpec Message Coin + own).query (.inl (.coin type))) >>= rest) good
      error := by
  unfold FailsAtMost
  rw [Speaking.said_coin]
  simp only [uniformly, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim, List.nil_append]
  refine (prEvent_bind_le_add _ _ (fun _ => False) _ (before := 0) (later := error) (by simp)
    fun value _ _ => ?_).trans (by simp)
  have last := bound value
  unfold FailsAtMost at last
  rw [Speaking.said_from, OptionT.run_map, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed passed => failed ?_).trans last
  rcases ended with _ | ⟨result, path⟩
  · exact (Ends.not_none passed).elim
  · simpa [Hearing.advance] using passed

/-! ## A sequence -/

/-- **A sequence**: the errors added. The second part is owed at every transcript and result
of the first that pass; the seam is inside that premise. -/
theorem FailsAtMost.seq {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript}
    {after : Transcript → Hearing Message CoinType Coin Later}
    {speaker : Speaking own Message Coin α} {next : α → Speaking own Message Coin β}
    {good : Transcript → α → Prop} {later : Transcript → α → Later → β → Prop}
    {before latter : ENNReal}
    (first : FailsAtMost answer source hearing speaker good before)
    (second : ∀ path transcript result, hearing.advance path = some (.done transcript) →
      good transcript result →
        FailsAtMost answer source (after transcript) (next result) (later transcript result)
          latter) :
    FailsAtMost answer source (hearing.bind after) (speaker >>= next)
      (fun last final => ∃ path transcript result,
        hearing.advance path = some (.done transcript) ∧ good transcript result ∧
          later transcript result last final) (before + latter) := by
  unfold FailsAtMost
  rw [Speaking.said_bind, OptionT.run_bind]
  refine prEvent_bind_le_add _ _ (fun ended => ¬ Ends hearing good ended) _ first ?_
  rintro (_ | ⟨result, path⟩) - passed
  · exact (passed Ends.not_none).elim
  obtain ⟨transcript, reached, holds⟩ := Ends.some_iff.mp (not_not.mp passed)
  have bound := second path transcript result reached holds
  unfold FailsAtMost at bound
  simp only [Option.elim]
  rw [Speaking.said_from, OptionT.run_map, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ fun ended _ failed last => failed ?_).trans bound
  rcases ended with _ | ⟨final, rest⟩
  · exact (Ends.not_none last).elim
  obtain ⟨lastTranscript, lastReached, lastHolds⟩ := Ends.some_iff.mp last
  refine Ends.some_iff.mpr ⟨lastTranscript, ?_, path, transcript, result, reached, holds,
    lastHolds⟩
  rw [Hearing.advance_append, Hearing.advance_bind_of_advance hearing after reached]
  exact lastReached

/-- A bound of a speaker and then a step that returns at once where the speaker passed. -/
theorem FailsAtMost.andThen {α β Transcript : Type} {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    {hearing : Hearing Message CoinType Coin Transcript} {speaker : Speaking own Message Coin α}
    {next : α → Speaking own Message Coin β} {good : Transcript → α → Prop}
    {better : Transcript → β → Prop} {error : ENNReal}
    (bound : FailsAtMost answer source hearing speaker good error)
    (ends : ∀ path transcript result, hearing.advance path = some (.done transcript) →
      good transcript result → ∃ value, next result = Pure.pure value ∧ better transcript value) :
    FailsAtMost answer source hearing (speaker >>= next) better error := by
  have whole := FailsAtMost.seq bound (after := Hearing.done) (next := next)
    (later := fun transcript _ last final => last = transcript ∧ better transcript final)
    (latter := 0) fun path transcript result reached holds => by
      obtain ⟨value, same, ok⟩ := ends path transcript result reached holds
      show FailsAtMost answer source (Hearing.done transcript) (next result) _ 0
      rw [same]
      exact FailsAtMost.pure ⟨rfl, ok⟩
  rw [Hearing.bind_done, add_zero] at whole
  refine whole.mono ?_ le_rfl
  rintro - last final - ⟨-, transcript, result, -, -, same, ok⟩
  exact same ▸ ok

/-! ## Rounds -/

variable {Claim σ B : Type}

/-- What the rounds of a speaker returned against the transcripts of the rounds: at each round
the round's condition, at the claim that the output functions give. -/
def RoundsGood (output : Nat → Claim → Transcript → Claim)
    (good : Nat → Claim → Transcript → B → Prop) :
    (rounds first : Nat) → Claim → Rounds Transcript rounds → List B → Prop
  | 0, _, _, _, values => values = []
  | rounds + 1, first, claim, transcript, values =>
    ∃ value rest, values = value :: rest ∧ good first claim transcript.1 value ∧
      RoundsGood output good rounds (first + 1) (output first claim transcript.1) transcript.2 rest

/-- **The rounds of a speaker against the rounds of a body**, the errors added: each round is
owed at the rounds that are run and at the states of an invariant of the claim and the speaker's
state. -/
theorem FailsAtMost.rounds {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)}
    (body : Nat → Interaction Message CoinType Coin Claim Transcript Claim)
    (output : Nat → Claim → Transcript → Claim)
    (speak : Nat → σ → Speaking own Message Coin (σ × B))
    (holds : Nat → Claim → σ → Prop) (good : Nat → Claim → Transcript → B → Prop)
    (error : ENNReal) :
    (rounds first : Nat) → (claim : Claim) → (state : σ) → holds first claim state →
    (∀ round claim state, first ≤ round → round < first + rounds → holds round claim state →
      FailsAtMost answer source ((body round).hearing claim) (speak round state)
        (fun transcript out =>
          (body round).accepts claim transcript (output round claim transcript) ∧
            holds (round + 1) (output round claim transcript) out.1 ∧
            good round claim transcript out.2) error) →
    FailsAtMost answer source ((Interaction.iterate body output rounds first).hearing claim)
      (roundsFrom speak rounds first state)
      (fun transcript out =>
        (Interaction.iterate body output rounds first).accepts claim transcript
            (Interaction.iterateOutput output rounds first claim transcript) ∧
          holds (first + rounds) (Interaction.iterateOutput output rounds first claim transcript)
            out.1 ∧
          RoundsGood output good rounds first claim transcript out.2)
      (rounds * error)
  | 0, first, claim, state, invariant, _ => by
    simp only [Nat.cast_zero, zero_mul]
    exact FailsAtMost.pure ⟨rfl, invariant, rfl⟩
  | rounds + 1, first, claim, state, invariant, each => by
    have head := each first claim state le_rfl (by omega) invariant
    have whole := FailsAtMost.seq head
      (after := fun heard => ((Interaction.iterate body output rounds (first + 1)).hearing
        (output first claim heard)).map fun later => (heard, later))
      (next := fun out => (fun rest => (rest.1, out.2 :: rest.2)) <$>
        roundsFrom speak rounds (first + 1) out.1)
      (later := fun heard out last final => ∃ later, (heard, later) = last ∧
        (Interaction.iterate body output rounds (first + 1)).accepts (output first claim heard)
            later (Interaction.iterateOutput output rounds (first + 1) (output first claim heard)
              later) ∧
          holds (first + 1 + rounds)
            (Interaction.iterateOutput output rounds (first + 1) (output first claim heard) later)
            final.1 ∧
          ∃ rest, final.2 = out.2 :: rest ∧
            RoundsGood output good rounds (first + 1) (output first claim heard) later rest)
      (latter := rounds * error)
      fun path heard out reached passed => by
        refine FailsAtMost.mapResult _ ?_
        refine ((FailsAtMost.rounds body output speak holds good error rounds (first + 1)
          (output first claim heard) out.1 passed.2.1 fun round claim state low high =>
            each round claim state (by omega) (by omega)).map fun later => (heard, later)).mono
          ?_ le_rfl
        rintro - - final - ⟨later, rfl, accepted, kept, items⟩
        exact ⟨later, rfl, accepted, kept, _, rfl, items⟩
    have sum : error + rounds * error = (rounds + 1 : Nat) * error := by
      push_cast
      ring
    rw [sum] at whole
    refine whole.mono ?_ le_rfl
    rintro - ⟨heard, later⟩ final - ⟨path, _, out, reached, ⟨accepted, -, item⟩, _, same,
      acceptedRest, kept, rest, items, goodRest⟩
    cases same
    have place : first + 1 + rounds = first + (rounds + 1) := by omega
    exact ⟨⟨accepted, acceptedRest⟩, place ▸ kept, out.2, rest, items, item, goodRest⟩

end Bound

/-! ## From a bound of zero to every chooser -/

section Chosen

/-- Own operations answered by a fixed function, as answers of the run with chances. -/
def fixedly (fixed : QueryImpl own Option) : QueryImpl own (OptionT ProbComp) :=
  ⟨fun asked => OptionT.mk (pure (fixed asked))⟩

/-- **A run with a chooser of coins is an end of the run at the uniform source**, the own
operations answered by one function in both. -/
theorem Speaking.said_chosen_mem [∀ type, SampleableType (Coin type)]
    (fixed : QueryImpl own Option)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)
    (speaker : Speaking own Message Coin α) (start : Path Message CoinType Coin) :
    Speaking.said fixed (fun path type => some (choose path type)) speaker start ∈
      support (Speaking.said (fixedly fixed) (fun _ => uniformly) speaker start).run := by
  induction speaker using OracleComp.inductionOn generalizing start with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    rcases asked with (message | type) | asked
    · rw [Speaking.said_say, Speaking.said_say]
      exact ih _ _
    · rw [Speaking.said_coin, Speaking.said_coin]
      simp only [uniformly, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
        pure_bind, Option.elim, support_bind]
      exact Set.mem_iUnion₂.mpr ⟨choose start type, mem_support_uniformSample _, ih _ _⟩
    · rw [Speaking.said_own, Speaking.said_own]
      rcases found : fixed asked with _ | value
      · simp [fixedly, found]
      · simp only [fixedly, found, OptionT.run_bind, OptionT.run_mk]
        exact ih _ _

/-- **A bound of zero passes at every chooser.** -/
theorem FailsAtMost.chosen [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {fixed : QueryImpl own Option} {hearing : Hearing Message CoinType Coin Transcript}
    {speaker : Speaking own Message Coin α} {good : Transcript → α → Prop}
    (perfect : FailsAtMost (fixedly fixed) uniformly hearing speaker good 0)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    Ends hearing good
      (Speaking.said fixed (fun path type => some (choose path type)) speaker []) := by
  have zero := nonpos_iff_eq_zero.mp perfect
  exact not_not.mp ((prEvent_eq_zero_iff _ _).mp zero _
    (Speaking.said_chosen_mem fixed choose speaker []))

end Chosen

end

end Demonstrandum
