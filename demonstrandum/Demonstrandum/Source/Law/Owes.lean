module

public import Demonstrandum.Theory.Compose.Decided
public import Demonstrandum.Theory.Compose.Export
public import Demonstrandum.Theory.Compose.InStep
import Demonstrandum.Source.Law.Owes.AtClaim

/-!
# What a hearing owes at one claim

`Owes` says of one hearing that, where what is owed fails, it ends in a win only by a block of
coins, and that each block brings this about with a chance within a bound. It is the round-by-round
record of an export read at one claim, as a proposition and without witnesses. An export gives it at
each claim (`owes_of_export`), and what a hearing owes at every claim gives an export
(`exportOfOwes`).

Its rules are for an end that settles what is owed (`Owes.ofWins`), for a hearing in step with
another (`Owes.of_inStep`) or read through a function (`Owes.map`), and for a sequence of two
hearings: the errors add (`Owes.bind`), or one bound serves both where the second never starts at a
coin (`Owes.bindSame`). The rules for a sequence are those of the theory for exports
(`Demonstrandum.Export.seq`), taken through the two readings, so they hold no argument about
probability of their own.
-/

namespace Demonstrandum.Source.Law

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)]

/-- **What a hearing owes.** Some predicate of the paths (`alive`) holds at every end that wins,
is kept back over every heard value, gives what is owed at the start, and is lost over a block of
coins with probability at most `largest`. So where what is owed fails, the hearing ends in a win
only by a block of coins that brings the predicate back. -/
def Owes {Transcript : Type} (hearing : Hearing Message CoinType Coin Transcript)
    (wins : Transcript → Prop) (owed : Prop) (largest : ENNReal) : Prop :=
  ∃ alive : Path Message CoinType Coin → Prop,
    (alive [] → owed) ∧
    (∀ path message, alive (path ++ [.heard message]) → alive path) ∧
    (∀ path transcript, hearing.advance path = some (.done transcript) → wins transcript →
      alive path) ∧
    ∀ path reached, hearing.advance path = some reached → reached.atCoin = true →
      Pr{let drawn ← reached.block}[alive (path ++ drawn.1) ∧ ¬ alive path] ≤ largest

section Readings

variable {Claim Transcript Output Witness OutputWitness : Type}
  {interaction : Interaction Message CoinType Coin Claim Transcript Output}

/-- **An export read at a claim.** -/
theorem owes_of_export {relationIn : Claim → Witness → Prop}
    {relationOut : Output → OutputWitness → Prop}
    (evidence : Export interaction relationIn relationOut) (claim : Claim) (largest : ENNReal)
    (below : ∀ path, evidence.error claim path ≤ largest) :
    Owes (interaction.hearing claim)
      (fun transcript => ∃ output witness, interaction.accepts claim transcript output ∧
        relationOut output witness)
      (∃ witness, relationIn claim witness) largest := by
  refine ⟨fun path => ∃ candidate, evidence.record.holds claim path candidate, ?_, ?_, ?_, ?_⟩
  · rintro ⟨candidate, held⟩
    obtain ⟨witness, -, related⟩ := evidence.record.start claim candidate held
    exact ⟨witness, related⟩
  · rintro path message ⟨candidate, held⟩
    obtain ⟨before, -, earlier⟩ := evidence.record.heard claim path message candidate held
    exact ⟨before, earlier⟩
  · rintro path transcript reached ⟨output, witness, accepted, related⟩
    obtain ⟨candidate, -, held⟩ :=
      evidence.record.finish claim path transcript output witness reached accepted related
    exact ⟨candidate, held⟩
  · intro path reached found atCoin
    refine ((prEvent_mono _ _ _ fun drawn ⟨⟨candidate, held⟩, lost⟩ => ?_).trans
      (evidence.record.bound claim path reached found atCoin)).trans (below path)
    exact ⟨candidate, held, fun ⟨before, _, earlier⟩ => lost ⟨before, earlier⟩⟩

/-- **An export from what the hearing owes at every claim**, at relations without witnesses. -/
noncomputable def exportOfOwes (relationIn : Claim → Prop) (relationOut : Output → Prop)
    (largest : ENNReal)
    (each : ∀ claim, Owes (interaction.hearing claim)
      (fun transcript => ∃ output, interaction.accepts claim transcript output ∧
        relationOut output) (relationIn claim) largest) :
    Export interaction (fun claim (_ : Unit) => relationIn claim)
      (fun output (_ : Unit) => relationOut output) where
  Candidate := Unit
  back := Backward.pulled fun _ _ _ => ()
  error _ _ := largest
  record := {
    holds := fun claim path _ => Classical.choose (each claim) path
    start := fun claim _ held => ⟨(), rfl, (Classical.choose_spec (each claim)).1 held⟩
    heard := fun claim path message _ held =>
      ⟨(), rfl, (Classical.choose_spec (each claim)).2.1 path message held⟩
    finish := fun claim path transcript output _ reached accepted related =>
      ⟨(), rfl, (Classical.choose_spec (each claim)).2.2.1 path transcript reached
        ⟨output, accepted, related⟩⟩
    bound := fun claim path reached found atCoin => by
      refine (prEvent_mono _ _ _ fun drawn ⟨_, held, lost⟩ => ?_).trans
        ((Classical.choose_spec (each claim)).2.2.2 path reached found atCoin)
      exact ⟨held, fun earlier =>
        lost ⟨(), Backward.pulled_along _ claim path drawn.1 (), earlier⟩⟩ }

end Readings

section Rules

variable {Transcript Later : Type} {hearing : Hearing Message CoinType Coin Transcript}
  {wins : Transcript → Prop} {owed : Prop} {largest : ENNReal}

/-- A hearing owes, with no error, what every end that wins gives. -/
theorem Owes.ofWins
    (settles : ∀ path transcript, hearing.advance path = some (.done transcript) →
      wins transcript → owed) : Owes hearing wins owed 0 := by
  refine ⟨fun _ => owed, id, fun _ _ held => held, settles, fun path reached _ _ => ?_⟩
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  rintro drawn _ ⟨held, lost⟩
  exact lost held

/-- What is owed may be weakened, the wins narrowed and the error raised. -/
theorem Owes.weaken {other : Prop} {fewer : Transcript → Prop} {larger : ENNReal}
    (owes : Owes hearing wins owed largest) (gives : owed → other)
    (among : ∀ transcript, fewer transcript → wins transcript) (above : largest ≤ larger) :
    Owes hearing fewer other larger := by
  obtain ⟨alive, start, heard, finish, bound⟩ := owes
  exact ⟨alive, fun held => gives (start held), heard,
    fun path transcript reached won => finish path transcript reached (among transcript won),
    fun path reached found atCoin => (bound path reached found atCoin).trans above⟩

/-- **What a hearing owes carries to a hearing in step with it**, where a win of the one is a
win of the other at the paired end. -/
theorem Owes.of_inStep {other : Hearing Message CoinType Coin Later}
    {related : Transcript → Later → Prop} {winsOther : Later → Prop}
    (inStep : Hearing.InStep related hearing other)
    (carries : ∀ transcript later, related transcript later → wins transcript → winsOther later)
    (owes : Owes other winsOther owed largest) : Owes hearing wins owed largest := by
  obtain ⟨alive, start, heard, finish, bound⟩ := owes
  refine ⟨alive, start, heard, fun path transcript reached won => ?_,
    fun path reached found atCoin => ?_⟩
  · obtain ⟨later, there, holds⟩ := inStep.swap.endAt path reached
    exact finish path later there (carries transcript later holds won)
  · obtain ⟨before, there, paired⟩ := inStep.swap.follow path found
    have coinBefore := congrArg Hearing.atCoin paired.shape_eq
    simp only [Hearing.shape, Hearing.atCoin_map, atCoin] at coinBefore
    refine le_trans (le_of_eq (paired.block_prEvent fun drawn =>
      alive (path ++ drawn) ∧ ¬ alive path).symm) ?_
    exact bound path before there coinBefore

/-- A hearing with its transcript through a function owes what the hearing owes at the wins
read through the function. -/
theorem Owes.map (change : Transcript → Later) {winsAfter : Later → Prop}
    (owes : Owes hearing (fun transcript => winsAfter (change transcript)) owed largest) :
    Owes (hearing.map change) winsAfter owed largest :=
  Owes.of_inStep (Hearing.inStep_map hearing change) (fun _ _ same won => same ▸ won) owes

end Rules

section Sequence

variable {Transcript Later : Type} {hearing : Hearing Message CoinType Coin Transcript}
  {next : Transcript → Hearing Message CoinType Coin Later} {wins : Later → Prop}
  {middle : Transcript → Prop} {owed : Prop}

/-- A hearing as an interaction from the one claim: it accepts its transcript as the output. -/
def alone {Claim Transcript : Type} (hearing : Claim → Hearing Message CoinType Coin Transcript) :
    Interaction Message CoinType Coin Claim Transcript Transcript where
  hearing := hearing
  accepts _ transcript output := output = transcript

/-- The sequence of two hearings owes what the theory's export of a sequence gives, at whatever
bound its error has. -/
theorem Owes.bindWithin {former latter largest : ENNReal}
    (first : Owes hearing middle owed former)
    (second : ∀ transcript, Owes (next transcript) wins (middle transcript) latter)
    (below : ∀ path, (alone fun _ : Unit => hearing).seqError (fun _ transcript => transcript)
      (alone next) (fun _ _ => former) (fun _ _ => latter) () path ≤ largest) :
    Owes (hearing.bind next) wins owed largest := by
  have joined := owes_of_export
    (Export.seq (first := alone fun _ : Unit => hearing) (second := alone next)
      (fun _ transcript => transcript)
      (exportOfOwes (interaction := alone fun _ : Unit => hearing) (fun _ => owed) middle former
        fun _ => first.weaken id (fun _ ⟨_, same, won⟩ => same ▸ won) le_rfl)
      (exportOfOwes (interaction := alone next) middle wins latter
        fun transcript => (second transcript).weaken id (fun _ ⟨_, same, won⟩ => same ▸ won)
          le_rfl)) () largest below
  refine (Owes.of_inStep (related := fun later (pair : Transcript × Later) => pair.2 = later)
    ?_ (fun later pair same won => ?_) joined).weaken (fun ⟨_, held⟩ => held)
    (fun _ won => won) le_rfl
  · exact (Hearing.InStep.refl hearing).bind fun transcript _ same => by
      subst same
      exact (Hearing.inStep_map (next transcript) fun later => (transcript, later)).swap.weaken
        fun _ _ same => by rw [same]
  · exact ⟨pair.2, (), ⟨rfl, rfl⟩, same ▸ won⟩

/-- **The sequence of two hearings owes what the first owes**, where the second owes at every
transcript what the first wins by: the errors add. -/
theorem Owes.bind {former latter : ENNReal} (first : Owes hearing middle owed former)
    (second : ∀ transcript, Owes (next transcript) wins (middle transcript) latter) :
    Owes (hearing.bind next) wins owed (former + latter) :=
  first.bindWithin second fun path =>
    Interaction.seqError_le (fun _ _ => le_rfl) (fun _ _ => le_rfl) () path

/-- **The same with one bound for both**, where the second never starts at a coin: a position is
charged the error of its own part alone. -/
theorem Owes.bindSame {largest : ENNReal} (first : Owes hearing middle owed largest)
    (second : ∀ transcript, Owes (next transcript) wins (middle transcript) largest)
    (start : ∀ transcript, (next transcript).atCoin = false) :
    Owes (hearing.bind next) wins owed largest :=
  first.bindWithin second fun path =>
    seqError_le_of_start (fun _ _ => le_rfl) (fun _ _ => le_rfl) start () path

end Sequence

end

end Demonstrandum.Source.Law
