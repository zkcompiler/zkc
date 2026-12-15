module

public import Demonstrandum.Theory.Compose.Inside
public import Demonstrandum.Theory.Provider.Ideal
import Demonstrandum.Theory.Provider.Referee

/-!
# The game of state restoration of two interactions that agree

Two interactions that agree are one interaction to whatever reads only their paths and which
outputs they accept at each end: each hearing, with every end replaced by the outputs that the
interaction accepts there, is one hearing (`Interaction.Agree.view_eq`). A game over a table
replays the hearing at the claim that a player gives along the values that it gives; with the
transcript through a function, the replay is the replay of the hearing with its transcript
through it (`Demonstrandum.replay_map`), so a game whose verdict reads the transcript only
through the outputs accepted there is one game at two interactions that agree
(`Interaction.Agree.stateRestorationAt`). The game of state restoration at a drawing, two
relations and an extractor is such a game (`Interaction.Agree.stateRestoration`): the same game,
its table, its counted classes and its verdict, with no hypothesis on the extractor.

Hearings in step at a function of their ends are hearings that hear alike through no map of
heard values (`Hearing.along_id_iff`): being in step is the relation of one tree to itself, and
hearing alike through a map relates a tree over some values to a tree over others.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim First Second Output : Type}

/-- **Two interactions that agree** are one hearing with each end replaced by the outputs
accepted there. -/
theorem Interaction.Agree.view_eq [DecidableEq CoinType]
    {first : Interaction Message CoinType Coin Claim First Output}
    {second : Interaction Message CoinType Coin Claim Second Output}
    (agree : first.Agree second) (claim : Claim) :
    (first.hearing claim).map (first.accepts claim) =
      (second.hearing claim).map (second.accepts claim) :=
  ((Interaction.agreeAt_iff.mp (agree.at claim)).map (joined := Eq) fun _ _ same =>
    funext fun output => propext (same output)).eq

variable [∀ type, SampleableType (Coin type)]

/-- A game over a table at a hearing with its transcript through a function is the game at the
hearing whose verdict reads the transcript through the function. -/
theorem stateRestorationAt_map {K : Type} [DecidableEq K] (key : Claim × List Message → K)
    (drawing : Drawing CoinType Coin) (hearing : Claim → Hearing Message CoinType Coin First)
    {Later : Type} (keep : Claim → First → Later)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Later → Answer → StateT σ ProbComp Bool)
    (noted : K → σ → σ) :
    stateRestorationAt key drawing (fun claim => (hearing claim).map (keep claim)) others world
        initial classes won noted =
      stateRestorationAt key drawing hearing others world initial classes
        (fun state claim path transcript answer => won state claim path (keep claim transcript)
          answer) noted := by
  unfold stateRestorationAt
  congr 1
  funext hidden given
  refine bind_congr fun state => ?_
  rcases state with ⟨left, _⟩
  simp only [replay_map, bind_map_left]
  refine bind_congr ?_
  rintro (_ | ⟨path, transcript⟩) <;> rfl

variable [DecidableEq CoinType] {first : Interaction Message CoinType Coin Claim First Output}
  {second : Interaction Message CoinType Coin Claim Second Output}

/-- **A game over a table whose verdict reads an end only through the outputs accepted there**
is one game at two interactions that agree. -/
theorem Interaction.Agree.stateRestorationAt (agree : first.Agree second) {K : Type}
    [DecidableEq K] (key : Claim × List Message → K) (drawing : Drawing CoinType Coin)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → (Output → Prop) → Answer →
      StateT σ ProbComp Bool)
    (noted : K → σ → σ) :
    Demonstrandum.stateRestorationAt key drawing first.hearing others world initial classes
        (fun state claim path transcript answer =>
          won state claim path (first.accepts claim transcript) answer) noted =
      Demonstrandum.stateRestorationAt key drawing second.hearing others world initial classes
        (fun state claim path transcript answer =>
          won state claim path (second.accepts claim transcript) answer) noted := by
  rw [← stateRestorationAt_map key drawing first.hearing first.accepts others world initial
      classes won noted,
    ← stateRestorationAt_map key drawing second.hearing second.accepts others world initial
      classes won noted]
  rw [show (fun claim => (first.hearing claim).map (first.accepts claim)) =
      (fun claim => (second.hearing claim).map (second.accepts claim)) from
    funext agree.view_eq]

open Classical in
/-- **The game of state restoration of two interactions that agree is one game**, at a common
drawing, relations and extractor. -/
theorem Interaction.Agree.stateRestoration [DecidableEq Claim] [DecidableEq Message]
    (agree : first.Agree second) {Witness OutputWitness : Type} (drawing : Drawing CoinType Coin)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path Message CoinType Coin → Output → OutputWitness → Option Witness) :
    first.stateRestoration drawing relationIn relationOut extract =
      second.stateRestoration drawing relationIn relationOut extract :=
  agree.stateRestorationAt id drawing unifSpec ownDraws () []
    (fun _ claim path accepts (answer : Output × OutputWitness) =>
      pure (decide (accepts answer.1 ∧ relationOut answer.1 answer.2 ∧
        ¬ ∃ witness, extract claim path answer.1 answer.2 = some witness ∧
          relationIn claim witness)))
    (fun _ state => state)

omit [∀ type, SampleableType (Coin type)] [DecidableEq CoinType] in
/-- **Hearings in step at a function of their ends hear alike through no map of heard
values.** -/
theorem Hearing.along_id_iff {Transcript Later : Type} {carry : Transcript → Later}
    {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} :
    Hearing.Along id carry hearing other ↔
      Hearing.InStep (fun transcript later => later = carry transcript) hearing other := by
  constructor
  · intro along
    induction along with
    | done transcript => exact .done rfl
    | reject => exact .reject
    | hear _ inner => exact .hear inner
    | coin type _ inner => exact .coin type inner
  · intro inStep
    induction inStep with
    | done same => rw [same]; exact .done _
    | reject => exact .reject
    | hear _ inner => exact .hear inner
    | coin type _ inner => exact .coin type inner

end

end Demonstrandum
