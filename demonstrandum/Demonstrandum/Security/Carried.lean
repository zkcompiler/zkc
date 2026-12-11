module

public import Demonstrandum.Security.Spec.Model
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# A game carried onto another

Two games that a player wins or loses can be one game under other names. A player of the
first game is carried onto the second by a translation of its queries: a handler that answers
each query of the first game's oracles by a computation over the second game's oracles, with
a state of its own. The translated player is the player under the handler, from a start of
that state.

A map carries the state of the second game's world, beside the handler's own state, onto the
state of the first game's world. Under it three things hold: the setups agree; each query of
the first game, translated and run in the second world, is carried onto the same query run in
the first world; and the two referees give the same verdict. Then a play of the first game is
the play of the second game by the translated player, as one computation, and the two
winning probabilities are equal. Where the two games' players give outputs of different types,
a map of outputs carries what a player of the first gives onto what a player of the second
gives, and the second referee reads the map.

The translated player keeps a budget where each class of the second game has a class of the
first such that a translated query asks at most one counted query of the second class, and
none where the query it translates is not counted in the first class; the second class's
budget is at least the first's. With the same budget and classes of the same name, this is
the case that names agree.

The advantage of a search game with nothing set up and no baseline is the chance that the
referee says yes after the player's play under the world (`Game.search_advantage`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {Index Index' : Type} {oracles : OracleSpec.{0, 0} Index}
  {oracles' : OracleSpec.{0, 0} Index'} {Own State State' Hidden Input Output Output' : Type}

@[expose] public section

/-- The translated player: the player under the handler, from a start of the handler's own
state. -/
def translated (handler : QueryImpl oracles (StateT Own (OracleComp oracles'))) (start : Own)
    (player : Input → OracleComp oracles Output) : Input → OracleComp oracles' Output :=
  fun input => (simulateQ handler (player input)).run' start

/-- A handler run in a world of the oracles that it asks, as one handler of the first oracles
with both states. -/
def underWorld (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (world' : QueryImpl.Stateful unifSpec oracles' State') :
    QueryImpl.Stateful unifSpec oracles (Own × State') :=
  ⟨fun asked => StateT.mk fun state =>
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ world' ((handler asked).run state.1)).run state.2⟩

end

public section

/-- A search with nothing set up and no baseline: its advantage is the probability that the
referee says yes after the player's play under the world. -/
theorem Game.search_advantage {Index : Type} (oracles : OracleSpec.{0, 0} Index)
    {State Output : Type} (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (referee : Unit → Output → StateT State ProbComp Bool) (classes : List (Key × (Index → Bool)))
    (player : Unit → OracleComp oracles Output) :
    (Game.search oracles world initial (pure ((), ())) referee 0 classes).advantage player =
      Pr{let won ← (simulateQ world (player ())).run initial >>= fun played =>
        (referee () played.1).run' played.2}[won = true] := by
  simp only [Game.search, play, tsub_zero, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    pure_bind, map_bind]

/-- A query of the handler under the world: the translated query run in the world. -/
theorem underWorld_run (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (world' : QueryImpl.Stateful unifSpec oracles' State') (asked : Index) (own : Own)
    (state : State') :
    (underWorld handler world' asked).run (own, state) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ world' ((handler asked).run own)).run state := rfl

/-- A computation under the handler and then the world, from a state of each, is the
computation under the two as one handler. -/
theorem run_simulateQ_under (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (world' : QueryImpl.Stateful unifSpec oracles' State') {α : Type}
    (computation : OracleComp oracles α) (own : Own) (state : State') :
    (simulateQ world' ((simulateQ handler computation).run own)).run state =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (underWorld handler world') computation).run (own, state) := by
  induction computation using OracleComp.inductionOn generalizing own state with
  | pure value => simp
  | query_bind asked continuation same =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, underWorld,
      StateT.run_mk, bind_map_left, map_bind]
    refine bind_congr fun result => ?_
    exact same result.1.1 result.1.2 result.2

/-- A computation under the handler, run in the world, is the computation under the handler
under the world, which keeps the handler's own state beside the world's. -/
theorem run_simulateQ_simulateQ_run'
    (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (world' : QueryImpl.Stateful unifSpec oracles' State') (start : Own) {α : Type}
    (computation : OracleComp oracles α) (state : State') :
    (simulateQ world' ((simulateQ handler computation).run' start)).run state =
      (fun result => (result.1, result.2.2)) <$>
        (simulateQ (underWorld handler world') computation).run (start, state) := by
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map,
    simulateQ_StateT_StateT_compose handler world' (underWorld handler world')
      (fun asked own state => by simp [underWorld, StateT.mk, Functor.map_map])]
  simp [Functor.map_map]

/-- **A play carried onto another.** The play of the first game by a player is the play of
the second game by the translated player, where `carry` takes the handler's own state and the
second world's state to the first world's state, and under it the setups agree (from the
handler's start), each translated query run in the second world is the query run in the
first world, and the referees give the same verdict. -/
theorem play_translated (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output → StateT State' ProbComp Bool)
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Prod.fst <$> (referee hidden output).run (carry (own, state)) =
        Prod.fst <$> (referee' hidden output).run state)
    (player : Input → OracleComp oracles Output) :
    play world initial setup referee player =
      play world' initial' setup' referee' (translated handler start player) := by
  have carried : ∀ (input : Input) (state : State'),
      (simulateQ world (player input)).run (carry (start, state)) =
        Prod.map id carry <$> (simulateQ (underWorld handler world') (player input)).run
          (start, state) := fun input state =>
    (map_run_simulateQ_eq_of_query_map_eq _ _ carry (fun asked restored => by
      rw [← queries asked restored.1 restored.2, underWorld_run, Functor.map_map]
      rfl) (player input) (start, state)).symm
  simp only [play, translated, StateT.run'_eq, StateT.run_bind, ← setups, bind_map_left,
    Prod.map_fst, Prod.map_snd, id_eq, carried, map_bind]
  simp only [← StateT.run'_eq, run_simulateQ_simulateQ_run']
  refine bind_congr fun drawn => ?_
  rw [bind_map_left]
  refine bind_congr fun result => ?_
  simpa only [StateT.run'_eq] using referees drawn.1.1 result.1 result.2.1 result.2.2

/-- The advantage of a player in a game carried onto another is the advantage of the
translated player in the other, under the hypotheses of `play_translated` and with one
baseline. -/
theorem advantage_translated (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output → StateT State' ProbComp Bool)
    (baseline : ENNReal) (classes : List (Key × (Index → Bool)))
    (classes' : List (Key × (Index' → Bool)))
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Prod.fst <$> (referee hidden output).run (carry (own, state)) =
        Prod.fst <$> (referee' hidden output).run state)
    (player : Input → OracleComp oracles Output) :
    (Game.search oracles world initial setup referee baseline classes).advantage player =
      (Game.search oracles' world' initial' setup' referee' baseline classes').advantage
        (translated handler start player) := by
  change Pr{let won ← play world initial setup referee player}[won = true] - baseline =
    Pr{let won ← play world' initial' setup' referee' (translated handler start player)}[
      won = true] - baseline
  rw [play_translated handler start world initial setup referee world' initial' setup' referee'
    carry setups queries referees player]

/-- A play whose referee reads a map of what the player gives is the play of the player whose
output is mapped. -/
theorem play_map (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output' → StateT State ProbComp Bool) (map : Output → Output')
    (player : Input → OracleComp oracles Output) :
    play world initial setup referee (fun input => map <$> player input) =
      play world initial setup (fun hidden output => referee hidden (map output)) player := by
  simp [play, simulateQ_map]

/-- **A play carried onto another of another output.** The play of the first game by a player
is the play of the second game by the translated player whose output is mapped, where the
referee of the first game at what the player gives agrees with the referee of the second at
its map, and the setups and the queries agree as in `play_translated`. -/
theorem play_translated_map (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output' → StateT State' ProbComp Bool) (map : Output → Output')
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Prod.fst <$> (referee hidden output).run (carry (own, state)) =
        Prod.fst <$> (referee' hidden (map output)).run state)
    (player : Input → OracleComp oracles Output) :
    play world initial setup referee player =
      play world' initial' setup' referee'
        (fun input => map <$> translated handler start player input) := by
  rw [play_map]
  exact play_translated handler start world initial setup referee world' initial' setup'
    (fun hidden output => referee' hidden (map output)) carry setups queries referees player

/-- The advantage of a player in a game carried onto another of another output is the
advantage of the translated player whose output is mapped, under the hypotheses of
`play_translated_map` and with one baseline. -/
theorem advantage_translated_map
    (handler : QueryImpl oracles (StateT Own (OracleComp oracles'))) (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output' → StateT State' ProbComp Bool) (map : Output → Output')
    (baseline : ENNReal) (classes : List (Key × (Index → Bool)))
    (classes' : List (Key × (Index' → Bool)))
    (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (referees : ∀ hidden output own state,
      Prod.fst <$> (referee hidden output).run (carry (own, state)) =
        Prod.fst <$> (referee' hidden (map output)).run state)
    (player : Input → OracleComp oracles Output) :
    (Game.search oracles world initial setup referee baseline classes).advantage player =
      (Game.search oracles' world' initial' setup' referee' baseline classes').advantage
        (fun input => map <$> translated handler start player input) := by
  change Pr{let won ← play world initial setup referee player}[won = true] - baseline =
    Pr{let won ← (play world' initial' setup' referee'
      (fun input => map <$> translated handler start player input))}[won = true] - baseline
  rw [play_translated_map handler start world initial setup referee world' initial' setup'
    referee' map carry setups queries referees player]

/-- **The budget of a translated player, against another budget.** Each class of the second
game has a class of the first whose budget is at most its own, such that each translated query
asks at most one query counted in the second class where the query it translates is counted in
the first class, and none where it is not. Then a player within a budget of the first game
translates, with its output mapped, to a player within the other budget of the second. -/
theorem within_translated_map
    (handler : QueryImpl oracles (StateT Own (OracleComp oracles'))) (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output' → StateT State' ProbComp Bool)
    (baseline baseline' : ENNReal) (classes : List (Key × (Index → Bool)))
    (classes' : List (Key × (Index' → Bool))) (budget budget' : Budget)
    (matching : ∀ entry ∈ classes', ∃ counted ∈ classes, budget counted.1 ≤ budget' entry.1 ∧
      ∀ asked own, ((handler asked).run own).IsQueryBoundP (fun index => entry.2 index = true)
        (if counted.2 asked then 1 else 0))
    (map : Output → Output') (player : Input → OracleComp oracles Output)
    (held : (Game.search oracles world initial setup referee baseline classes).within budget
      player) :
    (Game.search oracles' world' initial' setup' referee' baseline' classes').within budget'
      (fun input => map <$> translated handler start player input) := by
  intro (input : Input) (entry : Key × (Index' → Bool)) member
  obtain ⟨counted, countedMember, below, steps⟩ := matching entry member
  change (map <$> (simulateQ handler (player input)).run' start).IsQueryBoundP
    (fun index : Index' => entry.2 index = true) (budget' entry.1)
  rw [isQueryBoundP_map_iff, StateT.run'_eq, isQueryBoundP_map_iff]
  have counts : (player input).IsQueryBoundP (fun index : Index => counted.2 index = true)
      (budget counted.1) := held input counted countedMember
  exact (counts.simulateQ_run_of_step
    (fun asked countedHere own => by simpa [countedHere] using steps asked own)
    (fun asked notCounted own => by simpa [notCounted] using steps asked own) start).mono below

/-- **The budget of a translated player.** Each class of the second game has a class of the
first of the same name, such that each translated query asks at most one query counted in the
second class where the query it translates is counted in the first class, and none where it
is not. Then a player within a budget of the first game translates to a player within the
same budget of the second. -/
theorem within_translated (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (start : Own)
    (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output → StateT State ProbComp Bool)
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input))
    (referee' : Hidden → Output → StateT State' ProbComp Bool)
    (baseline baseline' : ENNReal) (classes : List (Key × (Index → Bool)))
    (classes' : List (Key × (Index' → Bool)))
    (matching : ∀ entry ∈ classes', ∃ counted ∈ classes, counted.1 = entry.1 ∧
      ∀ asked own, ((handler asked).run own).IsQueryBoundP (fun index => entry.2 index = true)
        (if counted.2 asked then 1 else 0))
    (budget : Budget) (player : Input → OracleComp oracles Output)
    (held : (Game.search oracles world initial setup referee baseline classes).within budget
      player) :
    (Game.search oracles' world' initial' setup' referee' baseline' classes').within budget
      (translated handler start player) := by
  have mapped := within_translated_map handler start world initial setup referee world' initial'
    setup' referee' baseline baseline' classes classes' budget budget
    (fun entry member => by
      obtain ⟨counted, countedMember, named, steps⟩ := matching entry member
      exact ⟨counted, countedMember, named ▸ le_rfl, steps⟩) id player held
  have same : (fun input => id <$> translated handler start player input) =
      translated handler start player := funext fun input => id_map _
  exact (congrArg ((Game.search oracles' world' initial' setup' referee' baseline'
    classes').within budget) same).mp mapped

end

end Demonstrandum
