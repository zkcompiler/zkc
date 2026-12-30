module

public import Demonstrandum.Game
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
the first world; and the two referees agree. The plays of the two games, by a player and by the
translated player, are then one run, and after it each its own referee (`play_carried`). Where the
two referees give the same verdict, the two winning probabilities are equal
(`advantage_translated_map`); where the first says yes at most as often as the second, the given
player wins at most as often as the translated one (`advantage_translated_map_le`). A map of
outputs carries what a player of the first game gives onto what a player of the second gives, and
the second referee reads the map.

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

/-- A play whose referee reads a map of what the player gives is the play of the player whose
output is mapped. -/
theorem play_map (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (referee : Hidden → Output' → StateT State ProbComp Bool) (map : Output → Output')
    (player : Input → OracleComp oracles Output) :
    play world initial setup referee (fun input => map <$> player input) =
      play world initial setup (fun hidden output => referee hidden (map output)) player := by
  simp [play, simulateQ_map]

/-- **Two plays with one run before their referees.** Where `carry` takes the handler's own
state and the second world's state to the first world's state, and under it the setups agree
(from the handler's start) and each translated query run in the second world is the query run in
the first world, the play of the first game by a player and the play of the second game by the
translated player are one run, of the player under the handler in the second world, and then each
its own referee: the first at the carried state, the second at the state of the second world. -/
theorem play_carried (handler : QueryImpl oracles (StateT Own (OracleComp oracles')))
    (start : Own) (world : QueryImpl.Stateful unifSpec oracles State) (initial : State)
    (setup : StateT State ProbComp (Hidden × Input))
    (world' : QueryImpl.Stateful unifSpec oracles' State') (initial' : State')
    (setup' : StateT State' ProbComp (Hidden × Input)) (carry : Own × State' → State)
    (setups : Prod.map id (fun state => carry (start, state)) <$> setup'.run initial' =
      setup.run initial)
    (queries : ∀ asked own state,
      (fun result => (result.1.1, carry (result.1.2, result.2))) <$>
          (simulateQ world' ((handler asked).run own)).run state =
        (world asked).run (carry (own, state)))
    (player : Input → OracleComp oracles Output) :
    ∃ run : ProbComp (Hidden × Output × Own × State'),
      (∀ referee : Hidden → Output → StateT State ProbComp Bool,
        play world initial setup referee player =
          run >>= fun ended => Prod.fst <$> (referee ended.1 ended.2.1).run (carry ended.2.2)) ∧
      ∀ referee' : Hidden → Output → StateT State' ProbComp Bool,
        play world' initial' setup' referee' (translated handler start player) =
          run >>= fun ended => Prod.fst <$> (referee' ended.1 ended.2.1).run ended.2.2.2 := by
  have carried : ∀ (input : Input) (state : State'),
      (simulateQ world (player input)).run (carry (start, state)) =
        Prod.map id carry <$> (simulateQ (underWorld handler world') (player input)).run
          (start, state) := fun input state =>
    (map_run_simulateQ_eq_of_query_map_eq _ _ carry (fun asked restored => by
      rw [← queries asked restored.1 restored.2, underWorld_run, Functor.map_map]
      rfl) (player input) (start, state)).symm
  refine ⟨setup'.run initial' >>= fun drawn => (fun result => (drawn.1.1, result)) <$>
    (simulateQ (underWorld handler world') (player drawn.1.2)).run (start, drawn.2),
    fun referee => ?_, fun referee' => ?_⟩
  · simp only [play, StateT.run'_eq, StateT.run_bind, ← setups, bind_map_left, Prod.map_fst,
      Prod.map_snd, id_eq, carried, map_bind, bind_assoc]
  · simp only [play, translated, StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
    simp only [← StateT.run'_eq, run_simulateQ_simulateQ_run', bind_map_left]

/-- **A game carried onto another.** The advantage of a player is the advantage of the translated
player whose output is mapped, where the setups and the queries agree as in `play_carried`, under
the carried state the first referee gives what the second gives at the map of what the player
gives, and the two games have one baseline. -/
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
  obtain ⟨run, first, second⟩ := play_carried handler start world initial setup world' initial'
    setup' carry setups queries player
  change Pr{let won ← play world initial setup referee player}[won = true] - baseline =
    Pr{let won ← (play world' initial' setup' referee'
      (fun input => map <$> translated handler start player input))}[won = true] - baseline
  rw [play_map, first, second]
  simp only [referees]

/-- **A game carried onto another that is won at least as often.** The advantage of a player is
at most the advantage of the translated player whose output is mapped, where the setups and the
queries agree as in `play_carried`, under the carried state the first referee says yes at most as
often as the second at the map of what the player gives, and the two games have one
baseline. -/
theorem advantage_translated_map_le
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
      Pr{let won ← (Prod.fst <$> (referee hidden output).run (carry (own, state)))}[won = true] ≤
        Pr{let won ← (Prod.fst <$> (referee' hidden (map output)).run state)}[won = true])
    (player : Input → OracleComp oracles Output) :
    (Game.search oracles world initial setup referee baseline classes).advantage player ≤
      (Game.search oracles' world' initial' setup' referee' baseline classes').advantage
        (fun input => map <$> translated handler start player input) := by
  obtain ⟨run, first, second⟩ := play_carried handler start world initial setup world' initial'
    setup' carry setups queries player
  change Pr{let won ← play world initial setup referee player}[won = true] - baseline ≤
    Pr{let won ← (play world' initial' setup' referee'
      (fun input => map <$> translated handler start player input))}[won = true] - baseline
  rw [play_map, first, second]
  refine tsub_le_tsub_right ?_ baseline
  simp only [map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun ended _ => ?_
  exact referees ended.1 ended.2.1 ended.2.2.1 ended.2.2.2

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

end

end Demonstrandum
