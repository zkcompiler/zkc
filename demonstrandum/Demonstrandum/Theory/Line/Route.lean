module

public import Demonstrandum.Theory.Line
public import Demonstrandum.Theory.Route
public import Demonstrandum.Theory.Route.Keys
import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.StateRestoration.Replay

/-!
# The route of a line

A player of the non-interactive game of a line wins no more often than the player built
from it wins state restoration, and the built player asks no more cells than the given one
asks strings. The table of strings at the lines of keys is the table of cells, since two
keys have two lines; a string that is no line is never asked by the referee.

The reading of a string as a claim and heard values is a partial map of keys, one to one where it
reads (`Line.apart`), and the built player is the given one under the handler of that map
(`keyHandler`): it answers a string that is no line from a table of its own, which it fills by
draws of its own. So the law is of games whose other oracles are a world beside a player's
own draws, with classes that count no draw: a world that answers a draw otherwise, or takes
note of one, tells the built player from the given one, and a class that counts draws counts
the built player's.

The proof carries the non-interactive game onto state restoration (`advantage_translated_map`). The
state of state restoration, beside the built player's own table, is carried onto the state of
the non-interactive game by merging the two tables (`keyMerge`): at a line, the cell of what
it reads as; at a string that is no line, the built player's own entry. A query of the
player, translated and run in state restoration, is the query in the non-interactive game at
the merged table, and so is a cell that the referee asks. The two winning probabilities are
then equal.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The built player of state restoration: the given player under the handler of the reading of
the line. A string that reads as a claim and heard values is asked as their cell, and any other
string is answered from a table of the built player's own. -/
def Line.toStateRestoration {Message Claim Bytes Seed κ Given : Type} {rest : OracleSpec.{0, 0} κ}
    [SampleableType Seed] [DecidableEq Bytes] (line : Line Claim Message Bytes)
    (player : Unit → OracleComp ((unifSpec + rest) + Table Bytes Seed) Given) :
    Unit → OracleComp ((unifSpec + rest) + Cells Claim Message Seed) Given :=
  fun input => (simulateQ (keyHandler line.read) (player input)).run' ∅

end

public section

section Merge

variable {Message Claim Bytes Seed : Type} [DecidableEq Bytes] [SampleableType Seed]
  {κ σ : Type} [DecidableEq Claim] [DecidableEq Message]

omit [DecidableEq Bytes] [DecidableEq Claim] [DecidableEq Message] in
/-- Two strings that read as one key are one string: the line of the key. -/
theorem Line.apart (line : Line Claim Message Bytes) (first second : Bytes)
    (key : Claim × List Message) (reads : line.read first = some key)
    (reads' : line.read second = some key) : first = second :=
  (line.write_read _ _ reads).symm.trans (line.write_read _ _ reads')

/-- A replay that asks the cells at the lines of the keys, from the merged table, is the
replay that asks the cells themselves, from the table of cells, with its final table merged
with the same other table. -/
theorem Line.replay_run_merge (line : Line Claim Message Bytes) {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp)) {CoinType : Type} {Coin : CoinType → Type}
    {Transcript : Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (hearing : Hearing Message CoinType Coin Transcript) (claim : Claim)
    (before heard : List Message) (own : (Table Bytes Seed).QueryCache) (state : σ)
    (cells : (Cells Claim Message Seed).QueryCache) :
    (replay draw (fun before => tableWorld (K := Bytes) world (fun _ state => state)
        (.inr (line.write (claim, before)))) hearing before heard).run
        (state, keyMerge line.read cells own) =
      Prod.map id (fun restored => (restored.1, keyMerge line.read restored.2 own)) <$>
        (replay draw (fun before => tableWorld (K := Claim × List Message) world
          (fun _ state => state) (.inr (claim, before))) hearing before heard).run
          (state, cells) := by
  rw [replay_eq_simulateQ, replay_eq_simulateQ (cell := fun before => tableWorld
    (K := Claim × List Message) world (fun _ state => state) (.inr (claim, before))),
    map_run_simulateQ_eq_of_query_map_eq]
  rintro before ⟨state, cells⟩
  change Prod.map id _ <$> (tableWorld (K := Claim × List Message) world (fun _ state => state)
    (.inr (claim, before))).run (state, cells) = (tableWorld (K := Bytes) world
      (fun _ state => state) (.inr (line.write (claim, before)))).run
        (state, keyMerge line.read cells own)
  rw [tableWorld_run_inr, tableWorld_run_inr, ← randomOracle_run_map
    (fun cells => keyMerge line.read cells own) (claim, before) (line.write (claim, before))
    (fun cells => keyMerge_apply_of_read line.read _ _ (line.read_write _))
    (fun cells seed => keyMerge_cacheQuery_cells line.read line.apart _ _ (line.read_write _) _)]
  simp [Functor.map_map]

end Merge

end

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript Bytes : Type}
  [∀ type, SampleableType (Coin type)] [DecidableEq Bytes] [DecidableEq Claim]
  [DecidableEq Message] {κ σ Answer : Type}

public section

/-- The law of the route of a line: the built player keeps to the budget of the given one,
and the advantage in the non-interactive game is at most its advantage in state restoration. -/
theorem Line.nonInteractive_le (line : Line Claim Message Bytes) (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ) :
    let direct := nonInteractive line drawing hearing (unifSpec + rest) (drawsAnd world) initial
      (beside classes) won noted
    let restored := stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
      (beside classes) won noted
    (∀ budget player, direct.within budget player →
      restored.within budget (line.toStateRestoration player)) ∧
    ∀ budget player, direct.within budget player →
      direct.advantage player ≤ restored.advantage (line.toStateRestoration player) := by
  dsimp only
  have same : ∀ player : Unit → OracleComp ((unifSpec + rest) + Table Bytes drawing.Seed)
      (Claim × List Message × Answer),
      (fun input => id <$> translated (keyHandler line.read) ∅ player input) =
        line.toStateRestoration player := fun _ => funext fun _ => id_map _
  refine ⟨fun budget player held => ?_, fun budget player _ => le_of_eq ?_⟩
  · refine (congrArg (Game.within _ budget) (same player)).mp ?_
    refine within_translated_map (keyHandler line.read) ∅ _ _ _ _ _ _ _ _ 0 0 _ _ budget budget ?_
      id player held
    intro entry member
    rcases List.mem_cons.1 member with rfl | member
    · refine ⟨(cells, Sum.isRight), List.mem_cons_self, le_rfl, fun asked own => ?_⟩
      exact keyHandler_isQueryBoundP line.read _ _ (fun _ => rfl)
        (fun _ counts => by simp at counts)
        (fun _ _ _ _ => rfl) asked own
    · obtain ⟨named, namedMember, rfl⟩ := List.mem_map.1 member
      refine ⟨(named.1, Sum.elim named.2 fun _ => false),
        List.mem_cons_of_mem _ (List.mem_map_of_mem namedMember), le_rfl, fun asked own => ?_⟩
      obtain ⟨original, -, rfl⟩ := List.mem_map.1 namedMember
      exact keyHandler_isQueryBoundP line.read _ _ (fun _ => rfl) (fun _ counts => counts)
        (fun _ _ _ counts => by simp at counts) asked own
  · refine Eq.trans ?_ (congrArg (Game.advantage _) (same player))
    refine advantage_translated_map (keyHandler line.read) ∅ _ _ _ _ _ _ _ _ id 0 _ _
      (fun restored => (restored.2.1, keyMerge line.read restored.2.2 restored.1)) ?_ ?_ ?_ player
    · change Prod.map id _ <$> (pure (((), ()), (initial, ∅)) : ProbComp _) =
        pure (((), ()), (initial, ∅))
      simp [keyMerge_empty]
    · rintro asked own ⟨state, cells⟩
      refine (run_keyHandler_keyMerge line.read line.apart world noted asked own state
        cells).trans ?_
      congr 3
      funext bytes state
      cases reads : line.read bytes <;> simp [keyNotes, reads]
    · rintro - ⟨claim, heard, answer⟩ own ⟨state, cells⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind, line.replay_run_merge,
        bind_map_left, map_bind]
      refine bind_congr fun replayed => ?_
      rcases replayed with ⟨_ | ⟨path, transcript⟩, state', cells'⟩
      · simp
      · simp [StateT.mk, StateT.run, id]

end

@[expose] public section

/-- The route of a line: from the non-interactive game to state restoration, with no
loss. -/
noncomputable def Line.route (line : Line Claim Message Bytes) (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript) (rest : OracleSpec.{0, 0} κ)
    (world : QueryImpl rest (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ) :
    Route (nonInteractive line drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted)
      [stateRestoration drawing hearing (unifSpec + rest) (drawsAnd world) initial
        (beside classes) won noted] :=
  { constructions :=
      (⟨line.toStateRestoration, fun budget => budget,
        (line.nonInteractive_le drawing hearing rest world initial classes won noted).1⟩, ())
    error := fun _ advantages => advantages.headD 0
    monotone := fun _ _ _ related => by
      cases related with
      | nil => exact le_rfl
      | cons first _ => exact first
    bound := (line.nonInteractive_le drawing hearing rest world initial classes won noted).2 }

end

end Demonstrandum
