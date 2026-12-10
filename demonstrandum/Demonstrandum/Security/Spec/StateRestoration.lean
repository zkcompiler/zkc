module

public import Demonstrandum.Security.Spec.Interaction
public import Demonstrandum.Security.Spec.Model
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-!
# The game of state restoration

One object runs through the games of the theory: a table of seeds, keyed by a claim and the
values heard so far. A player asks cells of it in any order and gives a claim and a full
list of heard values. The referee replays the hearing process of that claim on those values:
at each block it asks the cell of the claim and the values heard before the block, and draws
the block's coins from the seed. Coins are never in a key, so a player cannot choose them;
the claim always is, which makes every statement adaptive. A seed that gives no coin, a
hearing process that rejects and heard values that are no full path of it lose the game.

One maker gives every game of this kind. Beside the table a player asks the game's other
oracles, answered by a world with a state of its own: draws of its own, and a hash where a
commitment is one. What wins is the game's: a verdict on the replayed path, in that world,
which is given the world's state as the player left it, before the verdict asks anything.
An interaction whose decision reads no world is the instance with draws alone: the player
wins where the decision accepts with an output in the relation and the extractor's witness
along the path is none of the claim. Soundness is that game with a unit for the witness.

A cell is counted by the class of the table. Every key has a cell.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript : Type}

/-- A table of seeds by key. -/
abbrev Table (K Seed : Type) : OracleSpec K := fun _ => Seed

/-- The table of seeds of state restoration: a cell for a claim and the values heard so
far. -/
abbrev Cells (Claim Message Seed : Type) : OracleSpec (Claim × List Message) :=
  Table (Claim × List Message) Seed

/-- Where a hearing process stands at a block, the coins of the block, drawn from the seed
that `cell` gives at the values heard so far, with the process after them; none where a draw
gives nothing. Anywhere else, the process as it stands. -/
def settle {m : Type → Type} [Monad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (hearing : Hearing Message CoinType Coin Transcript) (before : List Message) :
    m (Option (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript)) :=
  match hearing with
  | .coin _ _ => (Hearing.blockFrom draw 0 hearing ·) <$> cell before
  | _ => pure (some ([], hearing))

/-- The replay of heard values along a hearing process: the coins of each block are drawn
from the seed that `cell` gives at the values heard before the block. It gives the path and
the transcript; none where a draw gives nothing, the process rejects, or the values are no
full path of it. `before` are the values heard so far and `rest` the ones to come. -/
def replay {m : Type → Type} [Monad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed) :
    Hearing Message CoinType Coin Transcript → (before rest : List Message) →
      m (Option (Path Message CoinType Coin × Transcript))
  | hearing, before, [] => do
    match ← settle draw cell hearing before with
    | some (coins, .done transcript) => pure (some (coins, transcript))
    | _ => pure none
  | hearing, before, message :: rest => do
    match ← settle draw cell hearing before with
    | some (coins, .hear next) => do
      let tail ← replay draw cell (next message) (before ++ [message]) rest
      pure (tail.map fun (path, transcript) => (coins ++ .heard message :: path, transcript))
    | _ => pure none

/-- The world of a game with a table: the game's other oracles over their state, and the
table, whose cells are drawn when first asked. The other oracles' state takes note of each
key asked, by `noted`. -/
def tableWorld {κ σ K Seed : Type} [SampleableType Seed] [DecidableEq K]
    {others : OracleSpec.{0, 0} κ} (world : QueryImpl others (StateT σ ProbComp))
    (noted : K → σ → σ) :
    QueryImpl.Stateful unifSpec (others + Table K Seed) (σ × (Table K Seed).QueryCache) :=
  ⟨fun
    | .inl asked => StateT.mk fun (state, table) => do
      let (reply, state) ← (world asked).run state
      pure (reply, (state, table))
    | .inr key => StateT.mk fun (state, table) => do
      let (seed, table) ← ((Table K Seed).randomOracle key).run table
      pure (seed, (noted key state, table))⟩

/-- The class of the cells of a table. -/
def cells : Key := key% "cells"

/-- A game over a table of seeds whose cell for a claim and the values heard so far is at
`key` of them. A player asks the other oracles and cells, and gives a claim, heard values
and an answer. The referee replays the heard values from the table and says by `won` whether
the player won: at the state of the other oracles as the player left it, the claim, the
path, the transcript and the answer, in the world of the other oracles. `classes` are the
counted classes of the other oracles. The state of the other oracles takes note, by `noted`,
of each key that the player asks: a game whose verdict reads what the player had asked of
the other oracles when it first asked a cell keeps it there. -/
noncomputable def stateRestorationAt [∀ type, SampleableType (Coin type)]
    {K : Type} [DecidableEq K] (key : Claim × List Message → K)
    (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : K → σ → σ := fun _ state => state) :
    Game :=
  Game.search (others + Table K drawing.Seed) (tableWorld world noted) (initial, ∅)
    (setup := pure ((), ()))
    (referee := fun _ (given : Claim × List Message × Answer) => do
      let (left, _) ← get
      let replayed ← replay drawing.draw
        (fun before => tableWorld (K := K) world (fun _ state => state)
          (.inr (key (given.1, before))))
        (hearing given.1) [] given.2.1
      match replayed with
      | none => pure false
      | some (path, transcript) => StateT.mk fun (state, table) => do
        let (verdict, state) ← (won left given.1 path transcript given.2.2).run state
        pure (verdict, (state, table)))
    (baseline := 0)
    (classes := (cells, Sum.isRight) ::
      classes.map fun entry => (entry.1, Sum.elim entry.2 fun _ => false))

/-- State restoration: the game over the table whose keys are the claim and the values heard
so far themselves. -/
noncomputable def stateRestoration [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message]
    (drawing : Drawing CoinType Coin)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    {κ σ Answer : Type} (others : OracleSpec.{0, 0} κ)
    (world : QueryImpl others (StateT σ ProbComp)) (initial : σ)
    (classes : List (Key × (κ → Bool)))
    (won : σ → Claim → Path Message CoinType Coin → Transcript → Answer → StateT σ ProbComp Bool)
    (noted : Claim × List Message → σ → σ := fun _ state => state) :
    Game :=
  stateRestorationAt id drawing hearing others world initial classes won noted

/-- A player's own draws, as the other oracles of a game with nothing else beside the
table. -/
def ownDraws : QueryImpl unifSpec (StateT Unit ProbComp) :=
  ⟨fun asked => liftM (unifSpec.query asked)⟩

/-- A world beside a player's own draws. -/
def drawsAnd {κ σ : Type} {others : OracleSpec.{0, 0} κ}
    (world : QueryImpl others (StateT σ ProbComp)) :
    QueryImpl (unifSpec + others) (StateT σ ProbComp) :=
  ⟨fun
    | .inl asked => liftM (unifSpec.query asked)
    | .inr asked => world asked⟩

/-- Classes of oracles, beside a player's own draws: no class counts a draw. -/
def beside {κ : Type} (classes : List (Key × (κ → Bool))) : List (Key × (ℕ ⊕ κ → Bool)) :=
  classes.map fun entry => (entry.1, Sum.elim (fun _ => false) entry.2)

open Classical in
/-- State restoration of an interaction whose decision reads no world, for two relations and
an extractor. A player gives a claim, heard values, an output and a witness of it, and has
won where the decision accepts the replayed transcript with the output, the witness is in
the relation with the output, and the extractor gives no witness of the claim along the
path. -/
noncomputable def Interaction.stateRestoration [∀ type, SampleableType (Coin type)]
    [DecidableEq Claim] [DecidableEq Message] {Output Witness OutputWitness : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (drawing : Drawing CoinType Coin)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path Message CoinType Coin → Output → OutputWitness → Option Witness) :
    Game :=
  Demonstrandum.stateRestoration drawing interaction.hearing unifSpec ownDraws () []
    fun _ claim path transcript (answer : Output × OutputWitness) =>
      pure (decide (interaction.accepts claim transcript answer.1 ∧
        relationOut answer.1 answer.2 ∧
        ¬ ∃ witness, extract claim path answer.1 answer.2 = some witness ∧
          relationIn claim witness))

end

end Demonstrandum
