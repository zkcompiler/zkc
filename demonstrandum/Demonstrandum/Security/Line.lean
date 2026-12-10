module

public import Demonstrandum.Security.Spec.Line

/-!
# The route of a line

A player of the non-interactive game of a line wins no more often than the player built
from it wins state restoration, and the built player asks no more cells than the given one
asks strings. The table of strings at the lines of keys is the table of cells, since two
keys have two lines; a string that is no line is never asked by the referee.

The built player answers a string that is no line from a table of its own, which it fills by
draws of its own. So the law is of games whose other oracles are a world beside a player's
own draws, with classes that count no draw: a world that answers a draw otherwise, or takes
note of one, tells the built player from the given one, and a class that counts draws counts
the built player's.

SKELETON: the statement is real; its proof is a hole.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript Bytes : Type}
  [∀ type, SampleableType (Coin type)] [DecidableEq Bytes] [DecidableEq Claim]
  [DecidableEq Message] {κ σ Answer : Type}

public section

set_option warn.sorry false in
/-- The law of the route of a line: the built player keeps to the budget of the given one,
and the advantage in the non-interactive game is at most its advantage in state restoration.

HOLE(security.line): the proof. -/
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
      direct.advantage player ≤ restored.advantage (line.toStateRestoration player) :=
  sorry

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
