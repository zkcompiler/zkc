module

public import Demonstrandum.Theory.Line.Verifier
public import Demonstrandum.Theory.Oracle.Salt
public import Demonstrandum.Theory.StateRestoration.Bound
public import Demonstrandum.Theory.StateRestoration.TableRuns

/-!
# The ideal game of an interaction at names

The ideal game of an interaction at names (`NamedInteraction.idealGame`) is state restoration of its
ideal interaction at payloads salted with commitments. The interaction may have any output: the game
reads only whether its decision accepts (`NamedInteraction.acceptance`). The advantage in it is the
chance of the player's experiment (`NamedInteraction.idealGame_advantage`).

The author's evidence of soundness is a route from the ideal game, of any form. A round-by-round
record of the ideal interaction at payloads with no salt, of the interaction that says only whether
it accepts (at an interaction with no output it is the interaction itself,
`NamedInteraction.acceptance_unit`), gives one with no target (`RoundByRound.idealRoute`): the
record holds at every salt, and the bound of state restoration of the theory bounds the ideal game.
It is the standard constructor of the evidence, not the only one: a protocol with no coin has no
record (see `RoundByRound.coinless_perfect`), and its evidence is a route to a problem.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The game -/

section Game

open Classical

variable {CoinType : Type} {Coin : CoinType → Type} {Plain Label : Type}
  {Position Reply Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

/-- The ideal game of an interaction at names, for soundness: state restoration of its ideal
interaction at payloads salted with commitments. A player wins where the decision accepts a
claim that is not valid; the game reads whether the decision accepts, not its output
(`NamedInteraction.acceptance`). -/
noncomputable def NamedInteraction.idealGame
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (Com : Label → Type) [∀ label, DecidableEq (Com label)]
    (read : (label : Label) → Payload label → Position label → Reply label)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop) : Game :=
  (names.acceptance.ideal Com read).stateRestoration drawing
    (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True) fun _ _ _ _ => some ()

end Game

/-! ## The advantage in the ideal game -/

section Advantage

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ type, SampleableType (Coin type)] {Com Payload : Label → Type}
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]

/-- The advantage in the ideal game of an interaction at names is the chance that the
experiment of the player gives true against the random oracle. -/
theorem NamedInteraction.idealGame_advantage
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (drawing : Drawing CoinType Coin) (valid : Claim → Prop)
    (player : (names.idealGame Com read drawing valid).Player) :
    (names.idealGame Com read drawing valid).advantage player =
      Pr{let run ← randomOracleLoggedRun (restorationExperiment drawing
        (names.acceptance.ideal Com read).hearing
        ((names.acceptance.ideal Com read).wins (fun claim (_ : Unit) => valid claim)
          (fun _ (_ : Unit) => True) fun _ _ _ _ => some ()) player)}[run.1.1 = true] :=
  Interaction.stateRestoration_advantage _ _ _ _ _ player

end Advantage

/-! ## The evidence of a round-by-round record -/

variable {CoinType : Type} {Coin : CoinType → Type}

/-- The extractor of the unit backward maps at other heard values gives the unit. -/
theorem Backward.unit_comap_extract {Message Other Claim : Type} (change : Other → Message) :
    ((Backward.unit Message CoinType Coin Claim).comap change).extract =
      fun _ _ _ _ => some () := by
  funext claim path output witness
  simp only [Backward.extract, Backward.along_comap, List.map_nil, Backward.unit_along]
  rfl

section Evidence

variable {Plain Label : Type} {Position Reply Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq CoinType] [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

/-- **A round-by-round record is evidence of soundness.** A record of the ideal interaction at
payloads with no salt, of the interaction that says only whether it accepts, with an error of
each block at most `largest` and at most `blocks` blocks on a path, gives a route from the
ideal game at any commitments with no target: no player that asks a number of cells wins with more
than that number and the blocks of a path, times the ratio of the drawing and the largest error. -/
noncomputable def RoundByRound.idealRoute
    {names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output}
    {read : (label : Label) → Payload label → Position label → Reply label}
    {valid : Claim → Prop}
    {error : Claim → Path (Heard Plain Label (Salted (fun _ => Unit) Payload)) CoinType Coin →
      ENNReal}
    (sound : RoundByRound (names.acceptance.ideal (fun _ => Unit) read)
      (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit _ CoinType Coin Claim) error)
    (Com : Label → Type) [∀ label, DecidableEq (Com label)] (drawing : Drawing CoinType Coin)
    (blocks : Nat) (atMost : ∀ claim, ((names.ideal Com read).hearing claim).blocksAtMost blocks)
    (largest : ENNReal) (below : ∀ claim path, error claim path ≤ largest) :
    Route (names.idealGame Com read drawing valid) [] :=
  Route.ofBounded
    (error := fun budget => ((budget cells + blocks : Nat) : ENNReal) * (drawing.ratio * largest))
    (by
      have bounded := (sound.salted Com).stateRestoration drawing blocks atMost largest
        fun claim _ => below claim _
      rwa [Backward.unit_comap_extract] at bounded)

end Evidence

end

end Demonstrandum
