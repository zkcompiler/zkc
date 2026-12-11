module

public import Demonstrandum.Theory.Commitment
public import Demonstrandum.Theory.Line.Route
import Demonstrandum.Theory.Commitment.Referee

/-!
# The commitment route

A player of the committed game wins no more often than the player built from it wins the
ideal game, and the player built from it wins the game of the package, together. The two
built players ask what the counts say. Where the table of the opening answers every position
as the payload noted for its commitment does, the compiled decision and the ideal decision
are one run on one path, and the two verdicts agree; where it does not, the built player of
the game of the package has won. Every path of the interaction hears at most the number of
values of a key that the committed game takes note of.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {ι τ : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output Witness OutputWitness : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

public section

/-- The law of the commitment route: the two built players keep to their counts, and the
advantage in the committed game is at most the sum of theirs. -/
theorem CommitmentPackage.committed_le
    (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) :
    let committed :=
      package.committed names drawing messages world start classes relationIn relationOut extract
    let ideal := package.ideal names drawing read relationIn relationOut extract
    let extraction := package.extraction messages read world start classes
    (∀ budget player, committed.within budget player →
      ideal.within budget (package.toIdeal messages world start player)) ∧
    (∀ budget player, committed.within budget player →
      extraction.within (CommitmentPackage.extractionCounts messages budget)
        (CommitmentPackage.toExtraction messages player)) ∧
    ∀ budget player, committed.within budget player →
      committed.advantage player ≤
        ideal.advantage (package.toIdeal messages world start player) +
          extraction.advantage (CommitmentPackage.toExtraction messages player) := by
  refine ⟨fun budget player held => package.toIdeal_within names drawing messages read world
      start classes relationIn relationOut extract budget player held,
    fun budget player held => package.toExtraction_within names drawing messages read world
      start classes relationIn relationOut extract budget player held,
    fun budget player _ => ?_⟩
  rw [package.ideal_advantage_toIdeal names drawing messages read world start relationIn
      relationOut extract player,
    package.extraction_advantage_toExtraction messages read world start classes player]
  refine le_of_eq_of_le (stateRestoration_advantage drawing (package.compile names).hearing
    (unifSpec + hash) (drawsAnd (CommitmentPackage.logged world)) (start, [], []) (beside classes)
    (package.verdict names messages world relationIn relationOut extract) (CommitmentPackage.notes
        messages)
    player) ?_
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun played member => ?_
  exact package.referee_le names messages world relationIn relationOut extract drawing atMost read
    played.1.1 played.1.2.1 played.1.2.2 played.2.1 played.2.2
    (simulateQ_run_preserves_inv_of_query _ (cellsSeen messages)
      (fun asked state held => cellsSeen_query messages world asked state held) (player ())
      ((start, [], []), ∅) (cellsSeen_empty messages _) played member)

end

@[expose] public section

/-- The commitment route: from the committed game to the ideal game and the game of the
package, with the sum of the two advantages as its bound. -/
noncomputable def CommitmentPackage.route
    (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) :
    Route
      (package.committed names drawing messages world start classes relationIn relationOut extract)
      [package.ideal names drawing read relationIn relationOut extract,
        package.extraction messages read world start classes] :=
  have law := package.committed_le names drawing messages atMost read world start classes
    relationIn relationOut extract
  { constructions :=
      (⟨package.toIdeal messages world start, fun budget => budget, law.1⟩,
        ⟨CommitmentPackage.toExtraction messages, CommitmentPackage.extractionCounts messages,
            law.2.1⟩, ())
    error := fun _ advantages => advantages.sum
    monotone := fun _ _ _ related => List.Forall₂.sum_le_sum related
    bound := fun budget player held => by
      simpa [Constructions.advantages] using law.2.2 budget player held }

/-- The route of a package from the non-interactive game: the route of the line and then
the commitment route. -/
noncomputable def CommitmentPackage.directRoute {Bytes : Type} [DecidableEq Bytes]
    (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) Bytes)
    (drawing : Drawing CoinType Coin) (messages : Nat)
    (atMost : ∀ claim, ((package.compile names).hearing claim).heardAtMost messages)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (world : QueryImpl hash (StateT τ ProbComp)) (start : τ) (classes : List (Key × (ι → Bool)))
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (extract : Claim → Path (Heard Plain Label (Salted Com Payload)) CoinType Coin → Output →
      OutputWitness → Option Witness) :
    Route
      (package.nonInteractive names line drawing messages world start classes relationIn
        relationOut extract)
      [package.ideal names drawing read relationIn relationOut extract,
        package.extraction messages read world start classes] :=
  (line.route drawing (package.compile names).hearing hash (CommitmentPackage.logged world)
    (start, [], []) classes
    (package.verdict names messages world relationIn relationOut extract)
    (CommitmentPackage.notes messages)).substitute
    (package.route names drawing messages atMost read world start classes relationIn relationOut
      extract)

end

end Demonstrandum
