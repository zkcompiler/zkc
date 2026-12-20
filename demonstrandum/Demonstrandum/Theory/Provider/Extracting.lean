module

public import Demonstrandum.Theory.Provider.Extracting.Accepted
public import Demonstrandum.Theory.Provider.Extracting.Broken

/-!
# The transfer of a provider all of whose labels extract

A provider all of whose labels extract has the transfer of the provider of a package: a route
from its committed game to its ideal game and its game at one opening
(`Provider.extractingRoute`), and from its non-interactive game by the route of the line
(`Provider.extractingTransfer`). The context of the provider's game is the claim and the
values heard before the end of the interaction, and the two players are the ones built for it
(`Provider.extractingIdeal`, `Provider.extractingGame`).

The transfer needs four things. Every label extracts. The tables of the check answer a name
only where it holds a commitment of the label asked (`Provider.AnswersWithin`): the compiled
decision asks the table at names, and a table that answered elsewhere would let it accept where
the ideal decision refuses, at no commitment that the provider's game reads. The compiled
interaction hears at most `messages` values. The opening phase hears before it draws a coin
(`Hearing.HearsFirst`): the coins of one block share the seed of one cell, so coins drawn at the
start of the opening phase share the seed of the last coins of the interaction, and the
provider's game draws them from a cell of its own; with a coin first there is no carrying. The
provider of a package opens by hearing one value, and the hash provider of the tests by hearing
the vectors.

The bound of the route (`Provider.extracting_committed_le`) is read after one play of the
given player in the world of a package's committed game: there the committed referee says yes
no more often than the ideal decision at the extracted payloads accepts a claim that is not
valid and the check's table breaks the provider, together (`Provider.referee_le_of_extracts`),
and these two are bounded by the two built players (`Provider.extracting_referees_le`): the
first by the built player of the ideal game (`Provider.extracting_accepted_le`), with no need
of the hearing first, and the second by the built player of the provider's game
(`Provider.extracting_broken_le`).

The provider of a package is such a provider: every label extracts by the package's extractor,
its table is the package's read through the handles, which answers within them, and its opening
phase hears one value. Its route and its transfer (`Provider.packageRoute`,
`Provider.packageTransfer`) are these, at it.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Route

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type} {Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]

open Classical in
/-- **The two built players win as often as the two referees of one noted play.** After one
play of the given player in the world of a package's committed game, the probability that the
replay of the heard values reaches a transcript of the interaction, and an opening after it, at
which the ideal decision, at the commitments each beside the payload extracted from the log at
which the play saw it, accepts a claim that is not valid, and the probability that the table
of the check breaks the provider at the commitments of the transcript, are together at most
the ideal game's advantage of the built player of the ideal game and the provider's game's
advantage of the built player of the provider's game, at one opening
(`Provider.extracting_accepted_le`, `Provider.extracting_broken_le`). -/
theorem Provider.extracting_referees_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
        (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
      fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run' played.2.2 >>=
        fun opened => opened.elim (pure false) fun found =>
          pure (decide ((names.acceptance.ideal Com P.read).accepts played.1.1
            (found.1.1, found.1.2.map fun entry =>
              (⟨entry.1, (entry.2, extract entry.1 entry.2
                ((played.2.1.2.2.note played.2.1.2.1
                  (Heard.handles (played.1.2.1.take messages))).logOf entry))⟩ :
                (label : Label) × Salted Com Payload label)) () ∧
            ¬ valid played.1.1))}[outcome = true] +
      Pr{let outcome ← (simulateQ (tableWorld (drawsAnd (CommitmentPackage.logged world))
          (CommitmentPackage.notes messages)) (player ())).run ((start, [], []), ∅) >>=
        fun played => (P.replayOpened most names drawing played.1.1 played.1.2.1).run'
          played.2.2 >>= fun opened => opened.elim (pure false) fun found =>
            P.brokenVerdict messages world played.2.1 found.1.2 found.2}[outcome = true] ≤
      (P.ideal names drawing valid).advantage
          (Provider.extractingIdeal extract names P.read drawing messages world start player) +
        (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes).advantage (Provider.extractingGame names drawing messages player) :=
  add_le_add
    (P.extracting_accepted_le extract names most messages atMost drawing world start
      valid player)
    (P.extracting_broken_le names most messages atMost hearsFirst drawing world start classes
      player)

/-- **The bound of the transfer of a provider all of whose labels extract**, and whose tables
answer within the handles. The committed game's advantage is at most the ideal game's
advantage of the built player of the ideal game and the provider's game's advantage of the
built player of the provider's game, at one opening. After one play of the given player in the
world of a package's committed game, the committed referee says yes no more often than the
ideal decision at the extracted payloads accepts a claim that is not valid and the check's
table breaks the provider, together (`Provider.referee_le_of_extracts`); these two are bounded
by the two built players (`Provider.extracting_referees_le`). -/
theorem Provider.extracting_committed_le
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (inHandles : P.AnswersWithin)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)
    (player : Unit → OracleComp ((unifSpec + prim) + Cells Claim (Heard Plain Label Com)
      drawing.Seed) (Claim × List (Heard Plain Label Com) × Unit)) :
    (P.committed most names drawing world start classes valid).advantage player ≤
      (P.ideal names drawing valid).advantage
          (Provider.extractingIdeal extract names P.read drawing messages world start player) +
        (P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes).advantage (Provider.extractingGame names drawing messages player) := by
  rw [P.committed_advantage_noted most names drawing messages world start classes valid player]
  refine le_trans ?_ (P.extracting_referees_le extract names most messages atMost hearsFirst
    drawing world start classes valid player)
  refine prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _ fun played _ => ?_
  exact P.referee_le_of_extracts extract extracts inHandles most names messages atMost hearsFirst
    drawing world valid played.1.1 played.1.2.1 played.2.1 played.2.2

/-- **The route of a provider all of whose labels extract**, and whose tables answer within the
handles. From the committed game to the
ideal game, by the built player of the ideal game, and to the provider's game at one opening,
by the built player of the provider's game. The bound is the sum of the two advantages. -/
noncomputable def Provider.extractingRoute
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (inHandles : P.AnswersWithin)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.committed most names drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] where
  constructions :=
    (⟨fun player => Provider.extractingIdeal extract names P.read drawing messages world start
        player, extractingIdealCounts messages, fun budget player held =>
          Provider.extractingIdeal_within P extract names most messages drawing world start
            classes valid budget player held⟩,
      ⟨fun player => Provider.extractingGame names drawing messages player,
        CommitmentPackage.extractionCounts messages, fun budget player held =>
          Provider.extractingGame_within P names most messages drawing world start classes valid
            budget player held⟩,
      ())
  error := fun _ advantages => advantages.sum
  monotone := fun _ _ _ related => List.Forall₂.sum_le_sum related
  bound := fun _ player _ => by
    refine (Provider.extracting_committed_le P extract extracts inHandles names most messages atMost
      hearsFirst drawing world start classes valid player).trans_eq ?_
    simp only [Constructions.advantages, List.sum_cons, List.sum_nil, add_zero]

/-- **The transfer of a provider all of whose labels extract**, and whose tables answer within
the handles. From its non-interactive game
to its ideal game and its game at one opening: the route of the line, and then the route of
the committed game. -/
noncomputable def Provider.extractingTransfer {Bytes : Type} [DecidableEq Bytes]
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (extract : (label : Label) → Com label → QueryLog prim → Payload label)
    (extracts : ∀ label, P.holding label = .extracts (extract label))
    (inHandles : P.AnswersWithin)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, ((P.compile most names).hearing claim).heardAtMost messages)
    (hearsFirst : ∀ handles, (P.opening handles most).HearsFirst)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route (P.nonInteractive most names line drawing world start classes valid)
      [P.ideal names drawing valid,
        P.game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  (P.lineRoute most names line drawing world start classes valid).substitute
    (P.extractingRoute extract extracts inHandles names most messages atMost hearsFirst drawing
      world start classes valid)

end Route

section Package

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label CoinType : Type}
  {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Opening Claim View Output : Type}
  [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim] [∀ label, DecidableEq (Com label)]
  [∀ label, DecidableEq (Payload label)] [∀ type, SampleableType (Coin type)]
  (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
  (read : (label : Label) → Payload label → Position label → Reply label)
  (Kept : Label → Type)
  (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
  (opens : List ((label : Label) × Com label × Payload label × Kept label) →
    List ((label : Label) × Nat × Position label) → Plain)

/-- **The route of the provider of a package.** From its committed game to its ideal game and
its game at one opening, with the context the claim and the values heard before the opening:
the route of a provider all of whose labels extract (`Provider.extractingRoute`), at the
package's extractor. Its opening phase hears one value, so it hears first. -/
noncomputable def Provider.packageRoute
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, (((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read
      Kept commit opens).compile most names).hearing claim).heardAtMost messages)
    (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).committed most names drawing world start classes valid)
      [(Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).ideal names drawing valid,
        (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  Provider.extractingRoute _ package.extract (fun _ => rfl)
    (Provider.ofPackage_answersWithin package read Kept commit opens) names most messages atMost
    (fun _ => True.intro) drawing world start classes valid

/-- **The transfer of the provider of a package.** From its non-interactive game to its ideal
game and its game at one opening: the route of the line, and then the route of the provider of
the package. -/
noncomputable def Provider.packageTransfer {Bytes : Type} [DecidableEq Bytes]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (most : Label → Nat) (messages : Nat)
    (atMost : ∀ claim, (((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read
      Kept commit opens).compile most names).hearing claim).heardAtMost messages)
    (line : Line Claim (Heard Plain Label Com) Bytes) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) (valid : Claim → Prop) :
    Route ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).nonInteractive most names line drawing world start classes valid)
      [(Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).ideal names drawing valid,
        (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
          opens).game (Claim × List (Heard Plain Label Com)) most messages 1 drawing world start
          classes] :=
  ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
      opens).lineRoute most names line drawing world start classes valid).substitute
    (Provider.packageRoute package read Kept commit opens names most messages atMost drawing world
      start classes valid)

end Package

end

end Demonstrandum
