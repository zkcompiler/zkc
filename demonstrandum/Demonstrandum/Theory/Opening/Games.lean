module

public import Demonstrandum.Theory.Opening.Core
public import Demonstrandum.Theory.Commitment
public import Demonstrandum.Theory.Interaction.Positional

/-!
# Games of a decision that asks for openings

The provider game of rules (`Rules.game`) refers to no protocol, no line and no coin type. Its
player has three services (`Services`): its own draws, the primitive, and the declaration of
commitments, under the world that logs the primitive and takes note of each commitment declared
at the log so far (`CommitmentPackage.extractionWorld`, of `Demonstrandum.Theory.Commitment`);
the classes of the game count the declarations and the given classes of the primitive
(`gameClasses`). The player gives a list of occurrences. At the referee (`Rules.referee`) a list
longer than the count or whose cost is over the work loses. Otherwise the referee takes note of
the commitments of the list (`roots`) at the log at the end, so that a commitment first given in
the list is noted before the check, runs the check under the world, and the player wins where
the occurrences that the report accepts (`Report.accepted`, of `Core`) break the rules
(`Rules.Broken`). After a failed check the occurrences verified on their own are still accepted,
so under checks apart (`checkEach`, of `Core`) an invalid occurrence does not hide a verified
one.

The rules are broken in one of two ways. An accepted occurrence at a label whose commitments are
extracted has a reply other than what the payload extracted at the log at which its commitment
was first seen reads at its position. Or a commitment at a label whose commitments bind only has
an accepted occurrence, and no payload explains it: at every payload some accepted occurrence at
the commitment has a reply other than what that payload reads. Both are about one commitment,
whatever names it was heard under.

The game of the compiled interaction (`Rules.committed`) is the state restoration game of its
hearing, with the player's own draws and the primitive, at the verdict that the check of the
transcript's occurrences passes at a claim that is not valid (`Rules.verdict`). The decision of
the compiled interaction accepts only where the check passes. The non-interactive game over a
line of wire messages (`Rules.overWire`) has the same verdict, and a positional reading of the
wire as the compiled hearing routes it to the game of the compiled interaction
(`Rules.wireRoute`, by `PositionalReading.lineRoute` of
`Demonstrandum.Theory.Interaction.Positional`). A certificate of a game (`Certificate`) is a
route of it to a list of problems, none where the game is bounded. A transfer of a source game
to an ideal game and a provider game, evidence at the ideal game and a certificate of the
provider game give a route of the source to the targets of the evidence and the problems of the
certificate (`deploy`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable [DecidableEq Label] [∀ l, DecidableEq (Com l)]
  (P : Rules prim Com Payload Position Reply Evidence)

/-- The extraction and binding alternatives are both about the same commitment,
even if it occurred under several names. The binding alternative needs an answer. -/
def Rules.Broken (seen : Seen prim Label Com)
    (accepted : List (Assertion Com Position Reply Evidence)) : Prop :=
  (∃ l root pos value proof, (⟨l, root, pos, value, proof⟩ :
      Assertion Com Position Reply Evidence) ∈ accepted ∧
    ∃ extract, P.holding l = .extracts extract ∧
      value ≠ P.read l (extract root (seen.logOf ⟨l, root⟩)) pos) ∨
  ∃ l root, P.holding l = .binds ∧
    (∃ pos value proof, (⟨l, root, pos, value, proof⟩ :
      Assertion Com Position Reply Evidence) ∈ accepted) ∧
    ∀ payload, ∃ pos value proof, (⟨l, root, pos, value, proof⟩ :
      Assertion Com Position Reply Evidence) ∈ accepted ∧ value ≠ P.read l payload pos

/-- The commitments of a list of occurrences, each with its label, in order. -/
def roots (items : List (Assertion Com Position Reply Evidence)) : Handles Label Com :=
  items.map fun a => ⟨a.1, a.2.1⟩

/-- A player may ask for random draws, consult the primitive and declare commitments. -/
abbrev Services (prim : OracleSpec.{0, 0} ι) (Com : Label → Type) :=
  unifSpec + (prim + CommitmentPackage.Declares Label Com)

/-- The classes of the provider game: the declarations of commitments, and the given classes
of the primitive; no class counts a draw. -/
def gameClasses (Com : Label → Type) (classes : List (Key × (ι → Bool))) :
    List (Key × (ℕ ⊕ (ι ⊕ (l : Label) × Com l) → Bool)) :=
  (CommitmentPackage.declared, fun
    | .inr (.inr _) => true
    | _ => false) ::
  classes.map fun entry => (entry.1, fun
    | .inr (.inl q) => entry.2 q
    | _ => false)

open Classical in
/-- The referee of the provider game: within the count and the work, the commitments of the list
are noted at the log at the end, the check runs under the world, and the player wins where the
occurrences that the report accepts break the rules. -/
noncomputable def Rules.referee (tariff : Label → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp))
    (state : CommitmentPackage.Trace τ prim Label Com)
    (items : List (Assertion Com Position Reply Evidence)) : ProbComp Bool :=
  if items.length ≤ count ∧ cost tariff items ≤ work then
    let seen := state.2.2.note state.2.1 (roots items)
    (fun report => decide (P.Broken seen (Report.accepted items report))) <$>
      (simulateQ world (P.check items)).run' state.1
  else pure false

/-- A player wins if any verified claim disagrees with extraction at declaration,
or if no payload explains a binding commitment. Invalid claims in the same
submission do not hide verified ones under separate checks. -/
noncomputable def Rules.game (tariff : Label → Nat) (count work : Nat)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (ι → Bool))) : Game where
  Index := _
  oracles := Services prim Com
  Input := Unit
  Output := List (Assertion Com Position Reply Evidence)
  classes := gameClasses Com classes
  advantage player :=
    Pr{let won ← (simulateQ (CommitmentPackage.extractionWorld world) (player ())).run
        (start, [], []) >>= fun played =>
      P.referee tariff count work world played.2 played.1}[won = true]

variable [DecidableEq Plain] [DecidableEq Claim] [∀ l, DecidableEq (Payload l)]
  [∀ t, SampleableType (Coin t)]
  (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
  (drawing : Drawing CoinType Coin) (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
  (classes : List (Key × (ι → Bool))) (valid : Claim → Prop)

open Classical in
/-- The verdict of the game of the compiled interaction: the check of the transcript's
occurrences passes, under the world, at a claim that is not valid. -/
noncomputable def Rules.verdict {Message : Type} (world : QueryImpl prim (StateT τ ProbComp))
    (valid : Claim → Prop) :
    τ → Claim → Path Message CoinType Coin →
      Transcript Com Position Reply Evidence View Output → Unit → StateT τ ProbComp Bool :=
  fun _ claim _ t _ => do
    let result ← simulateQ world (P.check t.2.2)
    pure (decide (result.passed = true ∧ ¬ valid claim))

/-- The game of the compiled interaction: the state restoration game of its hearing, with the
player's own draws and the primitive, at the verdict `Rules.verdict`. -/
noncomputable def Rules.committed : Game :=
  stateRestoration drawing (P.compile format names).hearing (unifSpec + prim)
    (drawsAnd world) start (beside classes) (P.verdict world valid)

/-- The non-interactive game of a hearing of wire messages over a line, at the verdict
`Rules.verdict`. -/
noncomputable def Rules.overWire {Wire Bytes : Type} [DecidableEq Bytes]
    (wire : Claim → Hearing Wire CoinType Coin (Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire Bytes) : Game :=
  nonInteractive line drawing wire (unifSpec + prim) (drawsAnd world) start
    (beside classes) (P.verdict world valid)

/-- The route from the non-interactive game over a line to the game of the compiled interaction,
by a positional reading of the wire as the compiled hearing. -/
noncomputable def Rules.wireRoute {Wire Bytes : Type} [DecidableEq Wire] [DecidableEq Bytes]
    (wire : Claim → Hearing Wire CoinType Coin (Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire Bytes)
    (reading : PositionalReading wire (P.compile format names).hearing) :
    Route (P.overWire drawing world start classes valid wire line)
      [P.committed format names drawing world start classes valid] :=
  reading.lineRoute line drawing prim world start classes (P.verdict world valid)
    (fun _ _ _ _ _ => rfl) (fun _ state => state) (fun _ state => state) reading.notes_none

/-- One route for the provider, with no targets when the game is bounded. -/
structure Certificate (game : Game) where
  problems : List Game
  route : Route game problems

/-- A transfer of a source game to an ideal game and a provider game, with evidence at the ideal
game and a certificate of the provider game: a route of the source to the targets of the
evidence and the problems of the certificate. -/
noncomputable def deploy {source ideal provider : Game} {targets : List Game}
    (transfer : Route source [ideal, provider])
    (evidence : Route ideal targets) (certificate : Certificate provider) :
    Route source (targets ++ certificate.problems) :=
  (transfer.substituteSecond certificate.route).substitute evidence

end

end Demonstrandum.Opening
