module

import Demonstrandum.Source.Round
import Demonstrandum.Source.Round.Steps
import Demonstrandum.Source.Round.Winning
import DemonstrandumTests.Support.ValueReader
import Mathlib.Tactic.FinCases
import Quod.Description.Linked
import Quod.Description.Check
import QuodTests.Support.KernelRfl

/-!
# Controls of the class of rounds

Each description here is typed, and its public verifier only hears and draws, so it is in the
class of today's exports. The kernel decides that it is not in the class of rounds, and the step
that keeps it out is the one named.

- **A loop that says a value** (`loopSays`): its rounds hear a value, so the loop is no row of
  challenges.
- **A loop that carries a public value** (`loopCarries`): everyone holds a value through its
  rounds.
- **A loop with no challenge** (`loopIdles`): a row draws a challenge, for a block with no
  challenge is none.
- **A decision that asks for a kind that is not on its wire** (`asksOutside`): its steps are those
  of a round, and its decision may ask a kind that no step commits to.

The same controls at descriptions that the schemes and the units have, a loop that calls a round and
a loop whose rounds commit to a message, are in `QuodSchemesTests.RepeatedRound.RoundClass`.

One description is in the class and marks what the class does not decide (`asksClaim`). It
commits to a message of a kind, its claim is a handle of that kind, and its check asks the
claim's handle. So its decision asks a kind of its wire, as the class says, and at a claim whose
handle is not among the messages that stand behind the run it asks what has no answer. That a
decision asks nothing without an answer is therefore said at a claim, and it is a premise of what
a caller asks of a round of the class (`Demonstrandum.Source.Round.callableAt_of_round`). Without
it the theorem fails: at such a claim this description has not what a caller asks
(`asksClaim_not_callable`). At a claim that is the handle of the message that the run commits to,
with the rest the same, it has (`asksClaim_callable`).

Last are the controls of the count of blocks along a path (`Demonstrandum.Hearing.blocks_along`),
whose instances are the controls of the repeated round's bound of blocks
(`QuodSchemesTests.RepeatedRound.Loop`).
-/

namespace DemonstrandumTests.Source.Round.Controls

open Demonstrandum Demonstrandum.Source Quod.Datum
open DemonstrandumTests.ValueReader

/-! ## The descriptions -/

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The first natural: the number of rounds of a loop. -/
abbrev count : Size := .parameter 0

/-- A position below four. -/
def position : Ty := .bounded (.literal 4)

/-- **A kind**: a vector of four naturals, read one natural at a position. -/
def entries : KindDecl where
  key := key% "entries"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal 4)
  index := position
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 4], [.nat]⟩

/-- The vocabulary: the kind. -/
def vocabulary : Vocabulary := ⟨[], [], [], [entries]⟩

/-- A handle of the kind. -/
def handle : Ty := .handle entries.key [] []

/-- A prover that says, whose witness is a natural. -/
def sayer : Role := ⟨false, .nat, unit, ⟨[], []⟩, [.fixed Core.send.key], []⟩

/-- A prover that commits, whose witness is a vector. -/
def committer : Role :=
  ⟨false, .sequence .nat (.literal 4), unit, ⟨[], []⟩, [.fixed (.ofKind entries.key .send)], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- A description of these roles with no slot, at one natural. -/
def described (first : Role) (claim transcript : Ty) (decision : Interface) (body : Protocol) :
    Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := { naturals := 1, roles := [first, verifier], claim := claim, output := unit,
                 transcript := transcript, decisionInterface := decision }
  body := body

/-- A description with nothing linked. -/
def linked (description : Description) : ResolvedDescription :=
  .mk description 0 [] [] [] [] []

/-- **A loop that says a value**: the prover says its natural in each round. -/
def loopSays : Description :=
  described sayer unit (.tuple [.sequence (.tuple [.nat]) count]) ⟨[], []⟩ (.mk [
    .loop count [] [] (.mk [.send 0 .nat 1] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- **A loop that carries a public value**: a natural that everyone holds goes through the rounds,
each of which draws a position. -/
def loopCarries : Description :=
  described sayer unit (.tuple [.sequence (.tuple [position]) count]) ⟨[], []⟩ (.mk [
    .shared (.compute .nat (.natural (.literal 0))),
    .loop count [⟨.everyone, .nat, 0⟩] [] (.mk [.coin 1 position] [1]),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- **A loop with no challenge**: its rounds do nothing. -/
def loopIdles : Description :=
  described sayer unit (.tuple [.sequence (.tuple []) count]) ⟨[], []⟩ (.mk [
    .loop count [] [] (.mk [] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- **A decision that asks for a kind that is not on its wire**: the verifier draws a position, and
the decision may ask the kind, which no step commits to. -/
def asksOutside : Description :=
  described sayer unit (.tuple [position]) ⟨[.ofKind entries.key .query], []⟩ (.mk [
    .coin 1 position,
    .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- A check that asks a handle at a position. -/
def asked : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, position], .bool, ⟨[.ofKind entries.key .query], []⟩⟩
  body := .mk [.op .nat (.ofKind entries.key .query) ⟨[], []⟩ [1, 0],
    .compute .bool (.boolean true)] 0

/-- **A description whose check asks the claim's handle**: the claim is a handle of the kind, the
prover commits to a message of the kind, the verifier draws a position, and the told check asks
the claim's handle there. -/
def asksClaim : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [asked.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [committer, verifier], claim := handle, output := unit,
                 transcript := .tuple [handle, position],
                 decisionInterface := ⟨[.ofKind entries.key .query], []⟩ }
  body := .mk [
    .sendOracle 0 entries.key ⟨[], []⟩ 1,
    .coin 1 position,
    .tell 0 [] [4, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- It linked with its check. -/
def asksClaimLinked : ResolvedDescription :=
  .mk asksClaim 0 [] [] [(.mk asked 0 [] [] [] [], [])] [] []

/-! ## Each is of today's exports -/

example : Supported vocabulary (linked loopSays) := by decide +kernel
example : Supported vocabulary (linked loopCarries) := by decide +kernel
example : Supported vocabulary (linked loopIdles) := by decide +kernel
example : Supported vocabulary (linked asksOutside) := by decide +kernel
example : Supported vocabulary asksClaimLinked := by decide +kernel

/-! ## None is a round, but the last -/

/-- A loop that says a value is no row of challenges: -/
example : Round.isRound (linked loopSays) = false := by decide +kernel

/-- its rounds hear. -/
example : (Round.publicView (linked loopSays)).body.steps =
    [.loop count [] [] (.mk [.hear .nat] []), .shared (.compute unit (.tuple []))] := rfl

/-- A loop that carries a public value is no row of challenges: -/
example : Round.isRound (linked loopCarries) = false := by decide +kernel

/-- everyone holds the natural through its rounds, which draw. -/
example : (Round.publicView (linked loopCarries)).body.steps =
    [.shared (.compute .nat (.natural (.literal 0))),
      .loop count [(.nat, 0)] [] (.mk [.given position] [1]),
      .shared (.compute unit (.tuple []))] := rfl

/-- A loop with no challenge is no row of challenges. -/
example : Round.isRound (linked loopIdles) = false := by decide +kernel

/-- A decision that asks for a kind that is not on its wire is not that of a round: -/
example : Round.isRound (linked asksOutside) = false := by decide +kernel

/-- its steps are those of a round, and no step commits to the kind. -/
example : (Round.publicView (linked asksOutside)).body.steps.all Round.isStep = true ∧
    Round.commits (Round.publicView (linked asksOutside)).body.steps entries.key = false := by
  decide +kernel

/-- **A description whose check asks the claim's handle is in the class**: the kind that its
decision asks is on its wire, and the handle that it asks is not. -/
example : Round.isRound asksClaimLinked = true := by decide +kernel

/-- What everyone sees of it: the commitment, the position, and the told check of the claim and the
position. The handle of the commitment is not among what the check reads. -/
example : (Round.publicView asksClaimLinked).body.steps =
    [.hearHandle entries.key ⟨[], []⟩, .given position, .check 0 [] [2, 0],
      .shared (.compute unit (.tuple []))] := rfl

/-! ## A claim whose handle is not kept -/

section

variable {I : Interpretation vocabulary}

/-- It is typed, and its public verifier only hears and draws. -/
def asksClaimExport : Exported vocabulary := ⟨asksClaimLinked, by decide +kernel⟩

/-- The label of the kind. -/
def entriesLabel : OracleLabel := ⟨entries.key, [], []⟩

/-- A position, as a coin. -/
def positionCoin : CoinTypeOf vocabulary := ⟨.bounded 4, by decide +kernel⟩

variable {Salt Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- **Control of `Round.callableAt_of_round`, that the decision asks nothing without an answer**:
at the payloads heard, before any message is committed, and at a claim that is the handle named
one, the description whose check asks the claim's handle has not what a caller asks. It is in the
class, and the payloads heard are a keeping of the run that a reader of the round has, so every
other premise holds. The run commits to one message, named zero, and ends, and there the decision
asks the handle named one, which has no answer. -/
theorem asksClaim_not_callable (committed : Salted Salt Payload entriesLabel) :
    ¬ asksClaimExport.CallableAt I (valueReader I)
      (payloadsHeard (Val I.carrier) Salt read) [] (.handle entries.key [] [] 1, []) := by
  intro callable
  have code : Round.Code I asksClaimExport [] := .of_round asksClaimExport rfl (by decide +kernel)
  have inStep := code.inStep rfl (Round.keeps_payloads (Salt := Salt) (valueReader_handles I)
    (valueReader_plain I) read) (claim := (.handle entries.key [] [] 1, [])) (before := []) rfl
  obtain ⟨packet, reached, _, _, _, _, judged, _⟩ := inStep.endAt
    [.heard (.oracle entriesLabel committed), .coin positionCoin (0 : Fin 4)]
    (later := (committed.2, (0 : Fin 4), ())) (by kernel_rfl)
  exact callable.settled _ _ reached ((congrArg OptionT.run judged).trans (by kernel_rfl))

/-- There is such a message: here a payload is what it answers at each position. -/
example : ¬ asksClaimExport.CallableAt I (valueReader I)
    (payloadsHeard (Val I.carrier) (fun _ => Unit)
      (fun label (payload : QueryPosition I label → AnswerOf I label) => payload))
    [] (.handle entries.key [] [] 1, []) :=
  asksClaim_not_callable _ ((), fun _ => (0 : Nat))

/-- At the handle of the message that the run commits to, named zero, the decision has an answer at
each position, and the output claim is the empty tuple. -/
theorem asksClaim_gives (values : Round.Values I Payload (Round.wire asksClaimLinked [])) :
    Round.outputAt I ((Round.Behind.payloads read).answers
        (Round.committed (Round.wire asksClaimLinked []) [] values))
      asksClaimLinked [] (.handle entries.key [] [] 0)
      (Round.fields (Round.Behind.payloads read).name (Round.wire asksClaimLinked []) [] values) =
        pure (.tuple []) := by
  obtain ⟨payload, place, ⟨⟩⟩ := values
  change Fin 4 at place
  fin_cases place <;> kernel_rfl

/-- **The same description, at the handle of the message that the run commits to**, before any
message is committed and with the payloads heard: it has what a caller asks. So the control above
fails for the answer that is missing and for nothing else. -/
theorem asksClaim_callable :
    asksClaimExport.CallableAt I (valueReader I)
      (payloadsHeard (Val I.carrier) Salt read) [] (.handle entries.key [] [] 0, []) :=
  Round.callableAt_of_round asksClaimExport rfl (by decide +kernel)
    (Round.keeps_payloads (Salt := Salt) (valueReader_handles I) (valueReader_plain I) read)
    (before := []) rfl fun values stops => Option.some_ne_none _
      ((congrArg OptionT.run (asksClaim_gives read values)).symm.trans stops)

end

/-! ## The blocks along a path -/

/-- A hearing that is done at once, over natural numbers as messages and as coins. -/
abbrev ended : Hearing Nat Unit (fun _ => Nat) Unit := .done ()

/-- **Control of `Hearing.blocks_along`, that the hearing stands at a coin after the path**: a
hearing that is done has no block, and the count along the path of no step is one. -/
example : ended.blocksAtMost 0 ∧ ended.advance [] = some ended ∧
    Path.blocksAlong (Message := Nat) (CoinType := Unit) (Coin := fun _ => Nat) false [] = 1 :=
  ⟨by simp [Hearing.blocksAtMost], rfl, rfl⟩

/-- **Control of `Hearing.blocks_along`, that the hearing follows the path**: a hearing that is
done follows no coin, and the count along a path of one coin is one. -/
example : ended.blocksAtMost 0 ∧ ended.advance [.coin () (0 : Nat)] = none ∧
    Path.blocksAlong (Message := Nat) (CoinType := Unit) (Coin := fun _ => Nat) false
      [.coin () (0 : Nat)] = 1 :=
  ⟨by simp [Hearing.blocksAtMost], rfl, rfl⟩

end DemonstrandumTests.Source.Round.Controls
