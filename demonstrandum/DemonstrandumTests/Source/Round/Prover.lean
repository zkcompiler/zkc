module

import Demonstrandum.Source.Round.Prover
import Quod.Description.Linked
import Quod.Description.Check

/-!
# Controls of the class of the prover of a round

The class of the prover of a round is two tests that the kernel decides. That the description is a
round is read off the view of no role (`Demonstrandum.Source.Round.isRound`, and
`Demonstrandum.Source.Round.isPlain` where it commits to nothing and has no row), which has no step
of a role's own. What the speaking roles do is read off their own view
(`Demonstrandum.Source.Round.isSpoken`).

- **Step by step**: a value said, a message committed, a challenge given, a row of challenges, a
  computation of everyone or of a role, a told check and a sample are inside. A call of a role's own
  is inside where its slot performs nothing. Every other operation of a role's own is outside, and
  so are a value heard, a message heard as a handle, a challenge drawn, a private send, a branch, a
  call of a protocol, and a loop in which the roles do more than be given challenges.
- **A prover that samples** (`samplesBit`): it samples a bit and says it. It is of today's
  exports, plain, and of the class, and it asks a sample.
- **A prover that asks for advice** (`asksAdvice`): the same with an operation of its own that is
  no sample. It is of today's exports and plain, since the view of no role does not have the
  operation, and it is outside the class.
-/

namespace DemonstrandumTests.Source.Round.Prover

open Demonstrandum Demonstrandum.Source Quod.Datum

/-! ## Step by step -/

/-- A slot that performs nothing, and one that asks a sample. -/
def slots : List Signature :=
  [⟨0, [], .bool, ⟨[], []⟩⟩, ⟨0, [], .bool, ⟨[Core.sample.key], []⟩⟩]

/-- Inside: a value said, a message committed, a challenge given, a computation of everyone and of a
role, a told check, a call of a role's own of a slot that performs nothing, a sample, and a row of
challenges, one or two each round, at a number of rounds that is a natural of the description. -/
example : [.say .bool 0, .sayHandle key% "kind" ⟨[], []⟩ 0, .given .bool,
      .shared (.compute .bool (.boolean true)), .shared (.call .bool 1 [] []),
      .own (.compute .bool (.boolean true)), .own (.call .bool 0 [] []), .check 0 [] [],
      .perform .bool Core.sample.key ⟨[], [.bool]⟩ [],
      .loop (.parameter 0) [] [] (.mk [.given .bool] []),
      .loop (.parameter 0) [] [] (.mk [.given .bool, .given .nat] [])].map
        (Round.isSpokenStep slots) =
    [true, true, true, true, true, true, true, true, true, true, true] := by decide +kernel

/-- Outside: a call of a role's own of a slot that performs an operation or of no slot, an
operation of a role's own that is no sample, a value heard, a challenge drawn, a message heard as a
handle, a private send on either side or inside the group, a branch and a call of a protocol. -/
example : [.own (.call .bool 1 [] []), .own (.call .bool 2 [] []),
      .perform .bool Core.getCoin.key ⟨[], [.bool]⟩ [], .hear .bool, .draw .bool,
      .hearHandle key% "kind" ⟨[], []⟩, .sendTo 0 1 .bool 0, .receiveFrom 1 0 .bool, .pass 0,
      .branch .boolean 0 true [] [], .invoke 0 [] [] 0 [] [] .bool .bool []].map
        (Round.isSpokenStep slots) =
    [false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

/-- Outside: a loop that is no row for the roles that speak. In its rounds they are given no
challenge, or carry a value, or read one, or compute one, or say one, or sample one. -/
example : [.loop (.literal 1) [] [] (.mk [] []),
      .loop (.literal 1) [(.bool, 0)] [] (.mk [.given .bool] [0]),
      .loop (.literal 1) [] [0] (.mk [.given .bool] []),
      .loop (.literal 1) [] [] (.mk [.given .bool, .own (.compute .bool (.boolean true))] []),
      .loop (.literal 1) [] [] (.mk [.given .bool, .say .bool 0] []),
      .loop (.literal 1) [] [] (.mk [.given .bool,
        .perform .bool Core.sample.key ⟨[], [.bool]⟩ []] [])].map (Round.isSpokenStep slots) =
    [false, false, false, false, false, false] := by decide +kernel

/-! ## Two descriptions -/

/-- An operation of a role's own that is no sample: it gives a bit. -/
def advice : OperationDecl := ⟨.declared key% "advice", ⟨0, []⟩, [], .bool⟩

/-- The vocabulary: the operation. -/
def vocabulary : Vocabulary := ⟨[], [], [advice], []⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A prover that says, and may sample and ask for advice. -/
def prover : Role :=
  ⟨false, unit, unit, ⟨[Core.sample.key, advice.key], []⟩, [.fixed Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- A description of these roles with no slot and no natural, whose transcript is two bits. -/
def described (body : Protocol) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [prover, verifier], claim := unit, output := unit,
                 transcript := .tuple [.bool, .bool], decisionInterface := ⟨[], []⟩ }
  body := body

/-- A description with nothing linked. -/
def linked (description : Description) : ResolvedDescription :=
  .mk description 0 [] [] [] [] []

/-- **A prover that samples**: it samples a bit and says it, and is given a bit. -/
def samplesBit : Description :=
  described (.mk [.perform 0 .bool Core.sample.key ⟨[], [.bool]⟩ [], .send 0 .bool 0,
    .coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- **A prover that asks for advice**: it asks a bit by an operation of its own that is no
sample and says it, and is given a bit. -/
def asksAdvice : Description :=
  described (.mk [.perform 0 .bool advice.key ⟨[], []⟩ [], .send 0 .bool 0,
    .coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0])

/-- Both are of today's exports, -/
example : Supported vocabulary (linked samplesBit) ∧ Supported vocabulary (linked asksAdvice) := by
  decide +kernel

/-- and both are plain rounds: the view of no role has no step of the prover's own. -/
example : Round.isPlain (linked samplesBit) = true ∧ Round.isPlain (linked asksAdvice) = true := by
  decide +kernel

/-- The prover that samples is of the class, and it asks a sample. -/
example : Round.isSpoken (linked samplesBit) = true ∧ Round.samples (linked samplesBit) = true := by
  decide +kernel

/-- The prover that asks for advice is outside the class: the one step that keeps it out is the
operation of its own. -/
example : Round.isSpoken (linked asksAdvice) = false ∧
    (Round.speakingView (linked asksAdvice)).body.steps.map
      (Round.isSpokenStep (linked asksAdvice).source.slots) = [false, true, true, true] := by
  decide +kernel

end DemonstrandumTests.Source.Round.Prover
