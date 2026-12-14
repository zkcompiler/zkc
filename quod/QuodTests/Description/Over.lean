module

public import QuodTests.Description.Thread
import Quod.Description.Check
import QuodTests.Support.KernelRfl

/-!
A loop of a description reads sequences round by round. A role that holds a sequence has the
round's item in its program; a role that does not hold it has a loop over nothing. The
decision reads the public sequences that the loop is over and, last, the loop's own
transcripts.

One description has both: its first loop is over a sequence that the prover alone holds, and
its second loop is over the first loop's transcripts, which are public.
-/

namespace QuodTests.Description.Over

open Quod.Datum QuodTests.Description.Thread

@[expose] public section

/-- The transcript of a round in which one field element is said or drawn. -/
def said : Ty := .tuple [field]

/-- A sequence of the rounds' transcripts. -/
def transcripts : Ty := .sequence said (.parameter 0)

/-- The public transcript: that of the first loop and that of the second. -/
def reviewedTranscript : Ty := .tuple [transcripts, transcripts]

/-- Two loops of one natural, the number of rounds. The prover (role 0) holds a sequence of
that many field elements; the public verifier is role 1. At the start the values in scope are
the claim (2), the prover's sequence (1) and the verifier's empty witness (0). In a round of
the first loop the prover says the round's item of its sequence. In a round of the second
loop, which is over the first loop's transcripts, everyone reads the item that was said in
that round, the verifier draws a coin, and a check is told the two. The second loop is over
`reads`. -/
def reviewedOver (reads : List Nat) : Description where
  vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩
  families := []
  interfaces := []
  slots := [⟨0, [field, field], .bool, ⟨[], []⟩⟩]
  packages := []
  protocols := []
  signature := {
    naturals := 1
    roles := [
      ⟨false, .sequence field (.parameter 0), unit, ⟨[], []⟩, [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := unit
    output := unit
    transcript := reviewedTranscript
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0) [] [1] (.mk [.send 0 field 0] []),
    .loop (.parameter 0) [] reads
      (.mk [
        .shared (.compute field (.project 0 0)),
        .coin 1 field,
        .tell 0 [] [1, 0]] []),
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The description: the second loop is over the first loop's transcripts. -/
def reviewed : Description := reviewedOver [0]

example : (reviewed.view []).map (·.transcript) = .ok reviewed.signature.transcript := by
  kernel_rfl
example : passed reviewed.check = true := by decide +kernel

/-- What follows a loop that carries nothing: its empty state, its sequence of transcripts,
and the empty state that the next loop starts from. -/
def afterLoop : List Statement :=
  [.compute unit (.project 0 0), .compute transcripts (.project 1 1), .compute unit (.tuple [])]

/-- The end of a role's program: the transcript, the role's empty result, and the three
together with the output claim. -/
def closing : List Statement :=
  [.compute reviewedTranscript (.tuple [5, 1]),
    .compute (.tuple [unit]) (.tuple [1]),
    .compute (.tuple [reviewedTranscript, unit, .tuple [unit]]) (.tuple [1, 2, 0])]

/-- The second loop in a role's program: over the first loop's transcripts, the round's item
is a value of the body after the empty state; the role reads the field element that was
said, gets the coin by `coin`, and gives the coin as the round's transcript. -/
def secondLoop (coin : OperationKey) : Statement :=
  .loop (.tuple [unit, transcripts]) (.parameter 0) unit 0 [1] said
    (.mk [
      .compute field (.project 1 0),
      .op field coin ⟨[], [field]⟩ [],
      .compute said (.tuple [0]),
      .compute unit (.tuple []),
      .compute (.tuple [unit, said]) (.tuple [0, 1])] 0)

/-- The verifier's program. It does not hold the prover's sequence, so its first loop is over
nothing: in a round it hears what the prover says. -/
def reviewedVerifier : Def where
  vocabulary := reviewed.vocabulary
  families := []
  interfaces := []
  slots := reviewed.slots
  packages := []
  signature := ⟨3, [unit, unit], .tuple [reviewedTranscript, unit, .tuple [unit]],
    [Core.coin.key, Core.receive.key]⟩
  body := .mk ([
    .compute unit (.tuple []),
    .loop (.tuple [unit, transcripts]) (.parameter 0) unit 0 [] said
      (.mk [
        .op field Core.receive.key ⟨[], [field]⟩ [],
        .compute said (.tuple [0]),
        .compute unit (.tuple []),
        .compute (.tuple [unit, said]) (.tuple [0, 1])] 0)] ++
    afterLoop ++ [secondLoop Core.coin.key] ++ afterLoop ++ closing) 0

example : project reviewed [1] = .ok reviewedVerifier := by kernel_rfl

/-- The prover's program. Its first loop is over its sequence: in a round the item is a value
of the body after the empty state, and the prover says it. -/
def reviewedProver : Def where
  vocabulary := reviewed.vocabulary
  families := []
  interfaces := []
  slots := reviewed.slots
  packages := []
  signature := ⟨3, [unit, .sequence field (.parameter 0)],
    .tuple [reviewedTranscript, unit, .tuple [unit]], [Core.send.key, Core.getCoin.key]⟩
  body := .mk ([
    .compute unit (.tuple []),
    .loop (.tuple [unit, transcripts]) (.parameter 0) unit 0 [1] said
      (.mk [
        .op unit Core.send.key ⟨[], [field]⟩ [1],
        .compute said (.tuple [2]),
        .compute unit (.tuple []),
        .compute (.tuple [unit, said]) (.tuple [0, 1])] 0)] ++
    afterLoop ++ [secondLoop Core.getCoin.key] ++ afterLoop ++ closing) 0

example : project reviewed [0] = .ok reviewedProver := by kernel_rfl

/-- The decision. Its first loop is over the first loop's transcripts. Its second loop is over
them again, as the description says, and then over its own transcripts, the nearest: in a
round it reads the field element that was said and the coin, and calls the check on them. -/
def reviewedDecision : Def where
  vocabulary := reviewed.vocabulary
  families := []
  interfaces := []
  slots := reviewed.slots
  packages := []
  signature := ⟨1, [unit, reviewedTranscript], unit, ⟨[], []⟩⟩
  body := .mk [
    .compute transcripts (.project 0 0),
    .compute unit (.tuple []),
    .loop (.tuple [unit, .sequence unit (.parameter 0)]) (.parameter 0) unit 0 [1] unit
      (.mk [
        .compute field (.project 1 0),
        .compute unit (.tuple []),
        .compute unit (.tuple []),
        .compute (.tuple [unit, unit]) (.tuple [1, 0])] 0),
    .compute unit (.project 0 0),
    .compute transcripts (.project 4 1),
    .compute unit (.tuple []),
    .loop (.tuple [unit, .sequence unit (.parameter 0)]) (.parameter 0) unit 0 [5, 1] unit
      (.mk [
        .compute field (.project 2 0),
        .compute field (.project 2 0),
        .call .bool 0 [] [1, 0],
        .branch unit .boolean 0 [
          ending .reject Core.unit,
          .mk [.compute unit (.tuple [])] 0],
        .compute unit (.tuple []),
        .compute unit (.tuple []),
        .compute (.tuple [unit, unit]) (.tuple [1, 0])] 0),
    .compute unit (.project 0 0),
    .compute unit (.tuple [])] 0

example : decision reviewed = .ok reviewedDecision := by kernel_rfl

/-! ## What a loop is not over -/

-- Over a position that is out of scope: typing refuses it, so there is no program and no
-- decision, whatever the body reads.
example : (reviewedOver [9]).typed = .error (.type "over") := by decide +kernel
example : project (reviewedOver [9]) [0] = .error (.untyped (.type "over")) := by kernel_rfl
example : project (reviewedOver [9]) [1] = .error (.untyped (.type "over")) := by kernel_rfl
example : decision (reviewedOver [9]) = .error (.untyped (.type "over")) := by kernel_rfl

-- Over the prover's sequence, which the verifier does not hold and which is not public: the
-- verifier's loop and the decision's are not over it, so the step that reads the round's item
-- has no value there, and typing refuses it.
example : (reviewedOver [2]).typed = .error (.role "a value that the role does not hold") := by
  decide +kernel
example : project (reviewedOver [2]) [1] =
    .error (.untyped (.role "a value that the role does not hold")) := by kernel_rfl
example : decision (reviewedOver [2]) =
    .error (.untyped (.role "a value that the role does not hold")) := by kernel_rfl

-- Over the claim, which is no sequence: typing refuses it.
example : (reviewedOver [3]).check = .error (.type "over") := by decide +kernel

end

end QuodTests.Description.Over
