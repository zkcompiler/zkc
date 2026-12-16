module

import Demonstrandum.Source.Follows.Call
import Demonstrandum.Source.Follows.Steps
import DemonstrandumTests.Support.Sources

/-!
Steps that follow a part, on descriptions written by hand: a child whose verifier hears a bit
and draws a bit and whose decision is told a check of the claim, from its steps to the root of
its export; and two parents of a child that is a variable, of which the rules ask its signature, that the output claim accepted
is the one that its run returned, and that one result is returned: a parent that calls the child
twice, the second at the output claim of the first, and a parent that draws a bit after the
child, whose hearing goes on whatever the child's decision would say. The two parents are then
taken at the child in hand, where what the rules ask holds, and their decisions are computed on
wires that they accept and refuse; a child of another signature does not link.
-/

namespace DemonstrandumTests.Source.Follows

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp

abbrev I := interpretation

/-- What a decision asks here: nothing, since the vocabulary has no kind of oracle message. -/
def noAnswers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-! ## A child in hand -/

/-- The prover says a bit, the verifier draws a bit, and a told check reads the claim: the output
claim is the drawn bit. -/
def guarded : Description :=
  described [proverBit, verifier] .bool (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .tell 0 [] [4], .shared (.compute unit (.tuple []))]
    [1, 0, 0] (slots := [holds.signature]) (output := .bool)

def guardedLinked : ResolvedDescription :=
  .mk guarded 0 [] [] [(.mk holds 0 [] [] [] [], [])] [] []

def guardedExport : Exported vocabulary := ⟨guardedLinked, by decide +kernel⟩

/-- The view of the verifier: it hears and draws, the check is told, and it yields the drawn bit
and its result. -/
def guardedView : View := ⟨[unit, .bool], .mk
  [.hear .bool, .draw .bool, .check 0 [] [3], .shared (.compute unit (.tuple []))] [1, 0]⟩

/-- The view of no role: the said bit is heard and the drawn bit given, the check is told, and it
yields the drawn bit. -/
def guardedReader : View := ⟨[.bool], .mk
  [.hear .bool, .given .bool, .check 0 [] [2], .shared (.compute unit (.tuple []))] [1]⟩

theorem guarded_view : guarded.view [1] = .ok guardedView := rfl

theorem guarded_reader : guarded.view [] = .ok guardedReader := rfl

/-- The node at which the verifier hears a bit. -/
def saidNode : Operation I := ⟨Core.receive, [], [.bool], rfl, ()⟩

/-- A step that hears a bit stands at the node of the said bit, at any naturals. -/
theorem said_at (naturals : List Nat) :
    nodeAt (I := I) [] naturals [] Core.receive.key ⟨[], [.bool]⟩ = some saidNode := rfl

/-- The node at which the verifier draws its bit. -/
def bitNode : Operation I := ⟨Core.coin, [], [.bool], rfl, ()⟩

/-- A step that draws a bit stands at the node of the bit, at any naturals. -/
theorem bit_at (naturals : List Nat) :
    nodeAt (I := I) [] naturals [] Core.coin.key ⟨[], [.bool]⟩ = some bitNode := rfl

variable {Message : Type} (read : Reader I Message)

/-- The frame of a description at its start: the verifier holds its witness and the claim, the
reader the claim. -/
def start : Frame I (Val I.carrier) := ⟨fun claim => [.tuple [], claim], fun claim => [claim]⟩

/-- The part of the child: a bit is heard, a bit is drawn, the claim is checked, and nothing
more is heard. -/
def guardedPart : Part I Message (Val I.carrier)
    (Val I.carrier × Val I.carrier × Unit × Val I.carrier)
    (((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (valuePart fun _ => nodeHearing read saidNode).seq (fun claim said => (claim, said))
    ((valuePart fun _ => nodeHearing read bitNode).seq (fun frame bit => (frame, bit))
      ((checkPart fun frame => frame.1.1 = .bool true).seq (fun frame _ => frame)
        (valuePart fun _ => outcomeHearing (.ok (.tuple [])))))

/-- What the told check of the child gives of a claim: it passes where the claim is true. -/
theorem guarded_told (bit said claim : Val I.carrier) :
    answeredBy I noAnswers
        (callMeaning (benchOf I guardedLinked []).environment (benchOf I guardedLinked []).naturals
          [] [bit, said, claim] 0 [] [2] >>= checked) = some () ↔ claim = .bool true := by
  have told : answeredBy I noAnswers
      (callMeaning (benchOf I guardedLinked []).environment (benchOf I guardedLinked []).naturals
        [] [bit, said, claim] 0 [] [2] >>= checked) =
      match claim with
      | .bool true => some ()
      | _ => none := by
    cases claim with
    | bool held => cases held <;> rfl
    | _ => rfl
  rw [told]
  cases claim with
  | bool held => cases held <;> simp
  | _ => simp

/-- The steps of the child follow its part. -/
theorem guarded_follows (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers guardedLinked []) start start.with.with.with
      guardedView.body.steps guardedReader.body.steps (guardedPart read)
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2.2))
      (fun _ transcript => [transcript.1] ++ ([transcript.2.1] ++ ([] ++ []))) claim := by
  have heard := Follows.hear (siteOf I read noAnswers guardedLinked []) start .bool saidNode
    (said_at _)
  have drawn := Follows.draw (siteOf I read noAnswers guardedLinked []) start.with .bool bitNode
    (bit_at _)
  have checked : ∀ frame, FollowsAt (siteOf I read noAnswers guardedLinked []) start.with.with
      start.with.with [.check 0 [] [3]] [.check 0 [] [2]]
      (checkPart fun frame => frame.1.1 = .bool true) (fun frame _ => frame) (fun _ _ => [])
      frame :=
    fun frame => FollowsAt.check _ start.with.with 0 [] [2] _ frame
      (guarded_told frame.2 frame.1.2 frame.1.1)
  have computed : ∀ frame, FollowsAt (siteOf I read noAnswers guardedLinked [])
      start.with.with start.with.with.with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => outcomeHearing (.ok (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ start.with.with (.compute unit (.tuple []))
      (fun _ => .ok (.tuple [])) frame rfl rfl
  exact (heard claim).seq fun _ _ _ => (drawn _).seq fun _ _ _ => (checked _).seq
    fun _ _ _ => computed _

/-- **The root of the child**: its detailed interaction is in step with its part; what its run
returns is the two bits on the wire, the drawn bit as the output claim and the verifier's
result, and it accepts exactly where the part does, with the drawn bit. -/
theorem guarded_root (claim : Val I.carrier) :
    Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple [transcript.1, transcript.2.1], transcript.2.1,
          .tuple [transcript.2.2.2]] ∧
        ∀ result, (guardedExport.detailed I read noAnswers []).accepts claim packet result ↔
          (guardedPart read).accepts claim transcript
              (((claim, transcript.1), transcript.2.1), transcript.2.2.2) ∧
            result = transcript.2.1)
      ((guardedExport.detailed I read noAnswers []).hearing claim)
      ((guardedPart read).hearing claim) :=
  FollowsAt.exported (exported := guardedExport) (sizes := []) (first := start)
    (last := start.with.with.with) guarded_view guarded_reader rfl (guarded_follows read claim)
    rfl rfl rfl (output := fun after => after.1.2) (kept := fun after => [after.2])
    (fun _ => rfl) (fun _ => rfl) rfl (gives := fun after => after.1.2) (fun _ => rfl)

/-- The output claim that the child's decision accepts is the one that its run returned. -/
theorem guarded_selects :
    (guardedExport.detailed I read noAnswers []).Selects fun _ packet => outputOf packet :=
  Exported.detailed_selects (part := guardedPart read)
    (next := fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2.2))
    (fields := fun _ transcript => [transcript.1, transcript.2.1])
    (output := fun after => after.1.2)
    (gives := fun after => after.1.2) (kept := fun after => [after.2]) (guarded_root read)
    fun _ _ _ => rfl

/-- What the child's run returns has one result. -/
theorem guarded_shaped (claim : Val I.carrier) (path : Path Message (CoinTypeOf vocabulary) (CoinOf I))
    (packet : Val I.carrier)
    (reached : ((guardedExport.detailed I read noAnswers []).hearing claim).advance path =
      some (.done packet)) :
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1 := by
  obtain ⟨fields, given, kept, rfl, count⟩ :=
    Exported.detailed_shaped (exported := guardedExport) guarded_view rfl claim path packet reached
  exact ⟨fields, given, kept, rfl, Nat.succ.inj count⟩

/-! ## Two calls of any child -/

/-- A parent that calls a child of the signature of `guarded` twice, the second at the output
claim of the first; its output claim is the second's. -/
def twice : Description :=
  described [proverBit, verifier] .bool
    (.tuple [.tuple [.bool, .bool], .tuple [.bool, .bool]])
    [.invoke 0 [] [0, 1] 2 [1, 0] .bool [unit, unit] (.tuple [.bool, .bool]),
      .invoke 0 [] [0, 1] 2 [5, 4] .bool [unit, unit] (.tuple [.bool, .bool]),
      .shared (.compute unit (.tuple []))] [3, 0, 0]
    (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with a child. -/
def twiceWith (child : ResolvedDescription) : ResolvedDescription :=
  .mk twice 0 [] [] [] [] [(child, [])]

def twiceView : View := ⟨[unit, .bool], .mk
  [.invoke 0 [] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .invoke 0 [] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .shared (.compute unit (.tuple []))] [2, 0]⟩

def twiceReader : View := ⟨[.bool], .mk
  [.invoke 0 [] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .invoke 0 [] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .shared (.compute unit (.tuple []))] [1]⟩

theorem twice_view : twice.view [1] = .ok twiceView := rfl

theorem twice_reader : twice.view [] = .ok twiceReader := rfl

/-- The part of the parent, of any child: the child at the claim, the child at the output claim
that the first run returned, and nothing more. -/
def twicePart (child : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier)) :
    Part I Message (Val I.carrier) (Val I.carrier × Val I.carrier × Val I.carrier)
      (((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (child.inFrame id fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    ((child.inFrame (fun frame => outputOf frame.2) fun frame packet _ => (frame, packet)).seq
      (fun frame packet => (frame, packet))
      (valuePart fun _ => outcomeHearing (.ok (.tuple []))))

/-! ## A call and then a coin, of any child -/

/-- A parent that calls a child of the signature of `guarded` and then draws a bit of its own;
its output claim is the child's. -/
def delayed : Description :=
  described [proverBit, verifier] .bool (.tuple [.tuple [.bool, .bool], .bool])
    [.invoke 0 [] [0, 1] 2 [1, 0] .bool [unit, unit] (.tuple [.bool, .bool]),
      .coin 1 .bool, .shared (.compute unit (.tuple []))] [4, 0, 0]
    (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with a child. -/
def delayedWith (child : ResolvedDescription) : ResolvedDescription :=
  .mk delayed 0 [] [] [] [] [(child, [])]

def delayedView : View := ⟨[unit, .bool], .mk
  [.invoke 0 [] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit], .draw .bool,
    .shared (.compute unit (.tuple []))] [3, 0]⟩

def delayedReader : View := ⟨[.bool], .mk
  [.invoke 0 [] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [], .given .bool,
    .shared (.compute unit (.tuple []))] [2]⟩

theorem delayed_view : delayed.view [1] = .ok delayedView := rfl

theorem delayed_reader : delayed.view [] = .ok delayedReader := rfl

/-- The part of the parent, of any child: the child at the claim, and then a bit is drawn. -/
def delayedPart (child : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier)) :
    Part I Message (Val I.carrier) (Val I.carrier × Val I.carrier × Val I.carrier)
      (((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (child.inFrame id fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    ((valuePart fun _ => nodeHearing read bitNode).seq (fun frame bit => (frame, bit))
      (valuePart fun _ => outcomeHearing (.ok (.tuple []))))

section Opaque

variable (child : Exported vocabulary)
  (signed : child.description.source.signature = guarded.signature)
  (selected : (child.detailed I read noAnswers []).Selects fun _ packet => outputOf packet)
  (shaped : ∀ claim path packet,
    ((child.detailed I read noAnswers []).hearing claim).advance path = some (.done packet) →
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1)

include signed selected shaped

/-- **The steps of the parent follow its part, with the child a variable.** Of the child: its
signature, that the output claim accepted is the one returned, and that one result is
returned. -/
theorem twice_follows (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (twiceWith child.description) []) start
      ((start.called 1).called 1).with twiceView.body.steps twiceReader.body.steps
      (twicePart (child.detailed I read noAnswers []))
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
      (fun _ transcript => [wireOf transcript.1] ++ ([wireOf transcript.2.1] ++ [])) claim := by
  have first := FollowsAt.linked (siteOf I read noAnswers (twiceWith child.description) []) start
    twice 0 [] [] [] [] [(child.description, [])] [] rfl rfl (Nat.le_refl 0)
    0 [] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [] [] [] id claim rfl rfl
    (by rw [signed]; rfl) rfl (by rw [signed]; rfl) (by rw [signed]; rfl) rfl selected
    (shaped claim)
  have second : ∀ packet, FollowsAt (siteOf I read noAnswers (twiceWith child.description) [])
      (start.called 1) ((start.called 1).called 1)
      [.invoke 0 [] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]]
      [.invoke 0 [] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []]
      ((child.detailed I read noAnswers []).inFrame (fun frame => outputOf frame.2)
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) (claim, packet) :=
    fun packet => FollowsAt.linked (siteOf I read noAnswers (twiceWith child.description) [])
      (start.called 1) twice 0 [] [] [] [] [(child.description, [])] [] rfl rfl (Nat.le_refl 0)
      0 [] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [] [] []
      (fun frame => outputOf frame.2) (claim, packet) rfl rfl
      (by rw [signed]; rfl) rfl (by rw [signed]; rfl) (by rw [signed]; rfl) rfl selected
      (shaped _)
  have computed : ∀ frame, FollowsAt (siteOf I read noAnswers (twiceWith child.description) [])
      ((start.called 1).called 1) ((start.called 1).called 1).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => outcomeHearing (.ok (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ ((start.called 1).called 1) (.compute unit (.tuple []))
      (fun _ => .ok (.tuple [])) frame rfl rfl
  exact first.seq fun _ packet _ => (second packet).seq fun _ later _ => computed _

/-- **The parent's detailed interaction agrees with its part**, the child a variable: it accepts
where the child accepts at the claim and accepts again at the output claim that its first run
returned, and its output claim is the one that the second run returned. -/
theorem twice_agrees (supported : Supported vocabulary (twiceWith child.description))
    (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers ⟨twiceWith child.description, supported⟩ []).AgreeAt claim
      ((twicePart (child.detailed I read noAnswers [])).observed
        (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
        fun after => outputOf after.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨twiceWith child.description, supported⟩) (sizes := []) twice_view twice_reader
    rfl (twice_follows read child signed selected shaped claim) rfl rfl rfl
    (output := fun after => outputOf after.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.2) (fun _ => rfl))

/-- **A parent that draws after its child follows its part**, the child a variable. -/
theorem delayed_follows (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (delayedWith child.description) []) start
      (start.called 1).with.with delayedView.body.steps delayedReader.body.steps
      (delayedPart read (child.detailed I read noAnswers []))
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
      (fun _ transcript => [wireOf transcript.1] ++ ([transcript.2.1] ++ [])) claim := by
  have first := FollowsAt.linked (siteOf I read noAnswers (delayedWith child.description) [])
    start delayed 0 [] [] [] [] [(child.description, [])] [] rfl rfl (Nat.le_refl 0)
    0 [] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [] [] [] id claim rfl rfl
    (by rw [signed]; rfl) rfl (by rw [signed]; rfl) (by rw [signed]; rfl) rfl selected
    (shaped claim)
  have drawn := Follows.draw (siteOf I read noAnswers (delayedWith child.description) [])
    (start.called 1) .bool bitNode (bit_at _)
  have computed : ∀ frame, FollowsAt (siteOf I read noAnswers (delayedWith child.description) [])
      (start.called 1).with (start.called 1).with.with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => outcomeHearing (.ok (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.called 1).with (.compute unit (.tuple []))
      (fun _ => .ok (.tuple [])) frame rfl rfl
  exact first.seq fun _ packet _ => (drawn (claim, packet)).seq fun _ _ _ => computed _

/-- **The check of the child is delayed**: the parent's detailed interaction agrees with a part
that hears the child and then the parent's own coin whatever the child's decision would say of
what was heard, and that accepts where the child accepts; its output claim is the one that the
child's run returned. -/
theorem delayed_agrees (supported : Supported vocabulary (delayedWith child.description))
    (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers ⟨delayedWith child.description, supported⟩ []).AgreeAt
      claim ((delayedPart read (child.detailed I read noAnswers [])).observed
        (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
        fun after => outputOf after.1.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨delayedWith child.description, supported⟩) (sizes := []) delayed_view
    delayed_reader rfl (delayed_follows read child signed selected shaped claim) rfl rfl rfl
    (output := fun after => outputOf after.1.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.1.2) (fun _ => rfl))

end Opaque

/-! ## The parents at the child in hand -/

theorem twice_supported : Supported vocabulary (twiceWith guardedLinked) := by decide +kernel

theorem delayed_supported : Supported vocabulary (delayedWith guardedLinked) := by decide +kernel

/-- The parent of two calls at the child in hand: what the rule asks of the child holds. -/
example (claim : Val I.carrier) :=
  twice_agrees read guardedExport rfl (guarded_selects read) (guarded_shaped read) twice_supported
    claim

example (claim : Val I.carrier) :=
  delayed_agrees read guardedExport rfl (guarded_selects read) (guarded_shaped read)
    delayed_supported claim

-- A child of another signature does not link: its claim is not a bit.
example : ¬ Supported vocabulary (twiceWith (alone Sources.child)) := by decide +kernel

/-- The decision of a parent linked with the child in hand, at a claim and a wire. -/
abbrev decided (parent : ResolvedDescription) (claim wire : Val I.carrier) :
    Option (Val I.carrier) :=
  answeredBy I noAnswers (linkedDecision I parent [] claim wire)

-- Two calls: the first child checks the claim and the second the first's bit; the output claim
-- is the second's bit.
example : decided (twiceWith guardedLinked) (.bool true)
    (.tuple [.tuple [.bool false, .bool true], .tuple [.bool true, .bool false]]) =
      some (.bool false) := rfl
example : decided (twiceWith guardedLinked) (.bool true)
    (.tuple [.tuple [.bool true, .bool false], .tuple [.bool true, .bool true]]) = none := rfl
example : decided (twiceWith guardedLinked) (.bool false)
    (.tuple [.tuple [.bool true, .bool true], .tuple [.bool true, .bool true]]) = none := rfl
-- A call and then a coin: the wire with the coin is read whatever the claim, and the decision
-- is the child's.
example : decided (delayedWith guardedLinked) (.bool true)
    (.tuple [.tuple [.bool true, .bool false], .bool true]) = some (.bool false) := rfl
example : decided (delayedWith guardedLinked) (.bool false)
    (.tuple [.tuple [.bool true, .bool false], .bool true]) = none := rfl

end DemonstrandumTests.Source.Follows
