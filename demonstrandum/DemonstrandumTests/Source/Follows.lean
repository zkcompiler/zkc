module

import Demonstrandum.Source.Follows.Call
import Demonstrandum.Source.Follows.Loop
import Demonstrandum.Source.Follows.Steps
import Demonstrandum.Source.Total
import Demonstrandum.Semantics.Checked.Effects
import Demonstrandum.Semantics.Steps
import DemonstrandumTests.Support.Sources

/-!
Steps that follow a part, on descriptions written by hand.

A child in hand, from its steps to the root of its export: its verifier hears a bit and draws a
bit, every role computes by a call whether the claim is the drawn bit, which the two views name
at different positions, and its decision is told a check of the claim. It has a natural of its
own and one of its instance.

Two parents of children that are variables, of which the rules ask the signature, that the
output claim accepted is the one that the run returned, and that one result is returned: a
parent of two children in two slots, the second called at the output claim of the first, each
linked at a leading size and called at a size; and a parent that draws a bit after its child,
whose hearing goes on whatever the child's decision would say.

The parents are then taken at the child in hand, where what the rules ask holds, and their
decisions are computed on wires that they accept and refuse, with a second child that checks
nothing in either slot. A third parent calls a child that is a variable a round after another,
as many rounds as a natural, each at the output claim of the one before; at the child in hand
its decisions are computed at counts of rounds. Controls: a child of another signature does not
link; and at a place that is not a linked description's, a call does not follow a child whose
decision gives another output claim than its run, or whose run returns a value that is no
packet.
-/

namespace DemonstrandumTests.Source.Follows

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp

abbrev I := interpretation

/-- What a decision asks here: nothing, since the vocabulary has no kind of oracle message. -/
def noAnswers : QueryImpl (Asks I) Id := ⟨fun _ => ()⟩

/-! ## A child in hand -/

/-- The prover says a bit, the verifier draws a bit, every role computes whether the claim is the
drawn bit, and a told check reads the claim: the output claim is what was computed. -/
def guarded : Description :=
  described [proverBit, verifier] .bool (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .shared (.call .bool 1 [] [4, 0]), .tell 0 [] [5],
      .shared (.compute unit (.tuple []))]
    [1, 0, 0] (naturals := 1) (slots := [holds.signature, equal.signature]) (output := .bool)

def holdsCode : Resolved := .mk holds 0 [] [] [] []

def equalCode : Resolved := .mk equal 0 [] [] [] []

/-- The child linked with its two checks, with one natural of its instance. -/
def guardedLinked : ResolvedDescription :=
  .mk guarded 1 [] [] [(holdsCode, []), (equalCode, [])] [] []

def guardedExport : Exported vocabulary := ⟨guardedLinked, by decide +kernel⟩

/-- The view of the verifier: it names the claim at position 3 where it computes, after the two
values heard and its witness. -/
def guardedView : View := ⟨[unit, .bool], .mk
  [.hear .bool, .draw .bool, .shared (.call .bool 1 [] [3, 0]), .check 0 [] [4],
    .shared (.compute unit (.tuple []))] [1, 0]⟩

/-- The view of no role: it names the claim at position 2 where it computes. -/
def guardedReader : View := ⟨[.bool], .mk
  [.hear .bool, .given .bool, .shared (.call .bool 1 [] [2, 0]), .check 0 [] [3],
    .shared (.compute unit (.tuple []))] [1]⟩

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

/-- What the comparison of a claim and a bit gives: its value, or none where it ends with no
value. -/
def agreed (claim bit : Val I.carrier) : Option (Val I.carrier) :=
  answeredBy I noAnswers (meaning I equalCode [] [claim, bit])

/-- The comparison performs nothing. -/
theorem equal_silent (claim bit : Val I.carrier) :
    ∃ outcome, meaning I equalCode [] [claim, bit] = orEnd outcome :=
  Effects.orEnd_of_only (Effects.of_checked I false equalCode (by decide +kernel) []
    [claim, bit])

variable {Message : Type} (read : Reader I Message) (instanced own : Nat)

/-- The frame of a description at its start: the verifier holds its witness and the claim, the
reader the claim. -/
def start : Frame I (Val I.carrier) := ⟨fun claim => [.tuple [], claim], fun claim => [claim]⟩

/-- The part of the child: a bit is heard, a bit is drawn, the comparison is computed, the
claim is checked, and nothing more is heard. -/
def guardedPart : Part I Message (Val I.carrier)
    (Val I.carrier × Val I.carrier × Val I.carrier × Unit × Val I.carrier)
    ((((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (valuePart fun _ => nodeHearing read saidNode).seq (fun claim said => (claim, said))
    ((valuePart fun _ => nodeHearing read bitNode).seq (fun frame bit => (frame, bit))
      ((valuePart fun frame => givenHearing (agreed frame.1.1 frame.2)).seq
        (fun frame value => (frame, value))
        ((checkPart fun frame => frame.1.1.1 = .bool true).seq (fun frame _ => frame)
          (valuePart fun _ => givenHearing (some (.tuple []))))))

/-- What the told check of the child gives of a claim: it passes where the claim is true. -/
theorem guarded_told (value bit said claim : Val I.carrier) :
    answeredBy I noAnswers
        (callMeaning (benchOf I guardedLinked [instanced, own]).environment
          (benchOf I guardedLinked [instanced, own]).naturals [] [value, bit, said, claim] 0 []
          [3] >>= checked) = some () ↔ claim = .bool true := by
  have told : answeredBy I noAnswers
      (callMeaning (benchOf I guardedLinked [instanced, own]).environment
        (benchOf I guardedLinked [instanced, own]).naturals [] [value, bit, said, claim] 0 []
        [3] >>= checked) =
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
    FollowsAt (siteOf I read noAnswers guardedLinked [instanced, own]) start
      start.with.with.with.with guardedView.body.steps guardedReader.body.steps
      (guardedPart read)
      (fun claim transcript =>
        ((((claim, transcript.1), transcript.2.1), transcript.2.2.1), transcript.2.2.2.2))
      (fun _ transcript => [transcript.1] ++ ([transcript.2.1] ++ ([] ++ ([] ++ [])))) claim := by
  have heard := Follows.hear (siteOf I read noAnswers guardedLinked [instanced, own]) start .bool
    saidNode (said_at _)
  have drawn := Follows.draw (siteOf I read noAnswers guardedLinked [instanced, own]) start.with
    .bool bitNode (bit_at _)
  have compared : ∀ frame, FollowsAt (siteOf I read noAnswers guardedLinked [instanced, own])
      start.with.with start.with.with.with
      [.shared (.call .bool 1 [] [3, 0])] [.shared (.call .bool 1 [] [2, 0])]
      (valuePart fun frame => givenHearing (agreed frame.1.1 frame.2))
      (fun frame value => (frame, value)) (fun _ _ => []) frame := by
    intro frame
    refine FollowsAt.shared _ start.with.with (.call .bool 1 [] [3, 0]) (.call .bool 1 [] [2, 0])
      (fun frame => agreed frame.1.1 frame.2) frame ?_ rfl
    obtain ⟨outcome, silent⟩ := equal_silent frame.1.1 frame.2
    have run : (siteOf I read noAnswers guardedLinked [instanced, own]).place.action
        (siteOf I read noAnswers guardedLinked [instanced, own]).indices
        (start.with.with.live frame) (.call .bool 1 [] [3, 0]) =
        meaning I equalCode [] [frame.1.1, frame.2] := rfl
    rw [run, agreed, silent, hearingOfBy_orEnd, answeredBy_orEnd]
  have checked : ∀ frame, FollowsAt (siteOf I read noAnswers guardedLinked [instanced, own])
      start.with.with.with start.with.with.with [.check 0 [] [4]] [.check 0 [] [3]]
      (checkPart fun frame => frame.1.1.1 = .bool true) (fun frame _ => frame) (fun _ _ => [])
      frame :=
    fun frame => FollowsAt.check _ start.with.with.with 0 [] [4] [3] _ frame
      (guarded_told instanced own frame.2 frame.1.2 frame.1.1.2 frame.1.1.1)
  have computed : ∀ frame, FollowsAt (siteOf I read noAnswers guardedLinked [instanced, own])
      start.with.with.with start.with.with.with.with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ start.with.with.with (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact (heard claim).seq fun _ _ _ => (drawn _).seq fun _ _ _ => (compared _).seq
    fun _ _ _ => (checked _).seq fun _ _ _ => computed _

/-- **The root of the child**: its detailed interaction is in step with its part; what its run
returns is the two bits on the wire, what was computed as the output claim and the verifier's
result, and it accepts exactly where the part does, with what was computed. -/
theorem guarded_root (claim : Val I.carrier) :
    Hearing.InStep (fun packet transcript =>
        packet = .tuple [.tuple [transcript.1, transcript.2.1], transcript.2.2.1,
          .tuple [transcript.2.2.2.2]] ∧
        ∀ result, (guardedExport.detailed I read noAnswers [instanced, own]).accepts claim packet
            result ↔
          (guardedPart read).accepts claim transcript
              ((((claim, transcript.1), transcript.2.1), transcript.2.2.1),
                transcript.2.2.2.2) ∧
            result = transcript.2.2.1)
      ((guardedExport.detailed I read noAnswers [instanced, own]).hearing claim)
      ((guardedPart read).hearing claim) :=
  FollowsAt.exported (exported := guardedExport) (sizes := [instanced, own]) (first := start)
    (last := start.with.with.with.with) guarded_view guarded_reader rfl
    (guarded_follows read instanced own claim) rfl rfl rfl (output := fun after => after.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => after.1.2) (fun _ => rfl)

/-- The output claim that the child's decision accepts is the one that its run returned. -/
theorem guarded_selects :
    (guardedExport.detailed I read noAnswers [instanced, own]).Selects
      fun _ packet => outputOf packet :=
  Exported.detailed_selects (part := guardedPart read)
    (next := fun claim transcript =>
      ((((claim, transcript.1), transcript.2.1), transcript.2.2.1), transcript.2.2.2.2))
    (fields := fun _ transcript => [transcript.1, transcript.2.1])
    (output := fun after => after.1.2) (gives := fun after => after.1.2)
    (kept := fun after => [after.2]) (guarded_root read instanced own) fun _ _ _ => rfl

/-- What the child's run returns has one result. -/
theorem guarded_shaped (claim : Val I.carrier)
    (path : Path Message (CoinTypeOf vocabulary) (CoinOf I)) (packet : Val I.carrier)
    (reached : ((guardedExport.detailed I read noAnswers [instanced, own]).hearing
      claim).advance path = some (.done packet)) :
    ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1 := by
  obtain ⟨fields, given, kept, rfl, count⟩ :=
    Exported.detailed_shaped (exported := guardedExport) guarded_view rfl claim path packet reached
  exact ⟨fields, given, kept, rfl, Nat.succ.inj count⟩

/-! ## Two children in two slots -/

/-- A parent of two children of the signature of `guarded`, each called at the parent's own
natural: the second at the output claim that the first run returned; its output claim is the
second's. -/
def twice : Description :=
  described [proverBit, verifier] .bool
    (.tuple [.tuple [.bool, .bool], .tuple [.bool, .bool]])
    [.invoke 0 [.parameter 0] [0, 1] 2 [1, 0] .bool [unit, unit] (.tuple [.bool, .bool]),
      .invoke 1 [.parameter 0] [0, 1] 2 [5, 4] .bool [unit, unit] (.tuple [.bool, .bool]),
      .shared (.compute unit (.tuple []))] [3, 0, 0]
    (naturals := 1) (protocols := [guarded.signature, guarded.signature]) (output := .bool)

/-- The parent linked with two children, with one natural of its instance: the first child's
instance is at the size three, the second's at the parent's. -/
def twiceWith (first second : ResolvedDescription) : ResolvedDescription :=
  .mk twice 1 [] [] [] [] [(first, [.literal 3]), (second, [.parameter 0])]

def twiceView : View := ⟨[unit, .bool], .mk
  [.invoke 0 [.parameter 0] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .invoke 1 [.parameter 0] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .shared (.compute unit (.tuple []))] [2, 0]⟩

def twiceReader : View := ⟨[.bool], .mk
  [.invoke 0 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .invoke 1 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .shared (.compute unit (.tuple []))] [1]⟩

theorem twice_view : twice.view [1] = .ok twiceView := rfl

theorem twice_reader : twice.view [] = .ok twiceReader := rfl

/-- The part of the parent, of any two children: the first at the claim, the second at the
output claim that the first run returned, and nothing more. -/
def twicePart (first second : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier)) :
    Part I Message (Val I.carrier) (Val I.carrier × Val I.carrier × Val I.carrier)
      (((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (first.inFrame id fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    ((second.inFrame (fun frame => outputOf frame.2) fun frame packet _ => (frame, packet)).seq
      (fun frame packet => (frame, packet))
      (valuePart fun _ => givenHearing (some (.tuple []))))

/-! ## A call and then a coin -/

/-- A parent that calls a child of the signature of `guarded` and then draws a bit of its own;
its output claim is the child's. -/
def delayed : Description :=
  described [proverBit, verifier] .bool (.tuple [.tuple [.bool, .bool], .bool])
    [.invoke 0 [.parameter 0] [0, 1] 2 [1, 0] .bool [unit, unit] (.tuple [.bool, .bool]),
      .coin 1 .bool, .shared (.compute unit (.tuple []))] [4, 0, 0]
    (naturals := 1) (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with a child, with one natural of its instance, which is the child's. -/
def delayedWith (child : ResolvedDescription) : ResolvedDescription :=
  .mk delayed 1 [] [] [] [] [(child, [.parameter 0])]

def delayedView : View := ⟨[unit, .bool], .mk
  [.invoke 0 [.parameter 0] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .draw .bool, .shared (.compute unit (.tuple []))] [3, 0]⟩

def delayedReader : View := ⟨[.bool], .mk
  [.invoke 0 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .given .bool, .shared (.compute unit (.tuple []))] [2]⟩

theorem delayed_view : delayed.view [1] = .ok delayedView := rfl

theorem delayed_reader : delayed.view [] = .ok delayedReader := rfl

/-- The part of the parent, of any child: the child at the claim, and then a bit is drawn. -/
def delayedPart (child : Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier)) :
    Part I Message (Val I.carrier) (Val I.carrier × Val I.carrier × Val I.carrier)
      (((Val I.carrier × Val I.carrier) × Val I.carrier) × Val I.carrier) :=
  (child.inFrame id fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    ((valuePart fun _ => nodeHearing read bitNode).seq (fun frame bit => (frame, bit))
      (valuePart fun _ => givenHearing (some (.tuple []))))

/-! ## The parents, with the children variables -/

section Opaque

/-- What the rules ask of a child at its sizes: that the output claim accepted is the one that
its run returned, and that one result is returned. -/
def Fits (child : Exported vocabulary) (sizes : List Nat) : Prop :=
  ((child.detailed I read noAnswers sizes).Selects fun _ packet => outputOf packet) ∧
    ∀ claim path packet,
      ((child.detailed I read noAnswers sizes).hearing claim).advance path = some (.done packet) →
      ∃ fields given kept, packet = .tuple [fields, given, .tuple kept] ∧ kept.length = 1

variable (first second : Exported vocabulary)
  (signedFirst : first.description.source.signature = guarded.signature)
  (signedSecond : second.description.source.signature = guarded.signature)

include signedFirst signedSecond in
/-- **The steps of the parent of two children follow its part, with the children variables.**
The first is taken at the size three and the parent's own natural, the second at the parent's
two naturals. -/
theorem twice_follows (fitsFirst : Fits read first [3, own])
    (fitsSecond : Fits read second [instanced, own]) (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (twiceWith first.description second.description)
        [instanced, own]) start
      ((start.called 1).called 1).with twiceView.body.steps twiceReader.body.steps
      (twicePart (first.detailed I read noAnswers [3, own])
        (second.detailed I read noAnswers [instanced, own]))
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
      (fun _ transcript => [wireOf transcript.1] ++ ([wireOf transcript.2.1] ++ [])) claim := by
  have one := FollowsAt.linked
    (siteOf I read noAnswers (twiceWith first.description second.description) [instanced, own])
    start twice 1 [] [] [] []
    [(first.description, [.literal 3]), (second.description, [.parameter 0])] [instanced, own]
    rfl rfl (by simp)
    0 [.parameter 0] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] first [.literal 3] [3] [own] id
    claim rfl (sized_literals _ _ [3])
    (by rw [signedFirst]; exact sized_parameters [own, 0, 1]) (sized_parameters [own])
    (by rw [signedFirst]; rfl)
    (by rw [signedFirst]; rfl) rfl fitsFirst.1 (fitsFirst.2 claim)
  have two : ∀ packet, FollowsAt
      (siteOf I read noAnswers (twiceWith first.description second.description) [instanced, own])
      (start.called 1) ((start.called 1).called 1)
      [.invoke 1 [.parameter 0] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]]
      [.invoke 1 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []]
      ((second.detailed I read noAnswers [instanced, own]).inFrame (fun frame => outputOf frame.2)
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) (claim, packet) :=
    fun packet => FollowsAt.linked
      (siteOf I read noAnswers (twiceWith first.description second.description) [instanced, own])
      (start.called 1) twice 1 [] [] [] []
      [(first.description, [.literal 3]), (second.description, [.parameter 0])] [instanced, own]
      rfl rfl (by simp)
      1 [.parameter 0] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] second [.parameter 0]
      [instanced] [own] (fun frame => outputOf frame.2) (claim, packet) rfl
      (sized_parameters [instanced])
      (by rw [signedSecond]; exact sized_parameters [own, 0, 1]) (sized_parameters [own])
      (by rw [signedSecond]; rfl) (by rw [signedSecond]; rfl) rfl
      fitsSecond.1 (fitsSecond.2 _)
  have computed : ∀ frame, FollowsAt
      (siteOf I read noAnswers (twiceWith first.description second.description) [instanced, own])
      ((start.called 1).called 1) ((start.called 1).called 1).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ ((start.called 1).called 1) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact one.seq fun _ packet _ => (two packet).seq fun _ _ _ => computed _

include signedFirst signedSecond in
/-- **The parent's detailed interaction agrees with its part**, the children variables: it
accepts where the first child accepts at the claim and the second accepts at the output claim
that the first run returned, and its output claim is the one that the second run returned. -/
theorem twice_agrees (fitsFirst : Fits read first [3, own])
    (fitsSecond : Fits read second [instanced, own])
    (supported : Supported vocabulary (twiceWith first.description second.description))
    (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers
        ⟨twiceWith first.description second.description, supported⟩ [instanced, own]).AgreeAt
      claim ((twicePart (first.detailed I read noAnswers [3, own])
          (second.detailed I read noAnswers [instanced, own])).observed
        (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
        fun after => outputOf after.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨twiceWith first.description second.description, supported⟩)
    (sizes := [instanced, own]) twice_view twice_reader rfl
    (twice_follows read instanced own first second signedFirst signedSecond fitsFirst fitsSecond
      claim) rfl rfl rfl
    (output := fun after => outputOf after.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.2) (fun _ => rfl))

include signedFirst in
/-- **A parent that draws after its child follows its part**, the child a variable. -/
theorem delayed_follows (fits : Fits read first [instanced, own]) (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (delayedWith first.description) [instanced, own]) start
      (start.called 1).with.with delayedView.body.steps delayedReader.body.steps
      (delayedPart read (first.detailed I read noAnswers [instanced, own]))
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
      (fun _ transcript => [wireOf transcript.1] ++ ([transcript.2.1] ++ [])) claim := by
  have one := FollowsAt.linked
    (siteOf I read noAnswers (delayedWith first.description) [instanced, own])
    start delayed 1 [] [] [] [] [(first.description, [.parameter 0])] [instanced, own] rfl rfl
    (by simp)
    0 [.parameter 0] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] first [.parameter 0] [instanced]
    [own] id claim rfl (sized_parameters [instanced])
    (by rw [signedFirst]; exact sized_parameters [own, 0, 1]) (sized_parameters [own])
    (by rw [signedFirst]; rfl)
    (by rw [signedFirst]; rfl) rfl fits.1 (fits.2 claim)
  have drawn := Follows.draw
    (siteOf I read noAnswers (delayedWith first.description) [instanced, own])
    (start.called 1) .bool bitNode (bit_at _)
  have computed : ∀ frame, FollowsAt
      (siteOf I read noAnswers (delayedWith first.description) [instanced, own])
      (start.called 1).with (start.called 1).with.with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.called 1).with (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact one.seq fun _ packet _ => (drawn (claim, packet)).seq fun _ _ _ => computed _

include signedFirst in
/-- **The check of the child is delayed**: the parent's detailed interaction agrees with a part
that hears the child and then the parent's own coin whatever the child's decision would say of
what was heard, and that accepts where the child accepts; its output claim is the one that the
child's run returned. -/
theorem delayed_agrees (fits : Fits read first [instanced, own])
    (supported : Supported vocabulary (delayedWith first.description)) (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers ⟨delayedWith first.description, supported⟩
        [instanced, own]).AgreeAt
      claim ((delayedPart read (first.detailed I read noAnswers [instanced, own])).observed
        (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
        fun after => outputOf after.1.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨delayedWith first.description, supported⟩) (sizes := [instanced, own])
    delayed_view delayed_reader rfl
    (delayed_follows read instanced own first signedFirst fits claim) rfl rfl rfl
    (output := fun after => outputOf after.1.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.1.2) (fun _ => rfl))

end Opaque

/-! ## The parents at the child in hand -/

/-- The child in hand gives what the rules ask, at any sizes. -/
theorem guarded_fits : Fits read guardedExport [instanced, own] :=
  ⟨guarded_selects read instanced own, guarded_shaped read instanced own⟩

theorem twice_supported : Supported vocabulary (twiceWith guardedLinked guardedLinked) := by
  decide +kernel

theorem delayed_supported : Supported vocabulary (delayedWith guardedLinked) := by
  decide +kernel

example (claim : Val I.carrier) :=
  twice_agrees read instanced own guardedExport guardedExport rfl rfl (guarded_fits read 3 own)
    (guarded_fits read instanced own) twice_supported claim

example (claim : Val I.carrier) :=
  delayed_agrees read instanced own guardedExport rfl (guarded_fits read instanced own)
    delayed_supported claim

-- A child of another signature does not link: its claim is not a bit.
example : ¬ Supported vocabulary (twiceWith guardedLinked (alone Sources.child)) := by
  decide +kernel

/-- A child of the signature of `guarded` that checks nothing. -/
def unguarded : Description :=
  described [proverBit, verifier] .bool (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .shared (.call .bool 1 [] [4, 0]),
      .shared (.compute unit (.tuple []))]
    [1, 0, 0] (naturals := 1) (slots := [holds.signature, equal.signature]) (output := .bool)

def unguardedLinked : ResolvedDescription :=
  .mk unguarded 1 [] [] [(holdsCode, []), (equalCode, [])] [] []

/-- The decision of a linked parent at two naturals, a claim and a wire. -/
abbrev decided (parent : ResolvedDescription) (claim wire : Val I.carrier) :
    Option (Val I.carrier) :=
  answeredBy I noAnswers (linkedDecision I parent [2, 7] claim wire)

/-- A wire of a child: the said bit and the drawn bit. -/
abbrev wire (said bit : Bool) : Val I.carrier := .tuple [.bool said, .bool bit]

-- Two children that check: the first passes at a true claim and gives whether the claim is its
-- bit; the second is asked at that, and the output claim is whether that is its bit.
example : decided (twiceWith guardedLinked guardedLinked) (.bool true)
    (.tuple [wire false true, wire true false]) = some (.bool false) := rfl
example : decided (twiceWith guardedLinked guardedLinked) (.bool true)
    (.tuple [wire false true, wire true true]) = some (.bool true) := rfl
-- The first gives false, which the second refuses.
example : decided (twiceWith guardedLinked guardedLinked) (.bool true)
    (.tuple [wire true false, wire true true]) = none := rfl
-- A false claim: the first refuses.
example : decided (twiceWith guardedLinked guardedLinked) (.bool false)
    (.tuple [wire true false, wire true true]) = none := rfl
-- The two slots are told apart: a child that checks nothing in the first slot passes a false
-- claim on, and in the second slot it passes what the first gives.
example : decided (twiceWith unguardedLinked guardedLinked) (.bool false)
    (.tuple [wire true false, wire true true]) = some (.bool true) := rfl
example : decided (twiceWith guardedLinked unguardedLinked) (.bool false)
    (.tuple [wire true false, wire true true]) = none := rfl
example : decided (twiceWith guardedLinked unguardedLinked) (.bool true)
    (.tuple [wire true false, wire true true]) = some (.bool false) := rfl
-- A call and then a coin: the wire with the coin is read whatever the claim, and the decision
-- is the child's.
example : decided (delayedWith guardedLinked) (.bool true)
    (.tuple [wire true false, .bool true]) = some (.bool false) := rfl
example : decided (delayedWith guardedLinked) (.bool false)
    (.tuple [wire true false, .bool true]) = none := rfl

/-! ## A parent that loops over its child -/

/-- A parent whose verifier calls its child a round after another, as many rounds as its own
natural, each round at the output claim of the one before; its output claim is the last. -/
def looped : Description :=
  described [proverBit, verifier] .bool
    (.tuple [.sequence (.tuple [.tuple [.bool, .bool]]) (.parameter 0)])
    [.loop (.parameter 0) [⟨.everyone, .bool, 2⟩] []
        (.mk [.invoke 0 [.parameter 0] [0, 1] 0 [2, 1] .bool [unit, unit] (.tuple [.bool, .bool])]
          [2]),
      .shared (.compute unit (.tuple []))] [2, 0, 0]
    (naturals := 1) (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with a child, with one natural of its instance, which is the child's. -/
def loopedWith (child : ResolvedDescription) : ResolvedDescription :=
  .mk looped 1 [] [] [] [] [(child, [.parameter 0])]

/-- The call of the child in the verifier's loop. -/
def loopedCall : Local :=
  .invoke 0 [.parameter 0] [0, 1] 0 [1] [false, true] .bool (.tuple [.bool, .bool]) [unit]

/-- The call of the child in the reader's loop. -/
def loopedShown : Local :=
  .invoke 0 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []

def loopedView : View := ⟨[unit, .bool], .mk
  [.loop (.parameter 0) [(.bool, 1)] [] (.mk [loopedCall] [1]),
    .shared (.compute unit (.tuple []))] [2, 0]⟩

def loopedReader : View := ⟨[.bool], .mk
  [.loop (.parameter 0) [(.bool, 0)] [] (.mk [loopedShown] [0]),
    .shared (.compute unit (.tuple []))] [2]⟩

theorem looped_view : looped.view [1] = .ok loopedView := rfl

theorem looped_reader : looped.view [] = .ok loopedReader := rfl

/-- The state of the loop to each fold: the claim carried. -/
def carriedClaim : Frame I (Val I.carrier) := ⟨fun claim => [claim], fun claim => [claim]⟩

section Looped

variable (child : Exported vocabulary)
  (signed : child.description.source.signature = guarded.signature)

/-- The round of the loop, of any child: the child at the claim carried. -/
def loopedRound : Part I Message (Val I.carrier × Val I.carrier) (Val I.carrier)
    ((Val I.carrier × Val I.carrier) × Val I.carrier) :=
  (child.detailed I read noAnswers [instanced, own]).inFrame (fun held => held.2)
    fun frame packet _ => (frame, packet)

/-- The part of the loop, of any child: the rounds of the child in turn, each at the output
claim that the run of the one before returned. -/
def loopedRounds := loopPart (fun _ => loopedRound read instanced own child)
  (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
  (fun after => (after.1.1, outputOf after.2)) id own

include signed in
/-- **The loop of the parent follows the rounds of its child**, the child a variable, at a
symbolic count of rounds. -/
theorem looped_loop (fits : Fits read child [instanced, own]) (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim)
      [.loop (.parameter 0) [(.bool, 1)] [] (.mk [loopedCall] [1])]
      [.loop (.parameter 0) [(.bool, 0)] [] (.mk [loopedShown] [0])]
      (loopedRounds read instanced own child)
      (loopNext (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
        (fun after => (after.1.1, outputOf after.2)) id own)
      (fun frame transcript => [loopWire (fun _ _ packet => [wireOf packet])
        (fun _ frame packet => (frame, packet)) (fun after => (after.1.1, outputOf after.2)) id
        own frame transcript]) claim := by
  refine FollowsAt.loop
    (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start carriedClaim
    ((start.carried carriedClaim).called 1) (.parameter 0) [(.bool, 1)] [(.bool, 0)]
    [loopedCall] [loopedShown] [1] [0] own (fun _ => loopedRound read instanced own child)
    (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
    (fun after => (after.1.1, outputOf after.2)) id (fun _ _ => True) claim
    ?_ ?_ rfl rfl rfl trivial ?_ ?_
  · show sized [own, 0, 1] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · show sized [own] [] (Size.parameter 0) = .ok own
    simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
  · intro round held _ _
    exact FollowsAt.linked
      ((siteOf I read noAnswers (loopedWith child.description) [instanced, own]).atRound own
        round)
      (start.carried carriedClaim) looped 1 [] [] [] [] [(child.description, [.parameter 0])]
      [instanced, own] rfl rfl (by simp)
      0 [.parameter 0] [0, 1] 0 [1] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] child [.parameter 0]
      [instanced] [own] (fun held => held.2) (claim, held) rfl (sized_parameters [instanced])
      (by
        rw [signed]
        show List.mapM (sized [own, 0, 1] [round, own - round - 1])
          [Size.parameter 0, Size.parameter (1 + 0), Size.parameter (1 + 1)] = .ok [own, 0, 1]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter]
        rfl)
      (by
        show List.mapM (sized [own] [round, own - round - 1]) [Size.parameter 0] = .ok [own]
        simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter])
      (by rw [signed]; rfl) (by rw [signed]; rfl) rfl fits.1 (fits.2 held)
  · intro round held path packet _ _ _
    exact ⟨outputOf packet, rfl, rfl, rfl, trivial⟩

/-- The part of the parent, of any child: the rounds, and nothing more. -/
def loopedPart :=
  (loopedRounds read instanced own child).seq
    (loopNext (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
      (fun after => (after.1.1, outputOf after.2)) id own)
    (valuePart fun _ => givenHearing (some (.tuple [])))

include signed in
/-- **The steps of the parent follow its part**, the child a variable. -/
theorem looped_follows (fits : Fits read child [instanced, own]) (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers (loopedWith child.description) [instanced, own]) start
      (start.looped carriedClaim).with loopedView.body.steps loopedReader.body.steps
      (loopedPart read instanced own child)
      (fun claim transcript =>
        (loopNext (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
          (fun after => (after.1.1, outputOf after.2)) id own claim transcript.1, transcript.2))
      (fun claim transcript => [loopWire (fun _ _ packet => [wireOf packet])
        (fun _ frame packet => (frame, packet)) (fun after => (after.1.1, outputOf after.2)) id
        own claim transcript.1] ++ []) claim := by
  have computed : ∀ frame, FollowsAt
      (siteOf I read noAnswers (loopedWith child.description) [instanced, own])
      (start.looped carriedClaim) (start.looped carriedClaim).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun _ => givenHearing (some (.tuple []))) (fun frame value => (frame, value))
      (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ (start.looped carriedClaim) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact (looped_loop read instanced own child signed fits claim).seq fun _ _ _ => computed _

include signed in
/-- **The parent's detailed interaction agrees with the rounds of its child**, the child a
variable and the count of rounds symbolic: it accepts where every round accepts at the output
claim that the run of the one before returned, and its output claim is the last. -/
theorem looped_agrees (fits : Fits read child [instanced, own])
    (supported : Supported vocabulary (loopedWith child.description)) (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers ⟨loopedWith child.description, supported⟩
        [instanced, own]).AgreeAt
      claim ((loopedPart read instanced own child).observed
        (fun claim transcript =>
          (loopNext (fun _ frame packet => (frame, packet)) (fun _ _ packet => [wireOf packet])
            (fun after => (after.1.1, outputOf after.2)) id own claim transcript.1,
            transcript.2))
        fun after => after.1.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨loopedWith child.description, supported⟩) (sizes := [instanced, own])
    looped_view looped_reader rfl (looped_follows read instanced own child signed fits claim)
    rfl rfl rfl (output := fun after => after.1.1.2) (kept := fun after => [after.2])
    (fun _ => rfl) (fun _ => rfl) rfl (gives := fun after => after.1.1.2) (fun _ => rfl))

end Looped

theorem looped_supported : Supported vocabulary (loopedWith guardedLinked) := by
  decide +kernel

example (claim : Val I.carrier) :=
  looped_agrees read instanced own guardedExport rfl (guarded_fits read instanced own)
    looped_supported claim

/-- The decision of the parent linked with the child in hand, at a count of rounds. -/
abbrev rounded (count : Nat) (claim : Val I.carrier) (rounds : List (Val I.carrier)) :
    Option (Val I.carrier) :=
  answeredBy I noAnswers (linkedDecision I (loopedWith guardedLinked) [2, count] claim
    (.tuple [.sequence (rounds.map fun round => .tuple [round]).toArray]))

-- Each round is asked at the output claim of the one before: the first gives whether the claim
-- is its bit, and the second whether that is its bit.
example : rounded 2 (.bool true) [wire false true, wire true true] = some (.bool true) := rfl
example : rounded 2 (.bool true) [wire false true, wire true false] = some (.bool false) := rfl
-- The first round gives false, which the second refuses.
example : rounded 2 (.bool true) [wire true false, wire true true] = none := rfl
-- No round: the claim is the output claim.
example : rounded 0 (.bool false) [] = some (.bool false) := rfl
-- Fewer rounds on the wire than the count.
example : rounded 3 (.bool true) [wire false true, wire true true] = none := rfl

/-! ## Controls of what the rule of a call asks of a child -/

/-- A place and a bench that are no linked description's: what fills the place of the child
returns one value at once, and the reader's child gives one output claim. -/
def stubSite (returned selected : Val I.carrier) : Site I Message where
  place :=
    { environment := ⟨[], [], []⟩
      child := fun _ _ => some fun _ _ => pure returned
      naturals := []
      addresses := 0 }
  bench := ⟨[], ⟨[], [], []⟩, [fun _ _ _ => pure selected]⟩
  indices := []
  read := read
  answers := noAnswers

/-- The part of that child: nothing is heard, its transcript is the value returned, and it
accepts with one output claim. -/
def stubPart (returned selected : Val I.carrier) :
    Part I Message (Val I.carrier) (Val I.carrier) (Val I.carrier) where
  hearing _ := .done returned
  accepts _ _ output := output = selected

/-- A call that keeps no result, in the view of a group and of no role. -/
def stubCall : Local := .invoke 0 [] [] 0 [] [] .bool unit []

/-- **Without the output claim selected, a call does not follow its child**: where the child's
decision gives another output claim than its run returned, the reader holds the decision's and
the group the run's, which no one frame after the call is. -/
example (claim : Val I.carrier) :
    ¬ FollowsAt (stubSite read (.tuple [.tuple [], .bool true, .tuple []]) (.bool false))
      start (start.called 0) [stubCall] [stubCall]
      ((stubPart (.tuple [.tuple [], .bool true, .tuple []]) (.bool false)).inFrame id
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) claim := by
  intro follows
  obtain ⟨_, -, -, reads⟩ := Hearing.InStep.endAt follows [] rfl
  have taken := (reads [] [] (1, [.bool false, .tuple [], claim])).mp rfl
  exact absurd taken.2 (by simp [Frame.called, start, outputOf, wireOf])

/-- **Without the shape of the packet, a call does not follow its child**: where what fills the
place of the child returns a value that is no packet, the group's run ends with no value while
the child's hearing ends with one. -/
example (claim : Val I.carrier) :
    ¬ FollowsAt (stubSite read (.tuple []) (.bool true)) start (start.called 0) [stubCall]
      [stubCall]
      ((stubPart (.tuple []) (.bool true)).inFrame id fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read (.tuple []) (.bool true)).place [stubCall] [] (start.live claim)) =
      .reject := hearingOfBy_exit read .fault
  have ended : (Hearing.reject : Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      (List (Val I.carrier) × List (Val I.carrier))).advance [] = some (.done _) :=
    rejected ▸ reached
  cases ended

end DemonstrandumTests.Source.Follows
