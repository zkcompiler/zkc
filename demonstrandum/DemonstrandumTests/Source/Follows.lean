module

public import Demonstrandum.Source.Follows.Call
public import Demonstrandum.Source.Follows.Fixed
public import Demonstrandum.Source.Follows.Steps
public import DemonstrandumTests.Support.Claims
public import DemonstrandumTests.Support.Sources

/-!
Steps that follow a part, on descriptions written by hand.

A parent of children that are variables, at any reader and whatever is kept of what is heard: it
has two children in two slots, the second called at the output claim of the first, each linked at
a leading size and called at a size. The rules ask of a child its signature, and at the claims
that it is called at (`Fits`) that the output claim accepted is the one that the run returned,
that its decision asks only what is kept, and that one result is returned. At answers fixed
beforehand the middle one holds of every child (`fits_fixed`).

The decisions of two parents are then computed at a child in hand, on wires that they accept and
refuse: of the parent of two children, with a second child that checks nothing in either slot,
and of a parent that draws a bit after its child. The verifier of the child in hand hears a bit
and draws a bit, every role computes by a call whether the claim is the drawn bit, and its
decision is told a check of the claim; it has a natural of its own and one of its instance.
Controls: a child of another signature does not link; and at a place that is not a linked
description's, a call that names a player that is no role faults, and a call does not follow a
child whose decision gives another output claim than its run, or whose run returns a value that
is no packet.
-/

namespace DemonstrandumTests.Source.Follows

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp

@[expose] public section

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

variable {Inner Message Kept : Type} (read : Reader I Inner)
  (keeping : Keeping I Inner Message Kept) (instanced own : Nat)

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

theorem twice_view : twice.view [1] = .ok twiceView := by rfl

theorem twice_reader : twice.view [] = .ok twiceReader := by rfl

/-- The part of the parent, of any two children: the first at the claim, the second at the
output claim that the first run returned, and nothing more. -/
def twicePart
    (first second : Part I Message (AtKept I Kept) (AtKept I Kept) (AtKept I Kept)) :
    Part I Message (AtKept I Kept) (AtKept I Kept × AtKept I Kept × AtKept I Kept)
      (((AtKept I Kept × AtKept I Kept) × AtKept I Kept) × AtKept I Kept) :=
  (first.inFrame id fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    ((second.inFrame (fun frame => claimAfter frame.2) fun frame packet _ => (frame, packet)).seq
      (fun frame packet => (frame, packet))
      (valuePart fun frame => givenHearing (some (.tuple [], frame.2.2))))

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

/-! ## The parent of two, with the children variables -/

section Opaque

/-- What the rules ask of a child at its sizes and a claim: that the output claim accepted is the
one that its run returned, that its decision asks only what is kept, and that one result is
returned. -/
structure Fits (child : Exported vocabulary) (sizes : List Nat) (claim : AtKept I Kept) :
    Prop where
  /-- The output claim accepted is the run's. -/
  selected : Selecting (child.detailedAt I read keeping sizes) claimAfter claim
  /-- The decision asks only what is kept. -/
  settled : child.SettledAt I read keeping sizes claim
  /-- One result is returned. -/
  shaped : ∀ path packet, ((child.detailedAt I read keeping sizes).hearing claim).advance path =
      some (.done packet) →
    ∃ fields returned kept, packet.1 = .tuple [fields, returned, .tuple kept] ∧ kept.length = 1

/-- **At answers fixed beforehand a child fits by what its interaction at values does**: that its
decision asks only what is kept is nothing to show. -/
theorem fits_fixed {child : Exported vocabulary} {sizes : List Nat} {claim : AtKept I Unit}
    (answers : QueryImpl (Asks I) Id) (values : Reader I Message)
    (selected : (child.detailed I values answers sizes).Selects fun _ packet => outputOf packet)
    (shaped : ∀ path packet, ((child.detailed I values answers sizes).hearing claim.1).advance
        path = some (.done packet) →
      ∃ fields returned kept, packet = .tuple [fields, returned, .tuple kept] ∧
        kept.length = 1) :
    Fits values (fixedAnswers Message answers) child sizes claim where
  selected := Exported.selects_fixed values answers child sizes selected claim
  settled path packet _ := by
    rw [judgedBy_fixedAnswers]
    exact Option.some_ne_none _
  shaped path packet reached :=
    shaped path packet.1 (Exported.reached_fixed values answers child sizes reached).1

variable (first second : Exported vocabulary)
  (signedFirst : first.description.source.signature = guarded.signature)
  (signedSecond : second.description.source.signature = guarded.signature)

include signedFirst signedSecond in
/-- **The steps of the parent of two children follow its part, with the children variables.**
The first is taken at the size three and the parent's own natural, the second at the parent's
two naturals. The second is asked to fit at the claims alone that a run of the first gives. -/
theorem twice_follows (claim : AtKept I Kept) (fitsFirst : Fits read keeping first [3, own] claim)
    (fitsSecond : ∀ path packet, ((first.detailedAt I read keeping [3, own]).hearing
        claim).advance path = some (.done packet) →
      Fits read keeping second [instanced, own] (claimAfter packet)) :
    FollowsAt (siteOf I read keeping (twiceWith first.description second.description)
        [instanced, own]) start
      ((start.called 1).called 1).with twiceView.body.steps twiceReader.body.steps
      (twicePart (first.detailedAt I read keeping [3, own])
        (second.detailedAt I read keeping [instanced, own]))
      (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
      (fun _ transcript => [wireOf transcript.1.1] ++ ([wireOf transcript.2.1.1] ++ [])) claim := by
  have one := FollowsAt.linked
    (siteOf I read keeping (twiceWith first.description second.description) [instanced, own])
    start twice 1 [] [] [] []
    [(first.description, [.literal 3]), (second.description, [.parameter 0])] [instanced, own]
    rfl rfl rfl
    0 [.parameter 0] [0, 1] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] first [.literal 3] [3] [own]
    Prod.fst
    claim rfl (sized_literals _ _ [3]) (sized_parameters [own]) rfl
    (by rw [signedFirst]; rfl) (by rw [signedFirst]; rfl)
    (by rw [signedFirst]; rfl) rfl fitsFirst.selected fitsFirst.settled fitsFirst.shaped
  have two : ∀ packet, Fits read keeping second [instanced, own] (claimAfter packet) → FollowsAt
      (siteOf I read keeping (twiceWith first.description second.description) [instanced, own])
      (start.called 1) ((start.called 1).called 1)
      [.invoke 1 [.parameter 0] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]]
      [.invoke 1 [.parameter 0] [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []]
      ((second.detailedAt I read keeping [instanced, own]).inFrame
        (fun frame => claimAfter frame.2) fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet.1]) (claim, packet) :=
    fun packet fits => FollowsAt.linked
      (siteOf I read keeping (twiceWith first.description second.description) [instanced, own])
      (start.called 1) twice 1 [] [] [] []
      [(first.description, [.literal 3]), (second.description, [.parameter 0])] [instanced, own]
      rfl rfl rfl
      1 [.parameter 0] [0, 1] 1 [3] [false, true] .bool (.tuple [.bool, .bool]) [unit]
      [0, 1] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] second [.parameter 0]
      [instanced] [own] (fun frame => outputOf frame.2.1) (claim, packet) rfl
      (sized_parameters [instanced]) (sized_parameters [own]) rfl
      (by rw [signedSecond]; rfl) (by rw [signedSecond]; rfl) (by rw [signedSecond]; rfl) rfl
      fits.selected fits.settled fits.shaped
  have computed : ∀ frame, FollowsAt
      (siteOf I read keeping (twiceWith first.description second.description) [instanced, own])
      ((start.called 1).called 1) ((start.called 1).called 1).with
      [.shared (.compute unit (.tuple []))] [.shared (.compute unit (.tuple []))]
      (valuePart fun frame => givenHearing (some (.tuple [], frame.2.2)))
      (fun frame value => (frame, value)) (fun _ _ => []) frame :=
    fun frame => FollowsAt.shared _ ((start.called 1).called 1) (.compute unit (.tuple []))
      (.compute unit (.tuple [])) (fun _ => some (.tuple [])) frame rfl rfl
  exact one.seq fun path packet reached =>
    (two packet (fitsSecond path packet reached)).seq fun _ _ _ => computed _

include signedFirst signedSecond in
/-- **The parent's interaction agrees with its part**, the children variables: it accepts where
the first child accepts at the claim and the second accepts at the output claim that the first
run returned, and its output claim is the one that the second run returned, with what is kept
there. -/
theorem twice_agrees (claim : AtKept I Kept) (fitsFirst : Fits read keeping first [3, own] claim)
    (fitsSecond : ∀ path packet, ((first.detailedAt I read keeping [3, own]).hearing
        claim).advance path = some (.done packet) →
      Fits read keeping second [instanced, own] (claimAfter packet))
    (supported : Supported vocabulary (twiceWith first.description second.description)) :
    (Exported.detailedAt I read keeping
        ⟨twiceWith first.description second.description, supported⟩ [instanced, own]).AgreeAt
      claim ((twicePart (first.detailedAt I read keeping [3, own])
          (second.detailedAt I read keeping [instanced, own])).observed
        (fun claim transcript => (((claim, transcript.1), transcript.2.1), transcript.2.2))
        fun after => (outputOf after.1.2.1, after.2.2)) :=
  Exported.detailedAt_agreeAt
    (next := fun claim (transcript : AtKept I Kept × AtKept I Kept × AtKept I Kept) =>
      (((claim, transcript.1), transcript.2.1), transcript.2.2))
    (keepsAt := fun after => after.2.2) (givesAt := fun after => outputOf after.1.2.1)
    (by rintro _ _ rfl; rfl)
    (FollowsAt.exported
    (exported := ⟨twiceWith first.description second.description, supported⟩)
    (sizes := [instanced, own]) twice_view twice_reader rfl
    (twice_follows read keeping instanced own first second signedFirst signedSecond claim
      fitsFirst fitsSecond) rfl rfl rfl rfl
    (output := fun after => outputOf after.1.2.1)
    (kept := fun after => [after.2.1]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.2.1) (fun _ => rfl))

end Opaque

/-! ## The parents at the child in hand -/

-- The child in hand links in both parents.
example : Supported vocabulary (twiceWith guardedLinked guardedLinked) := by decide +kernel
example : Supported vocabulary (delayedWith guardedLinked) := by decide +kernel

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

/-! ## Controls of what the rule of a call asks of a child -/

/-- A place and a bench that are no linked description's: what fills the place of the child
returns one value at once, and the reader's child gives one output claim. -/
def stubSite (returned selected : Val I.carrier) : Site I Inner Message Kept where
  place :=
    { environment := ⟨[], [], []⟩
      child := fun _ _ => some fun _ _ => pure returned
      naturals := []
      addresses := [] }
  bench := ⟨[], ⟨[], [], []⟩, [fun _ _ _ => pure selected]⟩
  indices := []
  read := read
  keeping := keeping

/-- The part of that child: nothing is heard, its transcript is the value returned, and it
accepts with one output claim. What is kept stays. -/
def stubPart (returned selected : Val I.carrier) :
    Part I Message (AtKept I Kept) (AtKept I Kept) (AtKept I Kept) where
  hearing claim := .done (returned, claim.2)
  accepts _ packet output := output = (selected, packet.2)

-- A call that names a player that is no role of the description faults.
example (returned selected : Val I.carrier) :
    (stubSite read keeping returned selected).place.call [] [] 0 [] [0] [] = exit .fault := rfl

/-- A call that keeps no result, in the view of a group and of no role. -/
def stubCall : Local := .invoke 0 [] [] 0 [] [] .bool unit []

/-- **Without the output claim selected, a call does not follow its child**: where the child's
decision gives another output claim than its run returned, the reader holds the decision's and
the group the run's, which no one frame after the call is. -/
example (claim : AtKept I Kept) :
    ¬ FollowsAt (stubSite read keeping (.tuple [.tuple [], .bool true, .tuple []]) (.bool false))
      start (start.called 0) [stubCall] [stubCall]
      ((stubPart (.tuple [.tuple [], .bool true, .tuple []]) (.bool false)).inFrame id
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet.1]) claim := by
  intro follows
  obtain ⟨_, -, -, reads⟩ := Hearing.InStep.endAt follows [] rfl
  have taken := ((reads [] []).iff (1, [.bool false, .tuple [], claim.1])).mp rfl
  exact absurd taken.2 (by simp [Frame.called, start, outputOf, wireOf])

/-- **Without the shape of the packet, a call does not follow its child**: where what fills the
place of the child returns a value that is no packet, the group's run ends with no value while
the child's hearing ends with one. -/
example (claim : AtKept I Kept) :
    ¬ FollowsAt (stubSite read keeping (.tuple []) (.bool true)) start (start.called 0) [stubCall]
      [stubCall]
      ((stubPart (.tuple []) (.bool true)).inFrame id fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet.1]) claim := by
  intro follows
  obtain ⟨_, reached, -⟩ := Hearing.InStep.endAt follows [] rfl
  have rejected : hearingOfBy I read (Local.runs
      (stubSite read keeping (.tuple []) (.bool true)).place [stubCall] [] (start.live claim)) =
      .reject := hearingOfBy_exit read .fault
  have ended := (congrArg (fun hearing => (keeping.hearing claim.2 hearing).advance [])
    rejected).symm.trans reached
  cases ended

end

end DemonstrandumTests.Source.Follows
