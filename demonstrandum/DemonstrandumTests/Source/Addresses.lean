module

public import Demonstrandum.Source.Addresses
public import DemonstrandumTests.Source.Follows

/-!
A run at other addresses, on descriptions written by hand.

A view with no private send runs alike at any addresses: at the verifier of a leaf, and at the
verifier of a parent whose call names its second and third roles, two levels closed one after
the other. Through the rule of a linked call: that parent, at the child in hand, follows the
child's detailed interaction, which is the child's at the addresses `0, 1`, and its detailed
interaction agrees with the part of the child and nothing more.

Controls. The view of a role that sends in private is not one with no private send, and neither
is a view whose call is not admitted. A call that names a player that is no role faults. A size
that reads past the naturals of its description, where an address would stand, is refused by
typing, so the place that keeps addresses apart gives no typed description another meaning.
That a role which sends in private runs otherwise at other addresses, and the verifier beside it
alike, is a walk of the two processes in the tests of the meaning of a description.
-/

namespace DemonstrandumTests.Source.Addresses

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
open DemonstrandumTests.Source.Follows OracleSpec OracleComp

@[expose] public section

/-! ## A leaf -/

/-- **The child's verifier runs alike at any addresses of its two roles**, at every list of
naturals before them. -/
theorem guarded_moved (sizes first second : List Nat) (one : first.length = 2)
    (two : second.length = 2) :
    guardedLinked.run I [1] (sizes ++ first) = guardedLinked.run I [1] (sizes ++ second) :=
  ResolvedDescription.run_moved guarded 1 [] [] [(holdsCode, []), (equalCode, [])] [] [] [1]
    (fun _ _ => false) (fun _ found => by cases found; rfl) (fun _ _ admitted => by cases admitted)
    sizes first second one two

-- At addresses in another order and at others altogether.
example (instanced own : Nat) :
    guardedLinked.run I [1] [instanced, own, 1, 0] =
      guardedLinked.run I [1] [instanced, own, 0, 1] :=
  guarded_moved [instanced, own] [1, 0] [0, 1] rfl rfl

example (instanced own : Nat) :
    guardedLinked.run I [1] [instanced, own, 7, 4] =
      guardedLinked.run I [1] [instanced, own, 0, 1] :=
  guarded_moved [instanced, own] [7, 4] [0, 1] rfl rfl

-- The level of a tree rests on no hole.
/--
info: 'Quod.Datum.ResolvedDescription.run_moved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.ResolvedDescription.run_moved

/-! ## A parent whose call names its second and third roles -/

/-- A parent of three roles, of which the first is idle: the second and the third play the
child, so the child is given the addresses of those two and not `0, 1`. Its output claim is
the child's. -/
def skipped : Description :=
  described [prover, proverBit, verifier] .bool (.tuple [.tuple [.bool, .bool]])
    [.invoke 0 [.parameter 0] [1, 2] 3 [1, 0] .bool [unit, unit] (.tuple [.bool, .bool]),
      .shared (.compute unit (.tuple []))] [3, 0, 0, 0]
    (naturals := 1) (protocols := [guarded.signature]) (output := .bool)

/-- The parent linked with the child in hand, with one natural of its instance, which is the
child's. -/
def skippedLinked : ResolvedDescription :=
  .mk skipped 1 [] [] [] [] [(guardedLinked, [.parameter 0])]

def skippedView : View := ⟨[unit, .bool], .mk
  [.invoke 0 [.parameter 0] [1, 2] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit],
    .shared (.compute unit (.tuple []))] [2, 0]⟩

def skippedReader : View := ⟨[.bool], .mk
  [.invoke 0 [.parameter 0] [1, 2] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [],
    .shared (.compute unit (.tuple []))] [1]⟩

theorem skipped_view : skipped.view [2] = .ok skippedView := rfl

theorem skipped_reader : skipped.view [] = .ok skippedReader := rfl

/-- The one call that the verifier's view makes. -/
def skippedCalls (protocol : Nat) (players : List Nat) : Bool :=
  protocol == 0 && players == [1, 2]

/-- **The parent's verifier runs alike at any addresses of its three roles**: its view has no
private send, and the child that it calls runs alike for the roles below. -/
theorem skipped_moved (sizes first second : List Nat) (one : first.length = 3)
    (two : second.length = 3) :
    skippedLinked.run I [2] (sizes ++ first) = skippedLinked.run I [2] (sizes ++ second) :=
  ResolvedDescription.run_moved skipped 1 [] [] [] [] [(guardedLinked, [.parameter 0])] [2]
    skippedCalls (fun _ found => by cases found; rfl)
    (fun protocol players admitted child leading found given one two oneCount twoCount => by
      simp only [skippedCalls, Bool.and_eq_true, beq_iff_eq] at admitted
      obtain ⟨rfl, rfl⟩ := admitted
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact guarded_moved given one two oneCount twoCount)
    sizes first second one two

example (instanced own : Nat) :
    skippedLinked.run I [2] [instanced, own, 2, 0, 1] =
      skippedLinked.run I [2] [instanced, own, 0, 1, 2] :=
  skipped_moved [instanced, own] [2, 0, 1] [0, 1, 2] rfl rfl

/-! ## Through the rule of a linked call -/

variable {Message : Type} (read : Reader I Message) (instanced own : Nat)

/-- **The parent's call follows the child's detailed interaction**, which is taken at the
addresses `0, 1` though the call gives the child the addresses `1, 2`. -/
theorem skipped_call (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers skippedLinked [instanced, own]) start
      (start.called 1)
      [.invoke 0 [.parameter 0] [1, 2] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]]
      [.invoke 0 [.parameter 0] [1, 2] 0 [] [false, false] .bool (.tuple [.bool, .bool]) []]
      ((guardedExport.detailed I read noAnswers [instanced, own]).inFrame id
        fun frame packet _ => (frame, packet))
      (fun frame packet => (frame, packet)) (fun _ packet => [wireOf packet]) claim :=
  FollowsAt.linked (siteOf I read noAnswers skippedLinked [instanced, own]) start
    skipped 1 [] [] [] [] [(guardedLinked, [.parameter 0])] [instanced, own] rfl rfl rfl
    0 [.parameter 0] [1, 2] 1 [0] [false, true] .bool (.tuple [.bool, .bool]) [unit]
    [1, 2] 0 [] [false, false] .bool (.tuple [.bool, .bool]) [] guardedExport [.parameter 0]
    [instanced] [own] id claim rfl (sized_parameters [instanced]) (sized_parameters [own]) rfl
    rfl (guarded_moved [instanced, own] [1, 2] [0, 1] rfl rfl) rfl rfl
    (guarded_selects read instanced own)
    fun path packet reached => guarded_shaped read instanced own claim path packet reached

/-- The part of the parent: the child at the claim, and nothing more. -/
def skippedPart :
    Part I Message (Val I.carrier) (Val I.carrier × Val I.carrier)
      ((Val I.carrier × Val I.carrier) × Val I.carrier) :=
  ((guardedExport.detailed I read noAnswers [instanced, own]).inFrame id
      fun frame packet _ => (frame, packet)).seq (fun frame packet => (frame, packet))
    (valuePart fun _ => givenHearing (some (.tuple [])))

/-- **The parent's steps follow its part.** -/
theorem skipped_follows (claim : Val I.carrier) :
    FollowsAt (siteOf I read noAnswers skippedLinked [instanced, own]) start
      (start.called 1).with skippedView.body.steps skippedReader.body.steps
      (skippedPart read instanced own)
      (fun claim transcript => ((claim, transcript.1), transcript.2))
      (fun _ transcript => [wireOf transcript.1] ++ []) claim :=
  (skipped_call read instanced own claim).seq fun _ _ _ =>
    FollowsAt.shared _ (start.called 1) (.compute unit (.tuple [])) (.compute unit (.tuple []))
      (fun _ => some (.tuple [])) _ rfl rfl

/-- **The parent's detailed interaction agrees with its part**: it accepts where the child
accepts at the claim, and its output claim is the one that the child's run returned. -/
theorem skipped_agrees (claim : Val I.carrier) :
    (Exported.detailed I read noAnswers ⟨skippedLinked, by decide +kernel⟩
        [instanced, own]).AgreeAt claim
      ((skippedPart read instanced own).observed
        (fun claim transcript => ((claim, transcript.1), transcript.2))
        fun after => outputOf after.1.2) :=
  Exported.detailed_agreeAt (FollowsAt.exported
    (exported := ⟨skippedLinked, by decide +kernel⟩) (sizes := [instanced, own])
    skipped_view skipped_reader rfl (skipped_follows read instanced own claim) rfl rfl rfl
    (output := fun after => outputOf after.1.2)
    (kept := fun after => [after.2]) (fun _ => rfl) (fun _ => rfl) rfl
    (gives := fun after => outputOf after.1.2) (fun _ => rfl))

/-! ## Controls -/

/-- A prover that sends to role 1 in private. -/
def talker : Role := ⟨false, .bool, unit, ⟨[], []⟩, [Core.send.key], [1]⟩

/-- A prover that hears from role 0 in private. -/
def listener : Role := ⟨false, unit, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- A message in private between two provers, and then the verifier draws. -/
def whisper : Description :=
  described [talker, listener, verifier] unit (.tuple [.bool])
    [.sendTo 0 1 .bool 2, .coin 2 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0, 0]

-- The description is typed, so each of its roles has a view.
example : whisper.typed = .ok () := by decide +kernel

/-- Whether the view of a group has no private send and no call. -/
def free (description : Description) (group : List Nat) : Bool :=
  match description.view group with
  | .ok view => Local.allChannelFree (fun _ _ => false) view.body.steps
  | .error _ => false

-- The sender and the receiver of the message in private read addresses; the verifier beside
-- them does not.
example : free whisper [0] = false := by decide +kernel
example : free whisper [1] = false := by decide +kernel
example : free whisper [2] = true := by decide +kernel

-- A view whose call is not admitted is not one that reads no address: the parent's verifier,
-- where no call is admitted, and where another call is.
example : free skipped [2] = false := by decide +kernel
example : Local.allChannelFree (fun protocol players => protocol == 0 && players == [0, 1])
    skippedView.body.steps = false := by decide +kernel
example : Local.allChannelFree skippedCalls skippedView.body.steps = true := by decide +kernel

-- A call that names a player that is no role of the description faults.
example (returned selected : Val I.carrier) :
    (stubSite read returned selected).place.call [] [] 0 [] [0] [] = exit .fault := rfl

/-- The rounds of `rounds`, as many as the parameter after the one natural, where the address
of the first role would stand in the code. -/
def late : Description :=
  described [proverBit, verifier] unit (.tuple [.sequence (.tuple [.bool, .bool]) (.parameter 0)])
    [.loop (.parameter 1) [] [] (.mk [.send 0 .bool 1, .coin 1 .bool] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)

-- Typing refuses the bound that reads past the naturals, and so no group has a view of it; the
-- same rounds at the natural of the description are typed.
example : late.typed = .error (.scope "bound") := by decide +kernel
example : (late.view [1] matches .error _) = true := by decide +kernel
example : rounds.typed = .ok () := by decide +kernel

end

end DemonstrandumTests.Source.Addresses
