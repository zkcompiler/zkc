module

public import Quod.Description.Linked
public import Demonstrandum.Bridge.Reading

/-!
# The hearing of a hearer

The public verifier of a description is heard by a fold of its hearer (`Hears.hearing`): no
program is generated and no code is run. A heard value is a message read at the type of the
step's node, evaluated at the naturals, and a message that does not read is a rejection; a
drawn value is a coin of the node's type; a node that does not stand at the naturals (a type
that the vocabulary does not admit there) is a rejection; a branch follows the arm that the subject selects and binds the case of
that arm with the arm's transcript; a loop hears its body at each of its rounds and binds the
sequence of the rounds' transcripts; a call is the hearing of the linked child's hearer at its
naturals and its claim where the caller holds it. The transcript of a block is the tuple of
what its steps bind, so the hearing ends with the transcript, not wrapped in an option: every
end with no transcript is a rejection.

The walk is written once for every kind of message: where a value of a ground type is heard,
it asks a reader for the typed value that the message is, and keeps it in the universal form.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The hearing of a linked child's hearer at its naturals (the instance's, then the
description's own), and at its claim where the caller gives it. -/
abbrev ChildHearing (Message : Type) :=
  List Nat → Option (Val I.carrier) → Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier)

/-- Where a hearer is heard: the reader of messages, the naturals of the description, its
families at the naturals of its instance, and the hearing of each linked child's hearer, in the
order of the protocol slots. -/
structure Place (Message : Type) where
  read : Reader I Message
  naturals : List Nat
  families : List (List Nat → GroundTy)
  children : List (ChildHearing I Message)

variable {I} {Message : Type}

/-- The node of an operation of no argument at a key and statics, where a hearer's step stands:
the operation that the interpreter performs there (`Demonstrandum.evalOperation`), or none where
it ends there instead (a size out of scope, an operation that the vocabulary does not admit). -/
def nodeAt (place : Place I Message) (indices : List Nat) (key : OperationKey)
    (statics : StaticArgs) : Option (Operation I) :=
  match (do
      let sizes ← statics.naturals.mapM (sized place.naturals indices)
      Operation.ofValues I key sizes
        (statics.families.map (·.eval place.naturals place.families indices)) [] :
      Except Ending (Operation I)) with
  | .ok operation => some operation
  | .error _ => none

/-- A value heard or drawn at a node, in the universal form: the reading of the node as a
hearing (`Demonstrandum.hearingAtBy`), where a message that does not read at the node's
type is a rejection; a rejection where the node does not stand. -/
def heardAt (place : Place I Message) (indices : List Nat) (key : OperationKey)
    (statics : StaticArgs) : Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  match nodeAt place indices key statics with
  | some operation =>
    hearingAtBy I place.read operation fun reply => .done (encode I.carrier _ reply)
  | none => .reject

/-- The arm of `count` arms that a subject selects in a branch of a form, and the values in the
arm: the first arm for false and the second for true; the arm of a natural, and the last arm
for the rest; the arm of the case of a variant, which binds its payload. None where the
subject has no shape of the form. It is the selection of the interpreter's branch
(`Demonstrandum.branchMeaning`). -/
def selected {carrier : Key → Type} (form : BranchForm) (subject : Option (Val carrier))
    (count : Nat) (values : List (Val carrier)) : Option (Nat × List (Val carrier)) :=
  match form, subject with
  | .boolean, some (.bool false) => some (0, values)
  | .boolean, some (.bool true) => some (1, values)
  | .natural, some (.nat chosen) => some (min chosen (count - 1), values)
  | .variant, some (.inject position payload) => some (position, payload :: values)
  | _, _ => none

mutual

/-- The hearing of a step of a hearer: the values after it, its value first. -/
def Hears.hearingOne (place : Place I Message) :
    Hears → List Nat → List (Val I.carrier) →
      Hearing Message (CoinTypeOf v) (CoinOf I) (List (Val I.carrier))
  | .hear type, indices, values =>
    (heardAt place indices Core.receive.key ⟨[], [type]⟩).bind fun value =>
      .done (value :: values)
  | .hearHandle kind statics, indices, values =>
    (heardAt place indices (.ofKind kind .receive) statics).bind fun value =>
      .done (value :: values)
  | .draw type, indices, values =>
    (heardAt place indices Core.coin.key ⟨[], [type]⟩).bind fun value =>
      .done (value :: values)
  | .branch form subject arms, indices, values =>
    match selected form values[subject]? arms.length values with
    | some (index, bound) =>
      (Hears.arm place arms index indices bound).bind fun wire =>
        .done (.inject index (.tuple wire) :: values)
    | none => .reject
  | .loop bound body, indices, values =>
    match sized place.naturals indices bound with
    | .ok count =>
      (rounds (m := Hearing Message (CoinTypeOf v) (CoinOf I)) count
          (ι := fun _ => Val I.carrier)
          (fun round (_ : Unit) =>
            (Hears.hearings place body (round.val :: (count - round.val - 1) :: indices)
                values).bind fun after =>
              .done ((), .tuple (after.take body.length).reverse)) ()).bind fun result =>
        .done (.sequence (Array.ofFn result.2) :: values)
    | .error _ => .reject
  | .call protocol naturals _ claim _, indices, values =>
    match place.children[protocol]?, naturals.mapM (sized place.naturals indices) with
    | some hearing, .ok sizes =>
      (hearing sizes (claim.bind fun position => values[position]?)).bind fun transcript =>
        .done (transcript :: values)
    | _, _ => .reject

/-- The hearing of steps in order: the values after them, the latest first. -/
def Hears.hearings (place : Place I Message) :
    List Hears → List Nat → List (Val I.carrier) →
      Hearing Message (CoinTypeOf v) (CoinOf I) (List (Val I.carrier))
  | [], _, values => .done values
  | step :: rest, indices, values =>
    (Hears.hearingOne place step indices values).bind fun after =>
      Hears.hearings place rest indices after

/-- The hearing of the arm at a position: its transcript's entries, in order. -/
def Hears.arm (place : Place I Message) :
    List (List Hears) → Nat → List Nat → List (Val I.carrier) →
      Hearing Message (CoinTypeOf v) (CoinOf I) (List (Val I.carrier))
  | [], _, _, _ => .reject
  | block :: _, 0, indices, values =>
    (Hears.hearings place block indices values).bind fun after =>
      .done (after.take block.length).reverse
  | _ :: rest, index + 1, indices, values => Hears.arm place rest index indices values

end

/-- **The hearing**, a fold of a hearer: at its claim where it is given, the tuple of what it
heard and drew, the transcript. -/
def Hears.hearing (place : Place I Message) (steps : List Hears)
    (claim : Option (Val I.carrier)) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  (Hears.hearings place steps [] claim.toList).map fun after =>
    .tuple (after.take steps.length).reverse

/-! ## The hearing of a linked description -/

variable (I) in
mutual

/-- The hearing of the public verifier of a linked description, at its naturals (the
instance's, then the description's own) and its claim where it is given: the hearing of its
hearer, where each call hears the linked child's hearer. A description with no hearer, which
is outside the class, rejects. -/
def linkedHearing (read : Reader I Message) : ResolvedDescription → ChildHearing I Message
  | .mk d n families _ _ _ protocols => fun given claim =>
    let own := given.take n
    let place : Place I Message :=
      ⟨read, given.drop n, families.map (Ty.family own [] []), linkedHearings read own protocols⟩
    match d.hearer with
    | .ok steps => Hears.hearing place steps claim
    | .error _ => .reject

/-- The hearings of the linked children, each with its leading naturals at the naturals of the
instance that links it. -/
def linkedHearings (read : Reader I Message) (own : List Nat) :
    List (ResolvedDescription × List Size) → List (ChildHearing I Message)
  | [] => []
  | (child, leading) :: rest =>
    (fun given claim =>
      match leading.mapM (sized own []) with
      | .ok sizes => linkedHearing read child (sizes ++ given) claim
      | .error _ => .reject) ::
      linkedHearings read own rest

end

/-- The number of naturals of a linked description: the instance's, then the description's
own. -/
def naturalsOf : ResolvedDescription → Nat
  | .mk d n _ _ _ _ _ => n + d.signature.naturals

/-- The ground type of the claim of a linked description at its naturals (the instance's,
then the description's own). -/
def claimType : ResolvedDescription → List Nat → GroundTy
  | .mk d n families _ _ _ _, sizes =>
    d.signature.claim.eval (sizes.drop n) (families.map (Ty.family (sizes.take n) [] [])) []

variable (I) in
/-- **The hearing** of the public verifier of a linked description at its naturals and a
claim. -/
def publicHearing (read : Reader I Message) (root : ResolvedDescription) (sizes : List Nat)
    (claim : Val I.carrier) : Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) :=
  linkedHearing I read root sizes (some claim)

/-! ## The values heard

A hearer of heard values, handles and draws hears at most as many values as it has steps that
hear, and a draw hears none (`Hears.hearings_heardAtMost`); so does the public verifier of a
linked description with such a hearer (`publicHearing_heardAtMost`). A branch, a loop and a
call have no bound here. -/

/-- The values that a step of a hearer hears at most: one at a heard value or a handle, none at
a draw; none known at a branch, a loop or a call. -/
def Hears.heardBound : Hears → Option Nat
  | .hear _ => some 1
  | .hearHandle _ _ => some 1
  | .draw _ => some 0
  | .branch .. => none
  | .loop .. => none
  | .call .. => none

/-- The values that steps of a hearer hear at most, where each step has a bound. -/
def Hears.stepsBound : List Hears → Option Nat
  | [] => some 0
  | step :: rest => do
    let first ← Hears.heardBound step
    let others ← Hears.stepsBound rest
    pure (first + others)

/-- The values that the public verifier of a linked description hears at most, where its
hearer has a bound; a description with no hearer rejects and hears nothing. -/
def hearerBound : ResolvedDescription → Option Nat
  | .mk d _ _ _ _ _ _ =>
    match d.hearer with
    | .ok steps => Hears.stepsBound steps
    | .error _ => some 0

/-- The node of an operation at a key stands at that key. -/
theorem nodeAt_key {place : Place I Message} {indices : List Nat} {key : OperationKey}
    {statics : StaticArgs} {operation : Operation I}
    (found : nodeAt place indices key statics = some operation) :
    operation.declaration.key = key := by
  unfold nodeAt at found
  split at found
  · rename_i built
    cases found
    cases sizes : statics.naturals.mapM (sized place.naturals indices) with
    | error _ =>
      simp only [sizes, bind, Except.bind] at built
      cases built
    | ok sizes' =>
      simp only [sizes, bind, Except.bind] at built
      unfold Operation.ofValues at built
      split at built
      · cases built
      · rename_i declaration inScope
        split at built
        · split at built
          · cases built
            exact Vocabulary.operationInScope?_key inScope
          · cases built
        · cases built
  · cases found

/-- A value heard at a node hears at most one value where the node's key hears a value, and
none where it does not. -/
theorem heardAt_heardAtMost (place : Place I Message) (indices : List Nat) (key : OperationKey)
    (statics : StaticArgs) :
    (heardAt place indices key statics).heardAtMost (if Core.hearsValue key then 1 else 0) := by
  unfold heardAt
  split
  · rename_i operation found
    have bound := hearingAtBy_heardAtMost place.read operation
      (fun reply => .done (encode I.carrier _ reply)) 0 fun _ => trivial
    rwa [nodeAt_key found, Nat.zero_add] at bound
  · trivial

/-- A step of a hearer with a bound hears at most that bound. -/
theorem Hears.hearingOne_heardAtMost (place : Place I Message) (step : Hears) (bound : Nat)
    (found : Hears.heardBound step = some bound) (indices : List Nat)
    (values : List (Val I.carrier)) :
    (Hears.hearingOne place step indices values).heardAtMost bound := by
  cases step with
  | hear type =>
    cases found
    exact Hearing.heardAtMost_bind _ 0 (fun _ => by trivial) _ _
      (heardAt_heardAtMost place indices Core.receive.key _)
  | hearHandle kind statics =>
    cases found
    exact Hearing.heardAtMost_bind _ 0 (fun _ => by trivial) _ _
      (heardAt_heardAtMost place indices (.ofKind kind .receive) statics)
  | draw type =>
    cases found
    exact Hearing.heardAtMost_bind _ 0 (fun _ => by trivial) _ _
      (heardAt_heardAtMost place indices Core.coin.key _)
  | branch => cases found
  | loop => cases found
  | call => cases found

/-- **Steps of a hearer with a bound hear at most that bound.** -/
theorem Hears.hearings_heardAtMost (place : Place I Message) :
    (steps : List Hears) → (bound : Nat) → Hears.stepsBound steps = some bound →
    (indices : List Nat) → (values : List (Val I.carrier)) →
    (Hears.hearings place steps indices values).heardAtMost bound
  | [], _, _, _, _ => trivial
  | step :: rest, bound, found, indices, values => by
    simp only [Hears.stepsBound, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    obtain ⟨first, firstFound, others, othersFound, rfl⟩ := found
    rw [Hears.hearings]
    exact Hearing.heardAtMost_bind _ others
      (fun after => Hears.hearings_heardAtMost place rest others othersFound indices after) _
      first (Hears.hearingOne_heardAtMost place step first firstFound indices values)

/-- The hearing of steps of a hearer with a bound hears at most that bound. -/
theorem Hears.hearing_heardAtMost (place : Place I Message) (steps : List Hears) (bound : Nat)
    (found : Hears.stepsBound steps = some bound) (claim : Option (Val I.carrier)) :
    (Hears.hearing place steps claim).heardAtMost bound :=
  Hearing.heardAtMost_map _ _ _ (Hears.hearings_heardAtMost place steps bound found [] _)

/-- **The public verifier of a linked description hears at most the bound of its hearer.** -/
theorem publicHearing_heardAtMost (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) (bound : Nat)
    (found : hearerBound root = some bound) :
    (publicHearing I read root sizes claim).heardAtMost bound := by
  obtain ⟨description, naturals, families, interfaces, slots, packages, protocols⟩ := root
  simp only [hearerBound] at found
  simp only [publicHearing, linkedHearing]
  split
  · rename_i steps hearer
    rw [hearer] at found
    exact Hears.hearing_heardAtMost _ steps bound found _
  · trivial

/-- A loop whose bound is zero hears nothing and binds the empty sequence. -/
example (place : Place I Message) (indices : List Nat) (values : List (Val I.carrier)) :
    Hears.hearings place [.loop (.literal 0) [.draw .bool]] indices values =
      .done (.sequence #[] :: values) := rfl

/-- A loop whose bound is out of scope rejects, as its code ends there. -/
example (read : Reader I Message) (families : List (List Nat → GroundTy))
    (children : List (ChildHearing I Message)) (values : List (Val I.carrier)) :
    Hears.hearings ⟨read, [], families, children⟩ [.loop (.parameter 0) [.draw .bool]] []
      values = .reject := rfl

end

end Demonstrandum.Source
