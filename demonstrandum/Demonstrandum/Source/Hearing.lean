module

public import Quod.Description.Linked
public import Demonstrandum.Bridge.Reading

/-!
# The hearing of a description on its source

The public verifier of a description hears what the other roles say and draws its coins. Its
hearing process is defined here by recursion over the description itself: no program is
generated, no code is run, and the description is not typed. A send of a role outside is heard
at the step's type evaluated at the naturals; a coin of a role of the verifier is drawn at its
type; a branch among everyone follows the arm that a value the hearer knows selects; a loop
repeats its body as many rounds as its bound has at the naturals; a call of another
description is the hearing of the linked child, at the child's roles that the verifier plays,
joined in. A computation shared by all roles, a told check and a step of other roles that the
verifier does not see are passed over: the decision does them.

The walk is written once for every kind of message. Where a value of a ground type is heard,
the walk asks a reader for the typed value that the message is, and a message that is none is
a rejection; the value is then kept in its universal form. The hearing over universal values
reads by `decode` (`valueReader`), as the hearing process of a verifier's program does; the
hearing over chunks of bytes reads a whole chunk in the format of its type
(`Demonstrandum.chunkReader`), as
deployed code hears. A handle has no format, so over chunks an oracle message is never heard.

Where the walk meets a step that it cannot hear (a step of the verifier's own, a send by the
verifier, a coin of another role, a branch on a value that the verifier does not know, a
child that is not linked) the hearing ends with no transcript. The class of descriptions where
this never happens is `Demonstrandum.Source.hearable`.

SKELETON: real. The hearing of an oracle message over chunks, which has no format, is a
rejection; a deployment that hears oracle messages as chunks needs a reader of handles.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

/-! ## Readers -/

/-- The reader of universal values: a value is read at a type where it has the type's shape.
It is the read of the hearing process of a verifier's program (`Demonstrandum.hearingAt`). -/
def valueReader (I : Interpretation v) : Reader I (Val I.carrier) :=
  decode I.carrier

/-! ## The walk -/

/-- The hearing of a description, of messages of a type. The transcript is a universal value;
an end with none is a place outside the class. -/
abbrev SourceHearing (I : Interpretation v) (Message : Type) :=
  Hearing Message (CoinTypeOf v) (CoinOf I) (Option (Val I.carrier))

/-- The hearing of a linked child: which of its roles the hearer plays, its naturals (the
instance's, then the description's own), and its claim where the hearer knows it. -/
abbrev ChildHearing (I : Interpretation v) (Message : Type) :=
  (Nat → Bool) → List Nat → Option (Val I.carrier) → SourceHearing I Message

/-- Where the steps of a description are heard: the reader of messages, the naturals of the
description, its families at the naturals of its instance, the roles that the hearer plays,
and the hearings of the linked children in the order of its protocol slots. -/
structure HearingPlace (I : Interpretation v) (Message : Type) where
  read : Reader I Message
  naturals : List Nat
  families : List (List Nat → GroundTy)
  hearer : Nat → Bool
  children : List (ChildHearing I Message)

variable {I : Interpretation v} {Message : Type}

/-- The ground type of a written type at a place and the public naturals in scope. -/
def HearingPlace.ground (place : HearingPlace I Message) (indices : List Nat) (type : Ty) :
    GroundTy :=
  type.eval place.naturals place.families indices

/-- What is known of each value of the joint environment, the latest first: a value, or none
where it is not known. -/
abbrev Known (I : Interpretation v) := List (Option (Val I.carrier))

/-- The end of a hearing at a step outside the class: no transcript. -/
abbrev outside : SourceHearing I Message := .done none

/-- A value heard at a ground type: a message that the reader does not read there is a
rejection; a value that it reads goes on in the universal form. -/
def heardAt (place : HearingPlace I Message) (type : GroundTy)
    (after : Val I.carrier → SourceHearing I Message) : SourceHearing I Message :=
  .hear fun message =>
    match place.read type message with
    | some value => after (encode I.carrier type value)
    | none => .reject

/-- A coin of a ground type, said in the universal form; outside the class where the type is
no coin type of the vocabulary at these naturals. -/
def drawnAt (type : GroundTy) (after : Val I.carrier → SourceHearing I Message) :
    SourceHearing I Message :=
  if coin : GroundTy.isCoin v.coinType type = true then
    .coin ⟨type, coin⟩ fun value => after (encode I.carrier type value)
  else outside

/-- The arm of `count` arms that a value selects in a branch of a form, and what the arm binds:
the first arm for false and the second for true; the arm of a natural, and the last arm for
the rest; the arm of the case of a variant, which binds its payload. None where the value has
no shape of the form. -/
def selectArm (form : BranchForm) (subject : Val I.carrier) (count : Nat) :
    Option (Nat × Known I) :=
  match form, subject with
  | .boolean, .bool false => some (0, [])
  | .boolean, .bool true => some (1, [])
  | .natural, .nat chosen => some (min chosen (count - 1), [])
  | .variant, .inject position payload => some (position, [some payload])
  | _, _ => none

/-- The rounds of a loop of `count` rounds, `left` of them still to go, from a state: each
round at its number of rounds done goes on with the state after it, and after the last one
comes `after`. It is one recursion on the rounds left for the hearing and the acceptance of a
description. -/
def roundsFrom {State Result : Type} (count : Nat)
    (round : Nat → State → (State → Result) → Result) (after : State → Result) :
    (left : Nat) → State → Result
  | 0, state => after state
  | left + 1, state =>
    round (count - (left + 1)) state fun next => roundsFrom count round after left next

/-- The items at a round of the values at positions that are known sequences, in the order of
the positions; none for a value that is not known or has no item there. -/
def knownItems (known : Known I) (over : List Nat) (round : Nat) : Known I :=
  over.map fun position =>
    match (known[position]?).join with
    | some (Val.sequence values) => values[round]?
    | _ => none

mutual

/-- The hearing of a step: what is known and the transcript so far, the latest first, and
what follows from what is known and the transcript after the step. -/
def Step.hear (place : HearingPlace I Message) :
    Step → List Nat → Known I → List (Val I.carrier) →
      (Known I → List (Val I.carrier) → SourceHearing I Message) → SourceHearing I Message
  | .own role _, _, known, wire, next =>
    if place.hearer role then outside else next (none :: known) wire
  | .perform role _ _ _ _, _, known, wire, next =>
    if place.hearer role then outside else next (none :: known) wire
  | .shared _, _, known, wire, next => next (none :: known) wire
  | .send sender type _, indices, known, wire, next =>
    if place.hearer sender then outside else
      heardAt place (place.ground indices type) fun value =>
        next (some value :: known) (value :: wire)
  | .sendTo sender receiver _ _, _, known, wire, next =>
    if place.hearer sender || place.hearer receiver then outside
    else next (none :: known) wire
  | .sendOracle sender kind statics _, indices, known, wire, next =>
    if place.hearer sender then outside else
      heardAt place (place.ground indices (.handle kind statics.naturals statics.families))
        fun value => next (some value :: known) (value :: wire)
  | .coin verifier type, indices, known, wire, next =>
    if place.hearer verifier then
      drawnAt (place.ground indices type) fun value =>
        next (some value :: known) (value :: wire)
    else outside
  | .tell _ _ _, _, known, wire, next => next known wire
  | .branch roles form subject results arms, indices, known, wire, next =>
    match roles with
    | .roles members =>
      if members.any place.hearer then outside
      else next (List.replicate results.length none ++ known) wire
    | .everyone =>
      match (known[subject]?).join with
      | none => outside
      | some value =>
        match selectArm form value arms.length with
        | none => outside
        | some (index, payload) =>
          Protocol.hearArm place arms index indices (payload ++ known) fun armWire =>
            next (List.replicate results.length none ++ known)
              (.inject index (.tuple armWire.reverse) :: wire)
  | .loop bound carried over (.mk steps _), indices, known, wire, next =>
    let count := bound.eval place.naturals indices
    roundsFrom count
      (fun done (items : Array (Val I.carrier)) more =>
        Step.hears place steps (done :: (count - done - 1) :: indices)
          (List.replicate carried.length none ++ (knownItems known over done).reverse ++ known)
          [] fun _ roundWire => more (items.push (.tuple roundWire.reverse)))
      (fun items =>
        next (some (.sequence items) :: List.replicate carried.length none ++ known)
          (.sequence items :: wire))
      count #[]
  | .invoke protocol naturals players claim _ _ results _, indices, known, wire, next =>
    match place.children[protocol]? with
    | none => outside
    | some child =>
      (child (fun role => (players[role]?).any place.hearer)
          (naturals.map (·.eval place.naturals indices)) (known[claim]?).join).bind fun
        | some transcript =>
          next (List.replicate results.length none ++ none :: some transcript :: known)
            (transcript :: wire)
        | none => outside
termination_by structural step => step

/-- The hearing of steps in order. -/
def Step.hears (place : HearingPlace I Message) :
    List Step → List Nat → Known I → List (Val I.carrier) →
      (Known I → List (Val I.carrier) → SourceHearing I Message) → SourceHearing I Message
  | [], _, known, wire, next => next known wire
  | step :: rest, indices, known, wire, next =>
    Step.hear place step indices known wire fun known wire =>
      Step.hears place rest indices known wire next
termination_by structural steps => steps

/-- The hearing of the arm at a position, ending with the arm's transcript, the latest first;
outside the class where there is no such arm. -/
def Protocol.hearArm (place : HearingPlace I Message) :
    List Protocol → Nat → List Nat → Known I →
      (List (Val I.carrier) → SourceHearing I Message) → SourceHearing I Message
  | [], _, _, _, _ => outside
  | .mk steps _ :: _, 0, indices, known, next =>
    Step.hears place steps indices known [] fun _ wire => next wire
  | _ :: rest, index + 1, indices, known, next =>
    Protocol.hearArm place rest index indices known next
termination_by structural arms => arms

end

mutual

/-- The hearing of a linked description, at the roles that the hearer plays, the naturals
(the instance's, then the description's own) and the claim where the hearer knows it. At the
start the joint environment holds the claim and then the witnesses of the roles, which the
hearer does not know. Its transcript is the public transcript: the tuple of what the body puts
on the wire. -/
def hearing (I : Interpretation v) (read : Reader I Message) :
    ResolvedDescription → ChildHearing I Message
  | .mk d n families _ _ _ protocols => fun hearer given claim =>
    let own := given.take n
    let place : HearingPlace I Message :=
      ⟨read, given.drop n, families.map (Ty.family own [] []), hearer,
        hearings I read own protocols⟩
    match d.body with
    | .mk steps _ =>
      Step.hears place steps [] (List.replicate d.signature.roles.length none ++ [claim]) []
        fun _ wire => .done (some (.tuple wire.reverse))

/-- The hearings of the linked children, each with its leading naturals at the naturals of the
instance that links it. -/
def hearings (I : Interpretation v) (read : Reader I Message) (own : List Nat) :
    List (ResolvedDescription × List Size) → List (ChildHearing I Message)
  | [] => []
  | (child, leading) :: rest =>
    (fun hearer given claim =>
      hearing I read child hearer (leading.map (·.eval own []) ++ given) claim) ::
      hearings I read own rest

end

/-- The roles of the public verifier of a linked description. -/
def verifiersOf (root : ResolvedDescription) : Nat → Bool :=
  fun role => root.source.signature.verifiers.contains role

/-- The number of naturals of a linked description: the instance's, then the description's
own. -/
def naturalsOf : ResolvedDescription → Nat
  | .mk d n _ _ _ _ _ => n + d.signature.naturals

/-- The ground type of the claim of a linked description at its naturals (the instance's,
then the description's own). -/
def claimType : ResolvedDescription → List Nat → GroundTy
  | .mk d n families _ _ _ _, sizes =>
    d.signature.claim.eval (sizes.drop n) (families.map (Ty.family (sizes.take n) [] [])) []

/-- The hearing of the public verifier of a linked description at its naturals and a claim. -/
def publicHearing (I : Interpretation v) (read : Reader I Message) (root : ResolvedDescription)
    (sizes : List Nat) (claim : Val I.carrier) : SourceHearing I Message :=
  hearing I read root (verifiersOf root) sizes (some claim)

end

end Demonstrandum.Source
