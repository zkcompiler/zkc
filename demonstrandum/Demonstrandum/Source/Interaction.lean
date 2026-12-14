module

public import Demonstrandum.Source.Supported

/-!
# The interaction of a description

A description gives the theory an interaction (`interaction`): its hearing is the hearing of
the description on its source, over universal values read as what is heard at names, and its
decision is the acceptance of the description.

The acceptance (`acceptance`) is defined, as the hearing is, by recursion over the description
and not by its projection. It reads the transcript entry by entry where the hearing hears or
draws, repeats each computation of all roles, runs each told check, and gives the output
claim; a loop is a recursion on the rounds left, a branch among everyone reads the arm that its
subject selects and rejects a transcript of another arm, and a call is the acceptance of the
linked child on its own entry. The interpreter is called at a computation of all roles and at
a told check, and nowhere else. What the decision holds is every public value of the joint
environment: the claim, what is said and drawn, what all compute, what a branch among everyone
yields to all, what a loop carries in public, and the output and transcript of a call.

The decision that projection gives (`ResolvedDescription.program?` at `Request.decide`) is
owed to accept a transcript exactly when the acceptance does (`decision_eq_acceptance`).

The program of the public verifier, which projection gives too, is read as a hearing process by
`Demonstrandum.hearingOf`. Against the hearing on the source it is a cut (`Cuts`): it ends with
no result or a rejection where the source goes on, and is the source elsewhere, since the
source passes over what the program computes. One construct is proved (`cuts_shared`); the
whole is owed (`live_cuts_source`).

SKELETON: real. Owed, below: that the decision accepts exactly where the acceptance does, and
that the program of the public verifier is a cut of the hearing on the source.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-! ## The acceptance -/

/-- The acceptance of a linked child: at its naturals (the instance's, then its own), its claim
and its transcript, the process of its output claim. -/
abbrev ChildAcceptance (I : Interpretation v) :=
  List Nat → Val I.carrier → Val I.carrier → Process I (Val I.carrier)

/-- Where the steps of a description are decided: the naturals of the description, what its
instance binds (families, the meanings of what fills its slots and packages), and the
acceptances of the linked children in the order of its protocol slots. -/
structure AcceptancePlace (I : Interpretation v) where
  naturals : List Nat
  environment : Environment I
  children : List (ChildAcceptance I)

variable {I : Interpretation v}

/-- The entries of a transcript: the items of a tuple, or none where it is no tuple. -/
def entriesOf : Val I.carrier → Option (List (Val I.carrier))
  | .tuple items => some items
  | _ => none

/-- The next entry of a transcript, and what follows from it and the entries after it; a fault
where there is none. -/
def readEntry (entries : Option (List (Val I.carrier)))
    (next : Val I.carrier → Option (List (Val I.carrier)) → Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match entries with
  | some (entry :: rest) => next entry (some rest)
  | _ => exit .fault

/-- The place among the known values of the value of the joint environment at a position: the
number of known values nearer than it; a fault where it is not known. -/
def heldPosition : Known I → Nat → Except Ending Nat
  | [], _ => .error .fault
  | some _ :: _, 0 => .ok 0
  | none :: _, 0 => .error .fault
  | some _ :: rest, position + 1 => (· + 1) <$> heldPosition rest position
  | none :: rest, position + 1 => heldPosition rest position

/-- The known values, the latest first. -/
def heldValues (known : Known I) : List (Val I.carrier) :=
  known.filterMap id

/-- The value of an action of all roles, by the interpreter, at the known values: the value of
an expression, or the call of a slot. -/
def actionValue (place : AcceptancePlace I) (indices : List Nat) (known : Known I) :
    Action → Process I (Val I.carrier)
  | .compute _ value =>
    orEnd (do
      let renamed ← value.rename (heldPosition known)
      evalExpression I place.environment place.naturals indices (heldValues known) renamed)
  | .call _ slot naturals arguments =>
    match arguments.mapM (heldPosition known) with
    | .ok positions =>
      callMeaning place.environment place.naturals indices (heldValues known) slot naturals
        positions
    | .error which => exit which

/-- The known value of the joint environment at a position, as a known value; none where it is
not known. -/
def knownAt (known : Known I) (position : Nat) : Option (Option (Val I.carrier)) :=
  (known[position]?).join.map some

/-- The values that a loop carries at its start: a public one is the known value at its
initial position, and one of other holders is not held; none where a public one is not
known. -/
def carriedStart (known : Known I) (carried : List Carried) : Option (Known I) :=
  carried.mapM fun value =>
    if value.holders.isEveryone then knownAt known value.initial else some none

/-- The values that a block yields at positions, each marked public or not: a public one is
the known value there, and one of other holders is not held; none where a public one is not
known or the counts differ. -/
def yielded (known : Known I) (marks : List Bool) (positions : List Nat) : Option (Known I) :=
  if marks.length = positions.length then
    (marks.zip positions).mapM fun (held, position) =>
      if held then knownAt known position else some none
  else none

/-- The items at a round of the known sequences at positions, none for a value that is not
known; and the item at the round of the loop's own entry. None where a known value is no
sequence with an item at the round, or the entry has none. -/
def roundItems (known : Known I) (over : List Nat) (entry : Val I.carrier) (round : Nat) :
    Option (Known I × Val I.carrier) := do
  let items ← over.mapM fun position =>
    match (known[position]?).join with
    | some (Val.sequence values) => (values[round]?).map some
    | some _ => none
    | none => some none
  let item ← match entry with
    | Val.sequence values => values[round]?
    | _ => none
  pure (items, item)

mutual

/-- The acceptance of a step: what is known and the entries of the transcript still to read,
and what follows from what is known and the entries after the step. -/
def Step.accept (place : AcceptancePlace I) :
    Step → List Nat → Known I → Option (List (Val I.carrier)) →
      (Known I → Option (List (Val I.carrier)) → Process I (Val I.carrier)) →
        Process I (Val I.carrier)
  | .own _ _, _, known, entries, next => next (none :: known) entries
  | .perform _ _ _ _ _, _, known, entries, next => next (none :: known) entries
  | .shared action, indices, known, entries, next =>
    actionValue place indices known action >>= fun value => next (some value :: known) entries
  | .send _ _ _, _, known, entries, next =>
    readEntry entries fun entry rest => next (some entry :: known) rest
  | .sendTo _ _ _ _, _, known, entries, next => next (none :: known) entries
  | .sendOracle _ _ _ _, _, known, entries, next =>
    readEntry entries fun entry rest => next (some entry :: known) rest
  | .coin _ _, _, known, entries, next =>
    readEntry entries fun entry rest => next (some entry :: known) rest
  | .tell check naturals arguments, indices, known, entries, next =>
    match arguments.mapM (heldPosition known) with
    | .error which => exit which
    | .ok positions =>
      callMeaning place.environment place.naturals indices (heldValues known) check naturals
          positions >>= fun
        | .bool true => next known entries
        | .bool false => exit .reject
        | _ => exit .fault
  | .branch roles form subject results arms, indices, known, entries, next =>
    match roles with
    | .roles _ => next (List.replicate results.length none ++ known) entries
    | .everyone =>
      readEntry entries fun entry rest =>
        match (known[subject]?).join.bind (selectArm form · arms.length) with
        | none => exit .fault
        | some (index, payload) =>
          if index < arms.length then
            match entry with
            | .inject case transcript =>
              if case = index then
                Protocol.acceptArm place arms index indices (payload ++ known)
                  (entriesOf transcript) fun last positions =>
                    match yielded last (results.map (·.holders.isEveryone)) positions with
                    | some values => next (values.reverse ++ known) rest
                    | none => exit .fault
              else if case < arms.length then exit .reject
              else exit .fault
            | _ => exit .fault
          else exit .fault
  | .loop bound carried over (.mk steps positions), indices, known, entries, next =>
    readEntry entries fun entry rest =>
      let count := bound.eval place.naturals indices
      match carriedStart known carried with
      | none => exit .fault
      | some start =>
        roundsFrom count
          (fun done state more =>
            match roundItems known over entry done with
            | none => exit .fault
            | some (items, round) =>
              Step.accepts place steps (done :: (count - done - 1) :: indices)
                (state.reverse ++ items.reverse ++ known) (entriesOf round) fun last _ =>
                  match yielded last (carried.map (·.holders.isEveryone)) positions with
                  | some after => more after
                  | none => exit .fault)
          (fun final => next (some entry :: final.reverse ++ known) rest)
          count start
  | .invoke protocol naturals _ claim _ _ results _, indices, known, entries, next =>
    readEntry entries fun entry rest =>
      match (known[claim]?).join, place.children[protocol]?,
          naturals.mapM (sized place.naturals indices) with
      | some claimed, some child, .ok sizes =>
        child sizes claimed entry >>= fun output =>
          next (List.replicate results.length none ++ some output :: some entry :: known) rest
      | _, _, _ => exit .fault
termination_by structural step => step

/-- The acceptance of steps in order. -/
def Step.accepts (place : AcceptancePlace I) :
    List Step → List Nat → Known I → Option (List (Val I.carrier)) →
      (Known I → Option (List (Val I.carrier)) → Process I (Val I.carrier)) →
        Process I (Val I.carrier)
  | [], _, known, entries, next => next known entries
  | step :: rest, indices, known, entries, next =>
    Step.accept place step indices known entries fun known entries =>
      Step.accepts place rest indices known entries next
termination_by structural steps => steps

/-- The acceptance of the arm at a position on its transcript's entries, ending with what is
known after it and the positions of what it yields; a fault where there is no such arm. -/
def Protocol.acceptArm (place : AcceptancePlace I) :
    List Protocol → Nat → List Nat → Known I → Option (List (Val I.carrier)) →
      (Known I → List Nat → Process I (Val I.carrier)) → Process I (Val I.carrier)
  | [], _, _, _, _, _ => exit .fault
  | .mk steps positions :: _, 0, indices, known, entries, next =>
    Step.accepts place steps indices known entries fun last _ => next last positions
  | _ :: rest, index + 1, indices, known, entries, next =>
    Protocol.acceptArm place rest index indices known entries next
termination_by structural arms => arms

end

mutual

/-- The acceptance of a linked description at its naturals (the instance's, then its own), a
claim and a transcript: the process of its output claim. At the start the joint environment
holds the claim, which the decision holds, and the witnesses of the roles, which it does not.
The families, the slots and the packages are bound as the interpreter binds those of code in
hand (`Demonstrandum.meaning`). -/
def acceptance (I : Interpretation v) : ResolvedDescription → ChildAcceptance I
  | .mk d n families _ slots packages protocols => fun given claim transcript =>
    let own := given.take n
    let place : AcceptancePlace I :=
      ⟨given.drop n,
        ⟨families.map (Ty.family own [] []), meanings I own slots, packageMeanings I own packages⟩,
        acceptances I own protocols⟩
    match d.body with
    | .mk steps positions =>
      Step.accepts place steps [] (List.replicate d.signature.roles.length none ++ [some claim])
        (entriesOf transcript) fun last _ =>
          match positions with
          | output :: _ =>
            match (last[output]?).join with
            | some value => pure value
            | none => exit .fault
          | [] => exit .fault

/-- The acceptances of the linked children, each with its leading naturals at the naturals of
the instance that links it, as the interpreter gives the meanings of what fills slots. -/
def acceptances (I : Interpretation v) (own : List Nat) :
    List (ResolvedDescription × List Size) → List (ChildAcceptance I)
  | [] => []
  | (child, leading) :: rest =>
    (fun given claim transcript =>
      match leading.mapM (sized own []) with
      | .ok sizes => acceptance I child (sizes ++ given) claim transcript
      | .error which => exit which) :: acceptances I own rest

end

/-! ## The interaction -/

/-- What the public verifier of a linked description starts from at its naturals (the
instance's, then the description's own): the claim and the witnesses of its roles, where all
are of data. -/
def startAt : ResolvedDescription → List Nat → Option Start
  | .mk d n families _ _ _ _, sizes =>
    startOf d.signature (sizes.drop n) (families.map (Ty.family (sizes.take n) [] []))

/-- The claim of the start of the public verifier is of the claim's type. -/
theorem startAt_claim {root : ResolvedDescription} {sizes : List Nat} {start : Start}
    (started : startAt root sizes = some start) : start.claim = claimType root sizes := by
  cases root with
  | mk d n families _ _ _ _ =>
    simp only [startAt, startOf] at started
    split at started
    · cases started
      rfl
    · cases started

/-- The interaction of a linked description at its naturals: the hearing of its public verifier
on the source, at a claim of the claim's type, with what is heard at names read as a universal
value; and the acceptance of the transcript, as a decision that asks through handles. A
hearing that ends with no transcript gives no output. -/
def interaction (I : Interpretation v) (root : ResolvedDescription) (sizes : List Nat) :
    NamedInteraction (Val I.carrier) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (El I.carrier (claimType root sizes)) (Option (Val I.carrier))
      (Option (Val I.carrier)) where
  hearing := fun claim =>
    (publicHearing I (valueReader I) root sizes (encode I.carrier _ claim)).reading
      (heardValue I)
  decision := fun claim view =>
    match view with
    | some transcript =>
      decidingOf I (acceptance I root sizes (encode I.carrier _ claim) transcript)
    | none => pure none

/-! ## The program of the verifier against the source -/

/-- A hearing `live` is `source` cut: some of its subtrees replaced by an end with no result or
by a rejection, and the rest the same. -/
inductive Cuts {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type} :
    Hearing Message CoinType Coin (Option Transcript) →
      Hearing Message CoinType Coin (Option Transcript) → Prop
  | stop (source) : Cuts (.done none) source
  | reject (source) : Cuts .reject source
  | done (transcript) : Cuts (.done transcript) (.done transcript)
  | hear {live source : Message → Hearing Message CoinType Coin (Option Transcript)} :
      (∀ message, Cuts (live message) (source message)) → Cuts (.hear live) (.hear source)
  | coin {type : CoinType}
      {live source : Coin type → Hearing Message CoinType Coin (Option Transcript)} :
      (∀ value, Cuts (live value) (source value)) → Cuts (.coin type live) (.coin type source)

/-- The transcript of what the program of a group of roles gives: the first part of the tuple
of its transcript, its output and its own results. -/
def firstPart {carrier : Carriers} : Option (Val carrier) → Option (Val carrier)
  | some (.tuple (transcript :: _)) => some transcript
  | _ => none

/-- The hearing process of a program, with the transcript that it gives. -/
def liveHearing (I : Interpretation v) (process : Process I (Val I.carrier)) :
    SourceHearing I (Val I.carrier) :=
  (hearingOf I process).map firstPart

/-- A computation of the program that the source passes over, whatever it gives: where it
gives a value, the program goes on, and where it ends, it ends with no result or rejects, which
is a cut of the source. -/
theorem cuts_shared (outcome : Except Ending (Val I.carrier))
    (rest : Val I.carrier → Process I (Val I.carrier)) (source : SourceHearing I (Val I.carrier))
    (next : ∀ value, Cuts (liveHearing I (rest value)) source) :
    Cuts (liveHearing I (orEnd outcome >>= rest)) source := by
  cases outcome with
  | ok value => exact next value
  | error which =>
    cases which
    · exact Cuts.reject source
    · exact Cuts.stop source
    · exact Cuts.stop source


/-! ## Owed -/

set_option warn.sorry false in
/-- At all the naturals of a description, the decision that projection gives and the acceptance
are one decision: on every claim and every transcript, each accepts with an output where the
other accepts with the same output, rejects where the other rejects, and has no output where
the other has none.

HOLE(source.acceptance): an induction over the steps relating the scope of the decision's code
(`Quod.Datum.Step.decision`), where a public value of the joint environment is a value of the
code, to the known values of the acceptance, construct by construct as the interpreter runs
the code; at a loop over the rounds left, at a call through the slot of the child's
decision. -/
theorem decision_eq_acceptance {I : Interpretation v} {root : ResolvedDescription}
    {decision : Resolved} (projected : root.program? v .decide = some decision)
    {sizes : List Nat} (sized : sizes.length = naturalsOf root) (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision sizes [claim, transcript]) =
      decidingOf I (acceptance I root sizes claim transcript) := by
  sorry

set_option warn.sorry false in
/-- On the class, the program of the public verifier that projection gives, at all the naturals
of the description, the addresses of its roles, a claim of the claim's type and the witnesses
of the verifier's roles, read as a hearing process, is a cut of the hearing on the source.

HOLE(source.cuts): an induction over the steps relating the program's scope
(`Quod.Datum.Step.program`) to the known values of the hearing, with `cuts_shared` at a
computation of all roles; at a loop over the rounds left, at a call through the slot of the
child's program. -/
theorem live_cuts_source {I : Interpretation v} {root : ResolvedDescription}
    {verifier : Resolved} {start : Start} {sizes addresses : List Nat}
    (supported : Supported v root)
    (projected : root.program? v (.live root.source.signature.verifiers) = some verifier)
    (sized : sizes.length = naturalsOf root)
    (addressed : addresses.length = root.source.signature.roles.length)
    (started : startAt root sizes = some start)
    (claim : El I.carrier start.claim) (own : ElAll I.carrier start.witnesses) :
    Cuts (liveHearing I (meaning I verifier (sizes ++ addresses) (start.given I claim own)))
      (publicHearing I (valueReader I) root sizes (encode I.carrier start.claim claim)) := by
  sorry

end

end Demonstrandum.Source
