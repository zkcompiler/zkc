module

public import Demonstrandum.Source.Hearing

/-!
# The decision of a description

The decision of a description is a fold of the view of the group with no role
(`Quod.Datum.Layout.view`), which holds the public values alone (`Local.decides`): no program
is generated. It reads the transcript entry by entry where that view hears or is given a value,
repeats each computation of every role, runs each told check, and gives the output claim. A
branch among everyone follows the arm that its subject selects and rejects a transcript of
another arm; a loop decides its body at each round, on the round's transcript; a call is the
decision of the linked child on its own entry of the transcript. The interpreter is called at
a computation of every role, at a told check and at a call, through the meaning of each
construct (`Demonstrandum.callMeaning`, `Demonstrandum.evalExpression`), and nowhere else.

A transcript of no shape that the decision reads, a subject of no shape of its branch's form,
and a told check that is false end the decision; the reading of a decision as asking
(`Demonstrandum.decidingOf`) makes every end a failure, so how it ends is of no
consequence.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The decision of a linked child, at its naturals (the instance's, then the description's
own), of its claim and its transcript. -/
abbrev ChildDecision :=
  List Nat → Val I.carrier → Val I.carrier → Process I (Val I.carrier)

/-- Where a description is decided: the naturals of the description, what its instance binds
(families, the meanings of what fills its slots and packages), and the decision of each linked
child, in the order of its protocol slots. -/
structure Bench where
  naturals : List Nat
  environment : Environment I
  children : List (ChildDecision I)

variable {I}

/-- The entry at a position of a transcript, as the decision's code reads it; the end of the
decision where the transcript is no tuple or has no such entry. -/
def entryAt (transcript : Val I.carrier) (entry : Nat) : Process I (Val I.carrier) :=
  match transcript with
  | .tuple items => orEnd (inScope items[entry]?)
  | _ => exit .fault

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

/-- The meaning of an action of every role where it stands. -/
def actionMeaning (bench : Bench I) (indices : List Nat) (values : List (Val I.carrier)) :
    Action → Process I (Val I.carrier)
  | .compute _ value => orEnd (evalExpression I bench.environment bench.naturals indices values value)
  | .call _ slot naturals arguments =>
    callMeaning bench.environment bench.naturals indices values slot naturals arguments

/-- What a told check gives: the decision goes on where it holds and rejects where it does
not. -/
def checked (outcome : Val I.carrier) : Process I Unit :=
  match outcome with
  | .bool true => pure ()
  | .bool false => exit .reject
  | _ => exit .fault

/-- The values at positions, in order; the end of the decision where one is not in scope. -/
def at? (values : List (Val I.carrier)) (positions : List Nat) :
    Process I (List (Val I.carrier)) :=
  orEnd (inScope (valuesAt values positions))

mutual

/-- The decision of a step of the view of no role, on the transcript of its block from the
entry that it reads next: that entry after the step and the values after it, the latest first.
A step of a role, which the view of no role does not have, does nothing. -/
def Local.decides (bench : Bench I) :
    Local → List Nat → Val I.carrier → Nat → List (Val I.carrier) →
      Process I (Nat × List (Val I.carrier))
  | .hear _, _, transcript, entry, values
  | .draw _, _, transcript, entry, values
  | .given _, _, transcript, entry, values
  | .hearHandle _ _, _, transcript, entry, values =>
    (fun value => (entry + 1, value :: values)) <$> entryAt transcript entry
  | .shared action, indices, _, entry, values =>
    (fun value => (entry, value :: values)) <$> actionMeaning bench indices values action
  | .check slot naturals arguments, indices, _, entry, values =>
    callMeaning bench.environment bench.naturals indices values slot naturals arguments >>=
      fun outcome => (fun _ => (entry, values)) <$> checked outcome
  | .branch form subject _ _ arms, indices, transcript, entry, values =>
    entryAt transcript entry >>= fun case =>
      match selected form values[subject]? arms.length values, case with
      | some (index, bound), .inject position payload =>
        if position = index then
          LocalBlock.decidesArm bench arms index indices payload bound >>= fun yielded =>
            pure (entry + 1, yielded.reverse ++ values)
        else exit .reject
      | _, _ => exit .fault
  | .loop bound carried over (.mk steps results), indices, transcript, entry, values =>
    entryAt transcript entry >>= fun sequence =>
    orEnd (sized bench.naturals indices bound) >>= fun count =>
    at? values over >>= fun read =>
    at? values (carried.map (·.2)) >>= fun initial =>
    (rounds (m := Process I) count (ι := fun _ => Unit) (fun round state =>
        match itemsAt (read ++ [sequence]) round.val with
        | some items =>
          Local.decidesAll bench steps (round.val :: (count - round.val - 1) :: indices)
              (items.getLastD (.tuple [])) 0
              (state.reverse ++ items.dropLast.reverse ++ values) >>= fun after =>
            (fun next => (next, ())) <$> at? after.2 results
        | none => exit .fault) initial) >>= fun final =>
      pure (entry + 1, sequence :: final.1.reverse ++ values)
  | .invoke protocol naturals _ claim _ _ _ _ _, indices, transcript, entry, values =>
    entryAt transcript entry >>= fun child =>
      match bench.children[protocol]?, naturals.mapM (sized bench.naturals indices),
          values[claim]? with
      | some decision, .ok sizes, some claimed =>
        (fun output => (entry + 1, output :: child :: values)) <$> decision sizes claimed child
      | _, _, _ => exit .fault
  | .say _ _, _, _, entry, values | .sayHandle _ _ _, _, _, entry, values
  | .sendTo _ _ _ _, _, _, entry, values | .receiveFrom _ _ _, _, _, entry, values
  | .pass _, _, _, entry, values | .own _, _, _, entry, values
  | .perform _ _ _ _, _, _, entry, values => pure (entry, values)

/-- The decision of steps in order. -/
def Local.decidesAll (bench : Bench I) :
    List Local → List Nat → Val I.carrier → Nat → List (Val I.carrier) →
      Process I (Nat × List (Val I.carrier))
  | [], _, _, entry, values => pure (entry, values)
  | step :: rest, indices, transcript, entry, values =>
    Local.decides bench step indices transcript entry values >>= fun after =>
      Local.decidesAll bench rest indices transcript after.1 after.2

/-- The decision of the arm at a position, on its transcript: the values that it yields, in
order; the end of the decision where there is no such arm. -/
def LocalBlock.decidesArm (bench : Bench I) :
    List LocalBlock → Nat → List Nat → Val I.carrier → List (Val I.carrier) →
      Process I (List (Val I.carrier))
  | [], _, _, _, _ => exit .fault
  | .mk steps results :: _, 0, indices, transcript, values =>
    Local.decidesAll bench steps indices transcript 0 values >>= fun after => at? after.2 results
  | _ :: rest, index + 1, indices, transcript, values =>
    LocalBlock.decidesArm bench rest index indices transcript values

end

/-- **The decision**, a fold of the view of no role: at its claim and its transcript, the
output claim. -/
def View.decides (bench : Bench I) (view : View) (claim transcript : Val I.carrier) :
    Process I (Val I.carrier) :=
  match view.body with
  | .mk steps results =>
    Local.decidesAll bench steps [] transcript 0 [claim] >>= fun after =>
      match results with
      | output :: _ => orEnd (inScope after.2[output]?)
      | [] => exit .fault

/-! ## The decision of a linked description -/

variable (I) in
mutual

/-- The decision of a linked description, at its naturals (the instance's, then the
description's own), its claim and its transcript: the decision of the view of no role, where
each call decides the linked child. A description with no view of no role, which is outside
the class, ends with a fault, and so does a description that is given other than its naturals,
as its run and the decision's code do. -/
def linkedDecision : ResolvedDescription → ChildDecision I
  | .mk d n families _ slots packages protocols => fun given claim transcript =>
    if given.length = n + d.signature.naturals then
      let own := given.take n
      let environment : Environment I :=
        ⟨families.map (Ty.family own [] []), meanings I own slots,
          packageMeanings I own packages⟩
      let bench : Bench I := ⟨given.drop n, environment, linkedDecisions own protocols⟩
      match d.view [] with
      | .ok view => View.decides bench view claim transcript
      | .error _ => exit .fault
    else exit .fault

/-- The decisions of the linked children, each with its leading naturals at the naturals of the
instance that links it. -/
def linkedDecisions (own : List Nat) :
    List (ResolvedDescription × List Size) → List (ChildDecision I)
  | [] => []
  | (child, leading) :: rest =>
    (fun given claim transcript =>
      match leading.mapM (sized own []) with
      | .ok sizes => linkedDecision child (sizes ++ given) claim transcript
      | .error which => exit which) ::
      linkedDecisions own rest

end

/-- **A linked description that is given other than its naturals is not decided**: its decision
ends with a fault, as its run and the decision's code do. -/
theorem linkedDecision_miscounted (root : ResolvedDescription) {sizes : List Nat}
    (claim transcript : Val I.carrier) (wrong : sizes.length ≠ naturalsOf root) :
    linkedDecision I root sizes claim transcript = exit .fault := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  have miscounted : ¬ sizes.length = own + source.signature.naturals := wrong
  simp only [linkedDecision, miscounted, ↓reduceIte]

end

end Demonstrandum.Source
