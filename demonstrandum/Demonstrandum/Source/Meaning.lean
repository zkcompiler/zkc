module

public import Quod.Description.Linked
public import Demonstrandum.Bridge.Reading

/-!
# The meaning of a local description

A local description (`Quod.Datum.Local`) says what one group of roles does, in the group's own
values. Its meaning is given here directly, as a process: a step runs at the values that the
group holds, the latest first, and gives the values that the group holds after it and what the
step puts on the public transcript. A position of the local description is a position among
those values, and nothing else is in scope: there is no scope of code, no level and no packing
of a tuple to follow.

A step that hears, draws, is given, says, sends or performs is the node of that operation; a
computation is the value of its expression or the call of the description's own slot; a branch
is the arm that the subject selects; a loop is the rounds of its body; a call is what fills the
place of the child for the players that the call names. These are the interpreter's own
functions of a construct (`branchMeaning`, `loopMeaning`, `callMeaning`,
`evalOperation`, `evalExpression`), so the meaning of a local description ends where code ends
and as code ends: on a position out of scope, a value of another form, a slot that is not
filled.

The meaning of a linked description for a group (`Quod.Datum.ResolvedDescription.run`) is the
meaning of the group's view, where a call is the meaning of the child for the roles of the child
that the group plays. It is given the naturals of the description and then the address of each
role, the claim and the witnesses of the group's roles; it gives the transcript, the output
claim and the results of the group's roles. Where the naturals or the values are not as many
as the description declares, it ends with a fault. The place of a run (`LocalPlace`) keeps the
addresses apart from the naturals: a size, a type and an expression are read at the naturals
alone, as typing scopes them, and only a private send and a call read an address.

The live code that projection gives for a group is a fold of the same view
(`Quod.Datum.View.programBody`). That its meaning is this one is
`ResolvedDescription.program_run`.

SKELETON: the statement is real, its proof is owed (the hole `source.program`). Owed beside it:
the meaning of the view of no role as the reader of a transcript, which the decision's code is
a fold of.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The first `count` parts of a tuple, in order. Where no part is asked, any value gives
none; otherwise a value that is no tuple, or a tuple of fewer parts, is a fault. -/
def partsOf (count : Nat) (value : Val I.carrier) : Except Ending (List (Val I.carrier)) :=
  match count, value with
  | 0, _ => .ok []
  | count + 1, .tuple items =>
    if count < items.length then .ok (items.take (count + 1)) else .error .fault
  | _ + 1, _ => .error .fault

/-- Where a local description runs. -/
structure LocalPlace (I : Interpretation vocabulary) where
  /-- The families, the description's own slots and its packages. -/
  environment : Environment I
  /-- What fills the place of a child: the meaning of the protocol at a slot, for the players
  that a call names. -/
  child : Nat → List Nat → Option (Meaning I)
  /-- The naturals of the description. -/
  naturals : List Nat
  /-- The address of each role, which only a private send and a call read. -/
  addresses : List Nat

/-- The value of an action at the values that a group holds. -/
def LocalPlace.action (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier)) :
    Action → Process I (Val I.carrier)
  | .compute _ value =>
    orEnd (evalExpression I place.environment place.naturals indices held value)
  | .call _ slot naturals arguments =>
    callMeaning place.environment place.naturals indices held slot naturals arguments

/-- The node of an operation at the values that a group holds. -/
def LocalPlace.operation (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (key : OperationKey) (statics : StaticArgs) (arguments : List Nat) :
    Process I (Val I.carrier) :=
  evalOperation I place.environment place.naturals indices held key statics arguments

/-- The channel between two roles: their addresses and the type of what is sent. None where
one of the two is no role of the description. -/
def LocalPlace.channel (place : LocalPlace I) (sender receiver : Nat) (type : Ty) :
    Option StaticArgs := do
  let origin ← place.addresses[sender]?
  let target ← place.addresses[receiver]?
  pure ⟨[.literal origin, .literal target], [type]⟩

/-- The call of a child at naturals, players and values of the group: the child is given the
naturals of the call and then the addresses of the players. A fault where a player is no role of
the description. -/
def LocalPlace.call (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (protocol : Nat) (naturals : List Size) (players arguments : List Nat) :
    Process I (Val I.carrier) :=
  match players.mapM (place.addresses[·]?) with
  | some chosen =>
    callMeaning
      { place.environment with slots := (place.child protocol players).toList }
      place.naturals indices held 0 (naturals ++ chosen.map .literal) arguments
  | none => exit .fault

/-- A group's values after a step, the latest first, and what the step put on the wire, in
order. -/
abbrev Held (I : Interpretation vocabulary) := List (Val I.carrier) × List (Val I.carrier)

end

end Demonstrandum

namespace Quod.Datum

open Demonstrandum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

mutual

/-- **The meaning of a local step**, at the public naturals in scope and the values that the
group holds, the latest first. -/
def Local.run (place : LocalPlace I) :
    Local → List Nat → List (Val I.carrier) → Process I (Held I)
  | .hear type, indices, held =>
    (fun value => (value :: held, [value])) <$>
      place.operation indices held Core.receive.key ⟨[], [type]⟩ []
  | .draw type, indices, held =>
    (fun value => (value :: held, [value])) <$>
      place.operation indices held Core.coin.key ⟨[], [type]⟩ []
  | .given type, indices, held =>
    (fun value => (value :: held, [value])) <$>
      place.operation indices held Core.getCoin.key ⟨[], [type]⟩ []
  | .hearHandle kind statics, indices, held =>
    (fun value => (value :: held, [value])) <$>
      place.operation indices held (.ofKind kind .receive) statics []
  | .say type value, indices, held =>
    place.operation indices held Core.send.key ⟨[], [type]⟩ [value] >>= fun _ =>
      (fun said => (said :: held, [said])) <$> orEnd (inScope held[value]?)
  | .sayHandle kind statics payload, indices, held =>
    (fun handle => (handle :: held, [handle])) <$>
      place.operation indices held (.ofKind kind .send) statics [payload]
  | .sendTo sender receiver type value, indices, held =>
    orEnd (inScope (place.channel sender receiver type)) >>= fun channel =>
      place.operation indices held Core.sendTo.key channel [value]
        >>= fun _ => (fun sent => (sent :: held, [])) <$> orEnd (inScope held[value]?)
  | .receiveFrom sender receiver type, indices, held =>
    orEnd (inScope (place.channel sender receiver type)) >>= fun channel =>
      (fun value => (value :: held, [])) <$>
        place.operation indices held Core.receiveFrom.key channel []
  | .pass value, _, held =>
    (fun passed => (passed :: held, [])) <$> orEnd (inScope held[value]?)
  | .shared action, indices, held =>
    (fun value => (value :: held, [])) <$> place.action indices held action
  | .own action, indices, held =>
    (fun value => (value :: held, [])) <$> place.action indices held action
  | .perform _ key statics arguments, indices, held =>
    (fun value => (value :: held, [])) <$> place.operation indices held key statics arguments
  | .check _ _ _, _, held => pure (held, [])
  | .branch form subject amongEveryone results arms, indices, held =>
    branchMeaning form held[subject]? arms.length held
        (fun position values =>
          LocalBlock.runArm place amongEveryone arms 0 position indices values) >>= fun yielded =>
      orEnd (partsOf ((if amongEveryone then 1 else 0) + results.length) yielded) >>= fun parts =>
        match amongEveryone, parts with
        | false, kept => pure (kept.reverse ++ held, [])
        | true, taken :: kept => pure (kept.reverse ++ held, [taken])
        | true, [] => exit .fault
  | .loop bound carried over (.mk steps positions), indices, held =>
    orEnd (inScope (valuesAt held (carried.map (·.2)))) >>= fun initial =>
      loopMeaning place.naturals indices (.tuple initial :: held) bound 0 (over.map (· + 1))
          (fun done after state items =>
            orEnd (partsOf carried.length state) >>= fun current =>
              Local.runs place steps (done :: after :: indices)
                  (current.reverse ++ items.reverse ++ held) >>= fun inner =>
                (fun next => Val.tuple [.tuple next, .tuple inner.2]) <$>
                  orEnd (inScope (valuesAt inner.1 positions))) >>= fun looped =>
        orEnd (do
          let parts ← partsOf 2 looped
          match parts with
          | [last, sequence] =>
            let finals ← partsOf carried.length last
            pure (sequence :: finals.reverse ++ held, [sequence])
          | _ => .error .fault)
  | .invoke protocol naturals players claim witnesses _ _ _ results, indices, held =>
    place.call indices held protocol naturals players (claim :: witnesses) >>= fun called =>
      orEnd (do
        let parts ← partsOf 3 called
        match parts with
        | [transcript, output, own] =>
          let kept ← partsOf results.length own
          pure (kept.reverse ++ output :: transcript :: held, [transcript])
        | _ => .error .fault)
termination_by structural step => step

/-- The meaning of local steps in order: the group's values after them and what they put on
the wire. -/
def Local.runs (place : LocalPlace I) :
    List Local → List Nat → List (Val I.carrier) → Process I (Held I)
  | [], _, held => pure (held, [])
  | step :: rest, indices, held =>
    step.run place indices held >>= fun first =>
      (fun others => (others.1, first.2 ++ others.2)) <$>
        Local.runs place rest indices first.1
termination_by structural steps => steps

/-- The meaning of the arm at a position, the first arm being arm `index`: the tuple of the
case of the arm's transcript, where the branch is among everyone, and of what the arm yields.
A fault where there is no such arm. -/
def LocalBlock.runArm (place : LocalPlace I) (amongEveryone : Bool) :
    List LocalBlock → Nat → Nat → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | [], _, _, _, _ => exit .fault
  | .mk steps positions :: _, index, 0, indices, held =>
    Local.runs place steps indices held >>= fun inner =>
      (fun kept => Val.tuple
          ((if amongEveryone then [.inject index (.tuple inner.2)] else []) ++ kept)) <$>
        orEnd (inScope (valuesAt inner.1 positions))
  | _ :: rest, index, position + 1, indices, held =>
    LocalBlock.runArm place amongEveryone rest (index + 1) position indices held
termination_by structural blocks => blocks

end

/-- **The meaning of a view**: given the claim and then the witness of each role of the
group, the tuple of the transcript, the output claim and the results of the group's roles. -/
def View.run (place : LocalPlace I) (view : View)
    (values : List (Val I.carrier)) : Process I (Val I.carrier) :=
  Local.runs place view.body.steps [] values.reverse >>= fun last =>
    match view.body.results with
    | [] => exit .fault
    | claim :: results =>
      orEnd (do
        let kept ← inScope (valuesAt last.1 results)
        let output ← inScope last.1[claim]?
        pure (.tuple [.tuple last.2, output, .tuple kept]))

mutual

/-- **The meaning of a linked description for a group of its roles**: the meaning of the
group's view at the description's naturals and the addresses of its roles, which it is given
after the naturals and keeps apart from them, where a call is the meaning of the child for the
roles of the child that the group plays. A fault where the
description has no view for the group, and where the naturals or the values are not as many as
it declares. -/
def ResolvedDescription.run (I : Interpretation vocabulary) :
    ResolvedDescription → List Nat → Meaning I
  | .mk source own families _ slots packages protocols, group => fun given values =>
    match source.view group with
    | .error _ => exit .fault
    | .ok view =>
      if own ≤ given.length then
        if vocabulary.holds source.vocabulary &&
            (given.drop own).length == source.signature.naturals + source.signature.roles.length &&
            values.length ==
              ((RoleSet.of source.signature group).inside source.signature).length + 1 then
          view.run
            { environment :=
                ⟨families.map (Ty.family (given.take own) [] []),
                  meanings I (given.take own) slots,
                  packageMeanings I (given.take own) packages⟩
              child := fun protocol players =>
                (protocolRuns I (given.take own) protocols)[protocol]?.map
                  (· (groupBelow group players))
              naturals := (given.drop own).take source.signature.naturals
              addresses := (given.drop own).drop source.signature.naturals }
            values
        else exit .fault
      else exit .fault

/-- The meanings of the children of an instance at the naturals `own`, each for a group of
its roles: the child's meaning with its leading naturals, at `own`, before the naturals of the
call. -/
def protocolRuns (I : Interpretation vocabulary) (own : List Nat) :
    List (ResolvedDescription × List Size) → List (List Nat → Meaning I)
  | [] => []
  | (child, leading) :: rest =>
    (fun group given values =>
      match leading.mapM (sized own []) with
      | .ok sizes => child.run I group (sizes ++ given) values
      | .error which => exit which) :: protocolRuns I own rest

end

/-- **A view ends with a transcript, an output and results**: what follows its run is read at
such tuples alone. -/
theorem View.run_bind_congr {β : Type} (place : LocalPlace I) (view : View)
    (values : List (Val I.carrier)) (first second : Val I.carrier → Process I β)
    (same : ∀ transcript output results,
      first (.tuple [transcript, output, results]) =
        second (.tuple [transcript, output, results])) :
    view.run place values >>= first = view.run place values >>= second := by
  unfold View.run
  rw [bind_assoc, bind_assoc]
  refine congrArg _ (funext fun last => ?_)
  split
  · rw [exit_bind, exit_bind]
  · rename_i claim results _
    rcases inScope (valuesAt last.1 results) with which | kept
    · exact (exit_bind which first).trans (exit_bind which second).symm
    · rcases inScope last.1[claim]? with which | output
      · exact (exit_bind which first).trans (exit_bind which second).symm
      · exact (pure_bind _ first).trans ((same _ _ _).trans (pure_bind _ second).symm)

/-- **The run of a group ends with a transcript, an output and results**: what follows it is
read at such tuples alone. -/
theorem ResolvedDescription.run_bind_congr {β : Type} (root : ResolvedDescription)
    (group : List Nat) (given : List Nat) (values : List (Val I.carrier))
    (first second : Val I.carrier → Process I β)
    (same : ∀ transcript output results,
      first (.tuple [transcript, output, results]) =
        second (.tuple [transcript, output, results])) :
    root.run I group given values >>= first = root.run I group given values >>= second := by
  obtain ⟨source, own, families, bindings, slots, packages, protocols⟩ := root
  simp only [ResolvedDescription.run]
  split
  · rw [exit_bind, exit_bind]
  · split
    · split
      · exact View.run_bind_congr _ _ _ first second same
      · rw [exit_bind, exit_bind]
    · rw [exit_bind, exit_bind]

set_option warn.sorry false in
/-- **The live code of a group means what the group's local description means.** The program
that projection gives for a group of roles of a linked description, at every list of naturals
and of values: its meaning is the meaning of the description for the group. Nothing is asked of
the naturals or the values: where they are not as the description declares, both sides end with
the same fault. The program is checked code, so every instance of the tree has a filler for
each slot that its description declares and no other, which is what puts the code of a child
at the slot that the code of a call names.

HOLE(source.program): the induction over the steps of a local description in an open scope,
with the code's values and the group's related by the code's scope
(`Quod.Datum.CodeScope`), the calls so far filled by the children's meanings for the groups
below, and over the tree of a linked description. The code reads its sizes, types and
expressions at the naturals followed by the addresses of the roles, and the description at the
naturals alone: the induction also owes that a step of a typed view reads no natural past those
that the description declares. -/
theorem ResolvedDescription.program_run {root : ResolvedDescription}
    {group : List Nat} {program : Resolved}
    (projected : root.program? vocabulary (.live group) = some program)
    (given : List Nat) (values : List (Val I.carrier)) :
    meaning I program given values = root.run I group given values :=
  sorry

end

end Quod.Datum
