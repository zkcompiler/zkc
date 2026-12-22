module

public import Quod.Description.Typing

/-!
# The local description of a group of roles

The layout is the description written once for all its roles. What one group of roles does is
a projection of it (`Layout.view`): a list of local steps in the group's own positions, where
every value that the group holds is one value and no other value is. A public send of a role
of the group is said (`Local.say`), and of a role outside heard (`Local.hear`); a coin of a
role of the group is drawn (`Local.draw`), and of a role outside given (`Local.given`); a step
of a role outside is not in the view, and neither is a branch of roles outside the group. A
value that the group says, or sends in private, is bound again by the step, as the joint
environment binds it again.

Every consumer of a description is a fold of a local description: the transcript type
(`LocalBlock.transcript`, here), the live code of a group and the decision's code
(`Quod.Description.Code`), and a tally of what the public verifiers hear and draw
(`Quod.Description.Tally`), of which the demand of coins is one (`Quod.Description.Demand`).

A local step binds, in order: one value for a hear, a draw, a given coin, a handle heard or
said, a said value, a value sent in private or received, a computation and an own operation;
none for a told check; the results that the group holds, in order, for a branch; the carried
values that the group holds, in order, and then the sequence of the rounds' transcripts for a
loop; the child's transcript, its output and the results of the child's roles that the group
plays, in order, for a call.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- What a group of roles does at a step, in its own positions: a position is a distance among
the values that the group holds. -/
inductive Local where
  /-- A value that a role outside the group says in public. -/
  | hear (type : Ty)
  /-- A public coin that a role of the group draws. -/
  | draw (type : Ty)
  /-- A public coin that a role outside the group draws. -/
  | given (type : Ty)
  /-- The handle of an oracle message that a role outside the group sends. -/
  | hearHandle (kind : Key) (statics : StaticArgs)
  /-- A role of the group says a value in public; binds the value again. -/
  | say (type : Ty) (value : Nat)
  /-- A role of the group sends an oracle message; binds its handle. -/
  | sayHandle (kind : Key) (statics : StaticArgs) (payload : Nat)
  /-- A role of the group sends a value to a role outside in private; binds the value again. -/
  | sendTo (sender receiver : Nat) (type : Ty) (value : Nat)
  /-- A role outside the group sends a value to a role of the group in private. -/
  | receiveFrom (sender receiver : Nat) (type : Ty)
  /-- A role of the group sends a value to another role of the group; binds the value again. -/
  | pass (value : Nat)
  /-- A computation that every role does, on public values. -/
  | shared (action : Action)
  /-- A computation of a role of the group. -/
  | own (action : Action)
  /-- An operation that a role of the group performs of its own. -/
  | perform (type : Ty) (key : OperationKey) (statics : StaticArgs) (arguments : List Nat)
  /-- A told check: a slot of the description at naturals and public values. Binds nothing. -/
  | check (slot : Nat) (naturals : List Size) (arguments : List Nat)
  /-- A branch of the group: among everyone where `amongEveryone`, so its arm is on the transcript.
  `results` are the types of the results that the group holds, which each arm yields. -/
  | branch (form : BranchForm) (subject : Nat) (amongEveryone : Bool) (results : List Ty)
      (arms : List LocalBlock)
  /-- A loop. `carried` are the carried values that the group holds, each with its type under
  the round's two public naturals and the position of its initial value; `over` the positions
  of the sequences that the group holds, whose item at the round is in scope. In the body the
  items come first and then the carried values, in order; it yields their next values. -/
  | loop (bound : Size) (carried : List (Ty × Nat)) (over : List Nat) (body : LocalBlock)
  /-- A call of a protocol slot at naturals and players, of the claim at a position and the
  witnesses of the players of the group at positions. `played` says, of each formal role of
  the child, whether its player is of the group; `results` are the types of the results of
  those roles. -/
  | invoke (protocol : Nat) (naturals : List Size) (players : List Nat) (claim : Nat)
      (witnesses : List Nat) (played : List Bool) (output transcript : Ty)
      (results : List Ty)

/-- A block of local steps, and the positions after them of what it yields. -/
inductive LocalBlock where
  | mk (steps : List Local) (results : List Nat)

end

mutual

/-- What a local step puts on the public transcript. It is the same for every group. -/
def Local.wire : Local → List Ty
  | .hear type => [type]
  | .draw type => [type]
  | .given type => [type]
  | .hearHandle kind statics => [.handle kind statics.naturals statics.families]
  | .say type _ => [type]
  | .sayHandle kind statics _ => [.handle kind statics.naturals statics.families]
  | .sendTo _ _ _ _ => []
  | .receiveFrom _ _ _ => []
  | .pass _ => []
  | .shared _ => []
  | .own _ => []
  | .perform _ _ _ _ => []
  | .check _ _ _ => []
  | .branch _ _ amongEveryone _ arms => if amongEveryone then [.variant (LocalBlock.transcripts arms)] else []
  | .loop bound _ _ body => [.sequence body.transcript bound]
  | .invoke _ _ _ _ _ _ _ transcript _ => [transcript]
termination_by structural step => step

/-- What local steps put on the public transcript, in order. -/
def Local.wires : List Local → List Ty
  | [] => []
  | step :: rest => step.wire ++ Local.wires rest
termination_by structural steps => steps

/-- **The transcript type**, a fold of a local description: the tuple of what its steps put on
the public transcript. -/
def LocalBlock.transcript : LocalBlock → Ty
  | .mk steps _ => .tuple (Local.wires steps)
termination_by structural block => block

/-- The transcript types of the arms of a branch. -/
def LocalBlock.transcripts : List LocalBlock → List Ty
  | [] => []
  | block :: rest => block.transcript :: LocalBlock.transcripts rest
termination_by structural blocks => blocks

end

/-- The steps of a block. -/
def LocalBlock.steps : LocalBlock → List Local
  | .mk steps _ => steps

/-- The positions of what a block yields. -/
def LocalBlock.results : LocalBlock → List Nat
  | .mk _ results => results

/-- What one group of roles does in a description. At the start its values are the claim and
then the witness of each role of the group, in order; `start` gives their types, the latest
first. The body yields the output claim and then the result of each role of the group, in
order. -/
structure View where
  start : List Ty
  body : LocalBlock

/-- The type of the public transcript of a description, from a view of it. -/
def View.transcript (view : View) : Ty :=
  view.body.transcript

/-! ## The projection -/

/-- Whether a value is held by a role of a group, given by whether it has each role. -/
def Holders.heldBy (holders : Holders) (has : Nat → Bool) : Bool :=
  match holders with
  | .everyone => true
  | .roles members => members.any has

/-- Where the projection stands: for each value of the joint environment, the latest first,
the level among the group's values of the group's value that it is, where the group holds
it; and the number of the group's values. -/
structure GroupLevels where
  levels : List (Option Nat)
  depth : Nat

/-- The group's position of a value of the joint environment; the refusal where the group does
not hold it or it is not in scope. -/
def GroupLevels.position (names : GroupLevels) (joint : Nat) : Except ProjectError Nat :=
  match names.levels[joint]? with
  | some (some level) => pure (names.depth - 1 - level)
  | _ => throw (.notHeld joint)

/-- Whether the group holds a value of the joint environment. -/
def GroupLevels.holds (names : GroupLevels) (joint : Nat) : Bool :=
  match names.levels[joint]? with
  | some (some _) => true
  | _ => false

/-- After a value of the joint environment that the group holds, or does not. -/
def GroupLevels.bind (names : GroupLevels) (held : Bool) : GroupLevels :=
  if held then ⟨some names.depth :: names.levels, names.depth + 1⟩
  else ⟨none :: names.levels, names.depth⟩

/-- After values of the joint environment, given the latest first. -/
def GroupLevels.bindAll (names : GroupLevels) (has : Nat → Bool) (bounds : List Bound) :
    GroupLevels :=
  bounds.foldr (fun bound names => names.bind (bound.holders.heldBy has)) names

/-- An action in the group's positions. -/
def Action.local (names : GroupLevels) : Action → Except ProjectError Action
  | .compute type value => .compute type <$> value.rename names.position
  | .call type slot naturals arguments =>
    .call type slot naturals <$> arguments.mapM names.position

/-- The positions of the values whose mark is true; the refusal where the marks are not as many
as the values. -/
def GroupLevels.marked (names : GroupLevels) : List Bool → List Nat → Except ProjectError (List Nat)
  | [], [] => pure []
  | true :: marks, joint :: rest => do
    let first ← names.position joint
    let others ← names.marked marks rest
    pure (first :: others)
  | false :: marks, _ :: rest => names.marked marks rest
  | _, _ => throw .results

mutual

/-- The local step of a node in the view of a group, if the group has a part in it, and where
the projection stands after the node. The refusal where the node names a value that the group
does not hold, which typing excludes. -/
def LayoutNode.view (has : Nat → Bool) :
    LayoutNode → GroupLevels → Except ProjectError (List Local × GroupLevels)
  | .node step binds _ blocks, names =>
    let after := names.bindAll has binds
    match step with
    | .own role action =>
      if has role then do
        let action ← action.local names
        pure ([.own action], after)
      else pure ([], after)
    | .perform role type key statics arguments =>
      if has role then do
        let arguments ← arguments.mapM names.position
        pure ([.perform type key statics arguments], after)
      else pure ([], after)
    | .shared action => do
      let action ← action.local names
      pure ([.shared action], after)
    | .send sender type value =>
      if has sender then do
        let value ← names.position value
        pure ([.say type value], after)
      else pure ([.hear type], after)
    | .sendTo sender receiver type value =>
      match has sender, has receiver with
      | true, true => do
        let value ← names.position value
        pure ([.pass value], after)
      | true, false => do
        let value ← names.position value
        pure ([.sendTo sender receiver type value], after)
      | false, true => pure ([.receiveFrom sender receiver type], after)
      | false, false => pure ([], after)
    | .sendOracle sender kind statics payload =>
      if has sender then do
        let payload ← names.position payload
        pure ([.sayHandle kind statics payload], after)
      else pure ([.hearHandle kind statics], after)
    | .coin verifier type =>
      pure ([if has verifier then .draw type else .given type], after)
    | .tell check naturals arguments => do
      let arguments ← arguments.mapM names.position
      pure ([.check check naturals arguments], after)
    | .branch roles form subject results _ =>
      if roles.heldBy has then do
        let subject ← names.position subject
        let marks := results.map (·.holders.heldBy has)
        let payload := (List.replicate form.binds ⟨roles, Core.unit⟩ : List Bound)
        let arms ← LayoutBlock.views has marks (names.bindAll has payload) blocks
        pure ([.branch form subject roles.isEveryone
          ((results.filter (·.holders.heldBy has)).map (·.type)) arms], after)
      else pure ([], after)
    | .loop bound carried over _ =>
      match blocks with
      | [body] => do
        let marks := carried.map (·.holders.heldBy has)
        let held := carried.filter (·.holders.heldBy has)
        let initial ← held.mapM (names.position ·.initial)
        let read ← (over.filter names.holds).mapM names.position
        let items := over.foldl (fun inner joint => inner.bind (names.holds joint)) names
        let inner := carried.foldl (fun inner value =>
          inner.bind (value.holders.heldBy has)) items
        let body ← body.view has marks inner
        pure ([.loop bound ((held.map (·.type)).zip initial) read body], after)
      | _ => throw .results
    | .invoke protocol naturals players claim witnesses output results transcript => do
      let claim ← names.position claim
      let played := players.map has
      let witnesses ← names.marked played witnesses
      pure ([.invoke protocol naturals players claim witnesses played output transcript
        (((played.zip results).filter (·.1)).map (·.2))], after)
termination_by structural node => node

/-- The local steps of nodes in the view of a group. -/
def LayoutNode.views (has : Nat → Bool) :
    List LayoutNode → GroupLevels → Except ProjectError (List Local × GroupLevels)
  | [], names => pure ([], names)
  | node :: rest, names => do
    let (first, middle) ← node.view has names
    let (others, after) ← LayoutNode.views has rest middle
    pure (first ++ others, after)
termination_by structural nodes => nodes

/-- The view of a block: its local steps, and the positions of the values that it yields and
that the group holds (`marks`, one for each value). -/
def LayoutBlock.view (has : Nat → Bool) (marks : List Bool) :
    LayoutBlock → GroupLevels → Except ProjectError LocalBlock
  | .mk nodes results, names => do
    let (steps, last) ← LayoutNode.views has nodes names
    let results ← last.marked marks results
    pure (.mk steps results)
termination_by structural block => block

/-- The views of the arms of a branch, each from the same place. -/
def LayoutBlock.views (has : Nat → Bool) (marks : List Bool) :
    GroupLevels → List LayoutBlock → Except ProjectError (List LocalBlock)
  | _, [] => pure []
  | names, block :: rest => do
    let first ← block.view has marks names
    let others ← LayoutBlock.views has marks names rest
    pure (first :: others)
termination_by structural _ blocks => blocks

end

/-- **The projection**: the local description of a group of roles, from the layout of a
description. The group holds the claim, its roles' witnesses and every value that it is given,
hears, draws or computes; it yields the output claim and its roles' results. The refusal where
a step names a value that the group does not hold, which typing excludes. -/
def Layout.view (layout : Layout) (group : List Nat) : Except ProjectError View :=
  let names := GroupLevels.bindAll ⟨[], 0⟩ group.contains layout.start
  let roles := layout.start.length - 1
  let marks := true :: (List.range roles).map group.contains
  let start := (layout.start.filter (·.holders.heldBy group.contains)).map (·.type)
  (fun body => ⟨start, body⟩) <$> layout.body.view group.contains marks names

/-- The view of a group of roles of a description, from its layout; the refusal of typing, or of
a step that names a value that the group does not hold. -/
def Description.view (description : Description) (group : List Nat) :
    Except ProjectError View := do
  let layout ← description.layout.mapError .untyped
  layout.view group

end

end Quod.Datum
