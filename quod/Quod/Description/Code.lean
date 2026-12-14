module

public import Quod.Description.Local

/-!
# The code of a local description

The live code of a group of roles and the decision's code are folds of a local description
(`Quod.Description.Local`): the first of the group's view, the second of the view of the group
with no role, which holds the public values alone. Both track where each value of the local
description is among the code's values (`CodeScope`), the levels of the values on the wire of
the block so far, and the calls so far, in the order of their instructions across every arm
and every round; the decision also tracks the transcript that it reads and its next entry.

A value that the group says, or sends in private, is the code's value that it was; a value
that the group hears, draws, is given or computes is the code's next value. The live code of a
branch among everyone, of a loop and of a call also puts the transcript of the arm, the rounds
or the call on the wire. The decision reads every public value off the transcript: a heard
value, a coin, a handle, the case of a branch, the rounds of a loop and the transcript of a
call; it performs the told checks, and rejects where the case of the transcript is of another
arm than the subject selects.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Signatures of the code -/

/-- A set of roles of a description. -/
structure RoleSet where
  count : Nat
  /-- In increasing order. -/
  members : List Nat
  /-- The natural parameter of the program that is the address of role 0; the addresses of
  the roles follow in order. -/
  addresses : Nat

/-- The roles of `roles` among those of a signature, in increasing order. -/
def RoleSet.of (signature : DescriptionSignature) (roles : List Nat) : RoleSet :=
  ⟨signature.roles.length, (List.range signature.roles.length).filter (roles.contains ·),
    signature.naturals⟩

def RoleSet.has (set : RoleSet) (role : Nat) : Bool :=
  set.members.contains role

/-- The address of a role: a natural parameter of the program. -/
def RoleSet.address (set : RoleSet) (role : Nat) : Size :=
  .parameter (set.addresses + role)

/-- The record of each role of a signature, with whether the set has the role. -/
def RoleSet.records (set : RoleSet) (signature : DescriptionSignature) : List (Bool × Role) :=
  signature.roles.zipIdx.map fun (record, role) => (set.has role, record)

/-- The records of the roles of the set, in order. -/
def RoleSet.inside (set : RoleSet) (signature : DescriptionSignature) : List Role :=
  ((set.records signature).filter (·.1)).map (·.2)

/-- The operations that the program of a set of roles leaves unbound, computed from the
records of the roles: the own operations of its members; what its members say in public; the
other end of what the roles outside say in public; `sendTo` where a member sends in private
to a role outside, and `receiveFrom` where a role outside sends to a member. The check of a
description bounds what each role actually performs. Its record may allow more.
A parameterized send contributes a direct use inside the group and a hearing outside. -/
def DescriptionSignature.interface (signature : DescriptionSignature) (set : RoleSet) :
    Interface :=
  let inside := set.inside signature
  let outside := ((set.records signature).filter (!·.1)).map (·.2)
  let spoken := inside.flatMap (·.says)
  let heard := outside.flatMap (·.says)
  ⟨(inside.flatMap (·.own.keys) ++ Announcement.keys spoken ++
    (Announcement.keys heard).filterMap Core.hearing ++
    (if inside.any (·.tells.any (!set.has ·)) then [Core.sendTo.key] else []) ++
    (if outside.any (·.tells.any set.has) then [Core.receiveFrom.key] else [])).eraseDups,
   (inside.flatMap (·.own.parameters) ++ (Announcement.indices spoken).map InterfaceUse.direct ++
     (Announcement.indices heard).map InterfaceUse.hear).eraseDups⟩

/-- The signature of the program of a set of roles. Its naturals are the description's and
then the address of each role. -/
def DescriptionSignature.program (signature : DescriptionSignature) (set : RoleSet) :
    Signature where
  naturals := signature.naturals + signature.roles.length
  parameters := signature.claim :: (set.inside signature).map (·.witness)
  result := .tuple [signature.transcript, signature.output,
    .tuple ((set.inside signature).map (·.result))]
  interface := signature.interface set

/-- The signature of the decision. -/
def DescriptionSignature.decision (signature : DescriptionSignature) : Signature where
  naturals := signature.naturals
  parameters := [signature.claim, signature.transcript]
  result := signature.output
  interface := signature.decisionInterface

/-- One static occurrence. The players are in the child's formal order and may repeat.
The naturals are the caller's operands before adding role addresses. -/
structure CallSite where
  protocol : Nat
  naturals : List Size
  players : List Nat
  deriving DecidableEq

/-- A body that ends the run by an exit: from the value that the exit does not bind it gives
the value of type `type`. -/
def ending (which : Exit) (type : Ty) : Body :=
  .mk [.exit which, .branch type .variant 0 []] 0

/-- What a decision does where the transcript's case is of another arm than the subject
selects: it rejects. The transcript is given to the decision, so this is a case that the giver
can reach, and a stop is no verdict on what was given: only a rejection says that the
transcript is not accepted. -/
abbrev otherArm (type : Ty) : Body := ending .reject type

/-! ## Scopes -/

/-- Where the code of a local description stands. A level counts the code's values from the
first; a position is a distance from the use. -/
structure CodeScope where
  /-- For each value of the local description, the latest first: the level of the code's value
  that it is. -/
  context : List Nat
  /-- The number of the code's values in scope. -/
  depth : Nat
  /-- The levels of the wire values of the block so far, the latest first. -/
  wire : List Nat := []
  /-- The level of the transcript that a decision reads, and the entry it reads next. -/
  source : Nat := 0
  entry : Nat := 0
  /-- In instruction order across all arms and loop bodies. -/
  sites : Array CallSite := #[]

/-- The position of the code's value at a level. -/
def CodeScope.at (scope : CodeScope) (level : Nat) : Nat :=
  scope.depth - 1 - level

namespace CodeScope

/-- The level in the code of a value of the local description. -/
def level (scope : CodeScope) (position : Nat) : Except ProjectError Nat :=
  match scope.context[position]? with
  | some level => pure level
  | none => throw (.notHeld position)

/-- The position in the code of a value of the local description. -/
def position (scope : CodeScope) (position : Nat) : Except ProjectError Nat :=
  scope.at <$> scope.level position

/-- After a statement of the code whose value is the next value of the local description. -/
def bind (scope : CodeScope) : CodeScope :=
  { scope with context := scope.depth :: scope.context, depth := scope.depth + 1 }

/-- After a statement of the code whose value is no value of the local description. -/
def extra (scope : CodeScope) : CodeScope :=
  { scope with depth := scope.depth + 1 }

/-- After a value of the local description that is the code's value at a level. -/
def bindAt (scope : CodeScope) (level : Nat) : CodeScope :=
  { scope with context := level :: scope.context }

/-- The code's value at a level is on the wire. -/
def onWire (scope : CodeScope) (level : Nat) : CodeScope :=
  { scope with wire := level :: scope.wire }

/-- The positions of the wire values of the block, in order. -/
def wirePositions (scope : CodeScope) : List Nat :=
  scope.wire.reverse.map scope.at

/-- The parts of the tuple at `level`, from part `start`, bound one by one. -/
def unpack (level : Nat) : Nat → List Ty → CodeScope → List Statement × CodeScope
  | _, [], scope => ([], scope)
  | part, type :: rest, scope =>
    let (statements, after) := unpack level (part + 1) rest scope.bind
    (.compute type (.project (scope.at level) part) :: statements, after)

/-- The value of type `type` that the decision reads next off its transcript. -/
def read (scope : CodeScope) (type : Ty) : Statement :=
  .compute type (.project (scope.at scope.source) scope.entry)

/-- After the decision reads an entry of its transcript. -/
def taken (scope : CodeScope) : CodeScope :=
  { scope with entry := scope.entry + 1 }

end CodeScope

/-- The statement of an action in a scope. -/
def Action.code (scope : CodeScope) : Action → Except ProjectError Statement
  | .compute type value => .compute type <$> value.rename scope.position
  | .call type slot naturals arguments =>
    .call type slot naturals <$> arguments.mapM scope.position

/-! ## The live code of a group -/

mutual

/-- The statements of a local step in the live code of a group. `addresses` is the natural
parameter of the code that is the address of role 0; `base` is the slot of the first call. -/
def Local.program (addresses base : Nat) :
    Local → CodeScope → Except ProjectError (List Statement × CodeScope)
  | .hear type, scope =>
    pure ([.op type Core.receive.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
  | .draw type, scope =>
    pure ([.op type Core.coin.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
  | .given type, scope =>
    pure ([.op type Core.getCoin.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
  | .hearHandle kind statics, scope =>
    pure ([.op (.handle kind statics.naturals statics.families) (.ofKind kind .receive) statics
      []], scope.bind.onWire scope.depth)
  | .say type value, scope => do
    let level ← scope.level value
    pure ([.op Core.unit Core.send.key ⟨[], [type]⟩ [scope.at level]],
      (scope.extra.bindAt level).onWire level)
  | .sayHandle kind statics payload, scope => do
    let position ← scope.position payload
    pure ([.op (.handle kind statics.naturals statics.families) (.ofKind kind .send) statics
      [position]], scope.bind.onWire scope.depth)
  | .sendTo sender receiver type value, scope => do
    let level ← scope.level value
    let channel : StaticArgs :=
      ⟨[.parameter (addresses + sender), .parameter (addresses + receiver)], [type]⟩
    pure ([.op Core.unit Core.sendTo.key channel [scope.at level]], scope.extra.bindAt level)
  | .receiveFrom sender receiver type, scope =>
    let channel : StaticArgs :=
      ⟨[.parameter (addresses + sender), .parameter (addresses + receiver)], [type]⟩
    pure ([.op type Core.receiveFrom.key channel []], scope.bind)
  | .pass value, scope => do
    let level ← scope.level value
    pure ([], scope.bindAt level)
  | .shared action, scope => do
    let statement ← action.code scope
    pure ([statement], scope.bind)
  | .own action, scope => do
    let statement ← action.code scope
    pure ([statement], scope.bind)
  | .perform type key statics arguments, scope => do
    let positions ← arguments.mapM scope.position
    pure ([.op type key statics positions], scope.bind)
  | .check _ _ _, scope => pure ([], scope)
  | .branch form subject amongEveryone results arms, scope => do
    let cases : Option Ty :=
      if amongEveryone then some (.variant (LocalBlock.transcripts arms)) else none
    let type : Ty := .tuple (cases.toList ++ results)
    let selected ← scope.position subject
    let (bodies, sites) ← LocalBlock.programArms addresses base cases form.binds type 0 arms scope
    let branched := { scope.extra with sites }
    let (first, opened) : List Statement × CodeScope :=
      match cases with
      | some wire => ([.compute wire (.project 0 0)], branched.extra.onWire branched.depth)
      | none => ([], branched)
    let (rest, after) := CodeScope.unpack scope.depth cases.toList.length results opened
    pure (.branch type form selected bodies :: first ++ rest, after)
  | .loop bound carried over (.mk steps positions), scope => do
    let state : Ty := .tuple (carried.map (·.1))
    let round : Ty := .tuple (Local.wires steps)
    let started := scope.extra
    let read ← over.mapM scope.level
    let items := over.foldl (fun inner _ => inner.bind) { started with wire := [] }
    let (opening, inner) :=
      CodeScope.unpack items.depth 0 (carried.map (·.1.atCarried)) items.extra
    let (statements, last) ← Local.programs addresses base steps inner
    let next ← positions.mapM last.extra.position
    let initial ← carried.mapM (scope.position ·.2)
    let closing : List Statement :=
      [.compute round (.tuple last.wirePositions),
       .compute state.atNext (.tuple next),
       .compute (.tuple [state.atNext, round]) (.tuple [0, 1])]
    let looped := { started.extra with sites := last.sites }
    let (finals, after) :=
      CodeScope.unpack looped.depth 0 (carried.map (·.1.atRound bound (.literal 0))) looped.extra
    pure ([.compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence round bound]) bound state 0
        (read.map started.at) round (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals ++
      [.compute (.sequence round bound) (.project (after.at started.depth) 1)],
      after.bind.onWire after.depth)
  | .invoke protocol naturals players claim witnesses _ output transcript results, scope => do
    let own : Ty := .tuple results
    let claimed ← scope.position claim
    let given ← witnesses.mapM scope.position
    let site : CallSite := ⟨protocol, naturals, players⟩
    let instruction : Statement :=
      .call (.tuple [transcript, output, own]) (base + scope.sites.size)
        (naturals ++ players.map (.parameter <| addresses + ·)) (claimed :: given)
    -- Unpack transcript and output, then bind each private result of the group separately.
    let called := { scope.extra with sites := scope.sites.push site }
    let recorded := (called.extra.onWire called.depth).bindAt called.depth
    let (rest, after) := CodeScope.unpack (called.depth + 2) 0 results recorded.bind.extra
    pure (instruction ::
      .compute transcript (.project 0 0) ::
      .compute output (.project 1 1) ::
      .compute own (.project 2 2) :: rest, after)
termination_by structural step => step

/-- The statements of local steps in the live code of a group. -/
def Local.programs (addresses base : Nat) :
    List Local → CodeScope → Except ProjectError (List Statement × CodeScope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.program addresses base scope
    let (others, after) ← Local.programs addresses base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch in the live code of a group, and the calls so far. An arm yields the
tuple of its transcript's case, if the branch is among everyone (`cases` is then the variant of
the arms' transcripts), and of the results that the group holds. -/
def LocalBlock.programArms (addresses base : Nat) (cases : Option Ty) (payload : Nat)
    (type : Ty) : Nat → List LocalBlock → CodeScope →
    Except ProjectError (List Body × Array CallSite)
  | _, [], scope => pure ([], scope.sites)
  | index, .mk steps positions :: rest, scope => do
    let inner := { (if payload == 0 then scope else scope.bind) with wire := [] }
    let (statements, last) ← Local.programs addresses base steps inner
    let (closing, closed) : List Statement × CodeScope :=
      match cases with
      | some wire =>
        ([.compute (.tuple (Local.wires steps)) (.tuple last.wirePositions),
          .compute wire (.inject index 0)], last.extra.extra)
      | none => ([], last)
    let held ← positions.mapM closed.position
    let items := (if cases.isSome then [0] else []) ++ held
    let (bodies, sites) ← LocalBlock.programArms addresses base cases payload type (index + 1)
      rest { scope with sites := last.sites }
    pure (.mk (statements ++ closing ++ [.compute type (.tuple items)]) 0 :: bodies, sites)
termination_by structural _ blocks => blocks

end

/-- The scope at the start of a view's code: the claim and the witnesses of the group's roles,
each a parameter of the code. -/
def CodeScope.start (count : Nat) : CodeScope :=
  { context := (List.range count).reverse, depth := count }

/-- **The live code of a group**, a fold of its view: the body and its calls. It is given the
claim and the witnesses of the group's roles, and gives the transcript, the output claim and
the tuple of the results of the group's roles. -/
def View.programBody (view : View) (signature : DescriptionSignature) (set : RoleSet)
    (base : Nat) : Except ProjectError (Body × Array CallSite) := do
  let (statements, last) ←
    Local.programs set.addresses base view.body.steps (CodeScope.start view.start.length)
  match view.body.results with
  | [] => throw .results
  | claim :: results =>
    let own : Ty := .tuple ((set.inside signature).map (·.result))
    let kept ← results.mapM last.extra.position
    let output ← last.extra.extra.position claim
    let wire := view.transcript
    let closing : List Statement :=
      [.compute wire (.tuple last.wirePositions),
       .compute own (.tuple kept),
       .compute (.tuple [wire, signature.output, own]) (.tuple [1, output, 0])]
    pure (.mk (statements ++ closing) 0, last.sites)

/-- Unpacking binds one value of the local description for each part and changes nothing
else that a call site or the wire reads. -/
theorem CodeScope.unpack_scope (level : Nat) :
    (part : Nat) → (types : List Ty) → (scope : CodeScope) →
      (CodeScope.unpack level part types scope).2.context.drop types.length = scope.context ∧
        (CodeScope.unpack level part types scope).2.wire = scope.wire ∧
        (CodeScope.unpack level part types scope).2.sites = scope.sites
  | _, [], _ => ⟨rfl, rfl, rfl⟩
  | part, _ :: rest, scope => by
    have later := CodeScope.unpack_scope level (part + 1) rest scope.bind
    simp only [CodeScope.unpack, List.length_cons, ← List.drop_drop]
    exact ⟨by rw [later.1]; rfl, later.2.1, later.2.2⟩

/-- Every group, including the observer with no roles, records the child's transcript on the
wire. After the values of its private results come the output, the transcript and the whole
earlier context, and the call adds its site. -/
theorem Local.program_invoke {addresses base protocol claim : Nat} {naturals : List Size}
    {players witnesses : List Nat} {played : List Bool} {output transcript : Ty}
    {results : List Ty} {before after : CodeScope} {code : List Statement}
    (built : Local.program addresses base
      (.invoke protocol naturals players claim witnesses played output transcript results) before =
      .ok (code, after)) :
    after.wire = (before.depth + 1) :: before.wire ∧
    after.sites = before.sites.push ⟨protocol, naturals, players⟩ ∧
    after.context.drop results.length =
      (before.depth + 2) :: (before.depth + 1) :: before.context := by
  simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
  cases claimed : before.position claim <;> simp only [claimed] at built
  · cases built
  cases given : witnesses.mapM before.position <;> simp only [given] at built
  · cases built
  obtain ⟨_, rfl⟩ := Except.ok.inj built
  have unpacked := CodeScope.unpack_scope (before.depth + 1 + 2) 0 results
    ((({ before.extra with sites := before.sites.push ⟨protocol, naturals, players⟩ }.extra.onWire
      (before.depth + 1)).bindAt (before.depth + 1)).bind.extra)
  exact ⟨unpacked.2.1, unpacked.2.2, unpacked.1⟩

/-! ## The decision's code -/

mutual

/-- The statements of a local step of the view of no role in the decision's code. -/
def Local.decision (base : Nat) :
    Local → CodeScope → Except ProjectError (List Statement × CodeScope)
  | .hear type, scope => pure ([scope.read type], scope.bind.taken)
  | .draw type, scope => pure ([scope.read type], scope.bind.taken)
  | .given type, scope => pure ([scope.read type], scope.bind.taken)
  | .hearHandle kind statics, scope =>
    pure ([scope.read (.handle kind statics.naturals statics.families)], scope.bind.taken)
  | .shared action, scope => do
    let statement ← action.code scope
    pure ([statement], scope.bind)
  | .check slot naturals arguments, scope => do
    let positions ← arguments.mapM scope.position
    pure ([.call .bool slot naturals positions,
      .branch Core.unit .boolean 0
        [ending .reject Core.unit,
         .mk [.compute Core.unit (.tuple [])] 0]],
      scope.extra.extra)
  | .branch form subject _ results arms, scope => do
    let cases := LocalBlock.transcripts arms
    let type : Ty := .tuple results
    let taken := scope.extra.taken
    let selected ← taken.position subject
    let (bodies, sites) ←
      LocalBlock.decisionArms base form.binds cases.length type 0 arms taken
    let (rest, after) := CodeScope.unpack taken.depth 0 results { taken.extra with sites }
    pure (scope.read (.variant cases) :: .branch type form selected bodies :: rest, after)
  | .loop bound carried over (.mk steps positions), scope => do
    let state : Ty := .tuple (carried.map (·.1))
    let round : Ty := .tuple (Local.wires steps)
    let taken := scope.extra.taken
    let started := taken.extra
    let read ← over.mapM taken.level
    let items := over.foldl (fun inner _ => inner.bind) started
    let (opening, inner) :=
      CodeScope.unpack (items.depth + 1) 0 (carried.map (·.1.atCarried)) items.extra.extra
    let reading := { inner with source := items.depth, entry := 0 }
    let (statements, last) ← Local.decisions base steps reading
    let next ← positions.mapM last.position
    let initial ← carried.mapM (taken.position ·.2)
    let closing : List Statement :=
      [.compute state.atNext (.tuple next),
       .compute Core.unit (.tuple []),
       .compute (.tuple [state.atNext, Core.unit]) (.tuple [1, 0])]
    let looped :=
      { started.extra with sites := last.sites, source := scope.source, entry := taken.entry }
    let (finals, after) :=
      CodeScope.unpack looped.depth 0 (carried.map (·.1.atRound bound (.literal 0))) looped.extra
    pure ([scope.read (.sequence round bound),
      .compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence Core.unit bound]) bound state 0
        ((read ++ [scope.depth]).map started.at) Core.unit
        (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals,
      after.bindAt scope.depth)
  | .invoke protocol naturals players claim _ _ output transcript _, scope => do
    let taken := scope.extra.taken
    let claimed ← taken.position claim
    let site : CallSite := ⟨protocol, naturals, players⟩
    let instruction : Statement :=
      .call output (base + scope.sites.size) naturals [claimed, 0]
    pure ([scope.read transcript, instruction],
      { (taken.bindAt scope.depth).bind with sites := scope.sites.push site })
  -- The steps of a role, which the view of no role does not have.
  | _, scope => pure ([], scope)
termination_by structural step => step

/-- The statements of local steps in the decision's code. -/
def Local.decisions (base : Nat) :
    List Local → CodeScope → Except ProjectError (List Statement × CodeScope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.decision base scope
    let (others, after) ← Local.decisions base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch among everyone in the decision's code, and the calls so far. The arm
that the subject selects opens the transcript's case; in its own case it decides the arm, and
the other cases are rejected. The transcript's case is the scope's latest value. -/
def LocalBlock.decisionArms (base : Nat) (payload : Nat) (count : Nat) (type : Ty) :
    Nat → List LocalBlock → CodeScope → Except ProjectError (List Body × Array CallSite)
  | _, [], scope => pure ([], scope.sites)
  | index, .mk steps positions :: rest, scope => do
    let arm := if payload == 0 then scope else scope.bind
    let reading := { arm.extra with source := arm.depth, entry := 0 }
    let (statements, last) ← Local.decisions base steps reading
    let held ← positions.mapM last.position
    let own : Body := .mk (statements ++ [.compute type (.tuple held)]) 0
    let (bodies, sites) ← LocalBlock.decisionArms base payload count type (index + 1) rest
      { scope with sites := last.sites }
    pure (.mk [.branch type .variant (arm.at (scope.depth - 1))
        (List.replicate index (otherArm type) ++ own ::
          List.replicate (count - index - 1) (otherArm type))] 0 :: bodies, sites)
termination_by structural _ blocks => blocks

end

/-- **The decision's code**, a fold of the view of no role: the body and its calls. It is given
the claim and the transcript, and gives the output claim. -/
def View.decisionBody (view : View) (base : Nat) :
    Except ProjectError (Body × Array CallSite) := do
  let (statements, last) ← Local.decisions base view.body.steps
    { context := [0], depth := 2, source := 1 }
  match view.body.results with
  | [] => throw .results
  | claim :: _ =>
    let result ← last.position claim
    pure (.mk statements result, last.sites)


/-- The decision reads one entry of its transcript at a call, keeps the child's transcript and
then its output in the public context, and adds the call's site; the private results are no
value of the view of no role. -/
theorem Local.decision_invoke {base protocol claim : Nat} {naturals : List Size}
    {players witnesses : List Nat} {played : List Bool} {output transcript : Ty}
    {results : List Ty} {before after : CodeScope} {code : List Statement}
    (built : Local.decision base
      (.invoke protocol naturals players claim witnesses played output transcript results) before =
      .ok (code, after)) :
    after.entry = before.entry + 1 ∧
    after.sites = before.sites.push ⟨protocol, naturals, players⟩ ∧
    after.context = (before.depth + 1) :: before.depth :: before.context := by
  simp only [Local.decision, bind, Except.bind, pure, Except.pure] at built
  cases claimed : before.extra.taken.position claim <;> simp only [claimed] at built
  · cases built
  obtain ⟨_, rfl⟩ := Except.ok.inj built
  exact ⟨rfl, rfl, rfl⟩

end

end Quod.Datum
