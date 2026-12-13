module

public import Quod.Description.Description
public import Quod.Datum.Core

/-!
# The programs of a description

A description gives four things, each by one structural function from data to data: the
type of its public transcript, the program of a set of roles, the interface of a set of roles
and the decision. The program and the decision are given where the description has them, and
an error otherwise: no function here puts a value in the place of one that the description
does not give.

- `Protocol.transcript`: the type of what is public on the wire, in order: a value sent
  publicly, the handle of an oracle message, a coin; the transcript of a called description;
  for a loop the sequence of the rounds' transcripts, whose item type may mention the round;
  for a branch among everyone the variant of the arms' transcripts.
- `project description roles`: the definition that the roles of the list run during the
  interaction. A step of a role in the list stays. What a role of the list says in public is
  `send`, a coin `coin`; what a role outside says is `receive`, `getCoin`. A private send from
  inside to outside is `sendTo` on the channel of the two roles, from outside to inside
  `receiveFrom`, and inside it is a binding. A step of a role outside is dropped, and a told
  check is dropped. A value is renumbered: a position of the program counts only what the
  roles hold. Its naturals are the description's and then the address of each role, by which
  a channel is named; a description that is called gets the addresses of the roles that play
  its own. Its parameters are the claim and the witnesses of the roles; its result is the
  transcript, the output claim and the roles' own results. At all roles nothing is dropped:
  that program is the joint one, and what is said in public is still its operations.
- `DescriptionSignature.interface`: the operations that the program of a set of roles leaves
  unbound, from the records of the roles.
- `decision description`: the definition that decides after the interaction, from the claim
  and the transcript: it reads the public values off the transcript, computes the shared
  values again, calls each told check and rejects where one is false, and returns the output
  claim. Every side runs this same program, under the package that answers its queries on that
  side. A transcript whose case is not the arm that the subject selects does not come from
  the interaction, but whoever gives the transcript can give such a one; there the decision
  rejects.

A program of a description that calls another calls that one's program by a slot; its slots
are the description's and then one for each call, in order. It runs no body under a package:
a step holds no statement, so a program and a decision have no package in their headers.

The description has the program of a set of roles where its shape holds, which does not
depend on the set (the roles and holders of each block, and how many values each block
yields: `Protocol.shape`), and every value that a step of a role of the set uses is in scope
and held by a role of the set. A step of a branch that not everyone takes is of the branch's
roles alone, and so is what the branch yields: another role's program leaves such a branch
out, so a step in it that concerned that role, or a value of it that the role held, would be
lost. A role holds what it uses exactly when the program of that role alone exists.

SKELETON: real.
-/

namespace Quod.Datum

@[expose] public section

/-! ## The transcript's type -/

mutual

/-- What a step puts on the public wire. -/
def Step.wire : Step → List Ty
  | .own _ _ => []
  | .perform _ _ _ _ _ => []
  | .shared _ => []
  | .send _ type _ => [type]
  | .sendTo _ _ _ _ => []
  | .sendOracle _ kind statics _ => [.handle kind statics.naturals statics.families]
  | .coin _ type => [type]
  | .tell _ _ _ => []
  | .branch roles _ _ _ arms =>
    match roles with
    | .everyone => [.variant (Protocol.transcripts arms)]
    | .roles _ => []
  | .loop bound _ _ body => [.sequence body.transcript bound]
  | .call _ _ _ _ _ _ _ transcript => [transcript]
termination_by structural step => step

/-- What steps put on the public wire, in order. -/
def Step.wires : List Step → List Ty
  | [] => []
  | step :: rest => step.wire ++ Step.wires rest
termination_by structural steps => steps

/-- The type of the public transcript of a block. -/
def Protocol.transcript : Protocol → Ty
  | .mk steps _ => .tuple (Step.wires steps)
termination_by structural protocol => protocol

/-- The transcripts of the arms of a branch. -/
def Protocol.transcripts : List Protocol → List Ty
  | [] => []
  | protocol :: rest => protocol.transcript :: Protocol.transcripts rest
termination_by structural protocols => protocols

end

/-! ## The calls of a block, in order -/

mutual

/-- The calls of a step: the slot and the roles that play the callee's. -/
def Step.calls : Step → List (Nat × List Nat)
  | .branch _ _ _ _ arms => Protocol.callsAll arms
  | .loop _ _ _ body => body.calls
  | .call protocol _ roles _ _ _ _ _ => [(protocol, roles)]
  | _ => []
termination_by structural step => step

/-- The calls of steps, in order. -/
def Step.callsAll : List Step → List (Nat × List Nat)
  | [] => []
  | step :: rest => step.calls ++ Step.callsAll rest
termination_by structural steps => steps

/-- The calls of a block, in order. -/
def Protocol.calls : Protocol → List (Nat × List Nat)
  | .mk steps _ => Step.callsAll steps
termination_by structural protocol => protocol

/-- The calls of the arms of a branch, in order. -/
def Protocol.callsAll : List Protocol → List (Nat × List Nat)
  | [] => []
  | protocol :: rest => protocol.calls ++ Protocol.callsAll rest
termination_by structural protocols => protocols

end

/-! ## What a description must be

A description has programs where three things hold of it, and no function below gives a value
where one fails: it gives the error. The first two are of the description alone, whatever the
set of roles, and are found by one function, `Protocol.shape`:

- *Roles and holders.* Every role that a step names is a role of the description. A block is
  among roles: the body of a description and the body of a loop among everyone, an arm of a
  branch among the roles of the branch. A step of a block is of roles of the block; a step in
  which every role has a part (a computation of every role, what is said in public, a coin, a
  told check, a loop, a call of a description, a branch among everyone) is of a block among
  everyone. What a block yields is held by roles of the block, and by at least one: a value
  that no role holds is no value of the joint environment, and a branch among no role is run
  by no program.
- *Places.* A block yields as many values as its place takes: an arm, the results of its
  branch; the body of a loop, the values it carries; the body of a description, the output
  claim and a result for each role. A call gives a witness and a result for each player.

The third depends on the set of roles, so it is found while the program is made: a step uses
only values that are in scope and that a role of the program holds. -/

/-- Why a description has no program for a set of roles, or no decision. -/
inductive ProjectError where
  /-- A step uses a value of the joint environment that the program does not hold: it is not
  in scope, or no role of the program holds it. -/
  | notHeld (value : Nat)
  /-- A step names a role that the description does not have. -/
  | noRole (role : Nat)
  /-- A step of a branch that not everyone takes is not of the branch's roles alone, or a
  value that the branch yields is held by a role outside them. -/
  | outsideBranch
  /-- A branch is among no role, or a value that a block yields is held by none. -/
  | noHolder
  /-- A call names no description among those called, or gives another number of players,
  witnesses or results than the called description has roles. -/
  | call (protocol : Nat)
  /-- A block yields another number of values than its place takes. -/
  | results
  deriving DecidableEq

/-- A role of a description of `count` roles. -/
def roleBelow (count role : Nat) : Except ProjectError Unit :=
  if role < count then pure () else throw (.noRole role)

/-- The holders are roles of a description of `count` roles, at least one, and all of them
are among `allowed`, the roles of the block. -/
def Holders.within (holders : Holders) (count : Nat) (allowed : Holders) :
    Except ProjectError Unit :=
  match holders with
  | .everyone => if allowed.isEveryone then pure () else throw .outsideBranch
  | .roles [] => throw .noHolder
  | .roles members => do
    members.forM (roleBelow count)
    match allowed with
    | .everyone => pure ()
    | .roles outer => if members.all outer.contains then pure () else throw .outsideBranch

/-- Every role has a part in the step, so its block is among everyone. -/
abbrev amongEveryone (count : Nat) (allowed : Holders) : Except ProjectError Unit :=
  Holders.everyone.within count allowed

/-- The step is of these roles, which are roles of its block. -/
abbrev amongRoles (count : Nat) (allowed : Holders) (roles : List Nat) :
    Except ProjectError Unit :=
  (Holders.roles roles).within count allowed

mutual

/-- The roles and the places of a step of a block among `allowed`, in a description of
`count` roles. -/
def Step.shape (count : Nat) (allowed : Holders) : Step → Except ProjectError Unit
  | .own role _ => amongRoles count allowed [role]
  | .perform role _ _ _ _ => amongRoles count allowed [role]
  | .shared _ => amongEveryone count allowed
  | .send sender _ _ => do
    roleBelow count sender
    amongEveryone count allowed
  | .sendTo sender receiver _ _ => amongRoles count allowed [sender, receiver]
  | .sendOracle sender _ _ _ => do
    roleBelow count sender
    amongEveryone count allowed
  | .coin verifier _ => do
    roleBelow count verifier
    amongEveryone count allowed
  | .tell _ _ _ => amongEveryone count allowed
  | .branch roles _ _ results arms => do
    roles.within count allowed
    results.forM (·.holders.within count roles)
    Protocol.shapes count roles results.length arms
  | .loop _ carried _ body => do
    amongEveryone count allowed
    carried.forM (·.holders.within count .everyone)
    body.shape count .everyone carried.length
  | .call protocol _ roles _ witnesses _ results _ => do
    amongEveryone count allowed
    roles.forM (roleBelow count)
    if witnesses.length = roles.length ∧ results.length = roles.length then pure ()
    else throw (.call protocol)
termination_by structural step => step

/-- The shape of each step. -/
def Step.shapes (count : Nat) (allowed : Holders) : List Step → Except ProjectError Unit
  | [] => pure ()
  | step :: rest => do
    step.shape count allowed
    Step.shapes count allowed rest
termination_by structural steps => steps

/-- The shape of a block among `allowed` that yields `places` values. -/
def Protocol.shape (count : Nat) (allowed : Holders) (places : Nat) :
    Protocol → Except ProjectError Unit
  | .mk steps results => do
    Step.shapes count allowed steps
    if results.length = places then pure () else throw .results
termination_by structural protocol => protocol

/-- The shape of each arm. -/
def Protocol.shapes (count : Nat) (allowed : Holders) (places : Nat) :
    List Protocol → Except ProjectError Unit
  | [] => pure ()
  | protocol :: rest => do
    protocol.shape count allowed places
    Protocol.shapes count allowed places rest
termination_by structural protocols => protocols

end

/-- The shape of a description: its body is among everyone, and yields the output claim and
a result for each role. -/
def Description.shape (description : Description) : Except ProjectError Unit :=
  description.body.shape description.signature.roles.length .everyone
    (1 + description.signature.roles.length)

/-- The called description of each call of a description, in order, with the roles that play
its own: as many as it has. -/
def Description.callees (description : Description) :
    Except ProjectError (List (DescriptionSignature × List Nat)) :=
  description.body.calls.mapM fun (protocol, players) =>
    match description.protocols[protocol]? with
    | some callee =>
      if players.length = callee.roles.length then pure (callee, players)
      else throw (.call protocol)
    | none => throw (.call protocol)

/-! ## Signatures of the programs -/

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

/-- The set of the roles of a called description that the caller's set plays: the roles whose
player is in the set. -/
def RoleSet.called (set : RoleSet) (callee : DescriptionSignature) (players : List Nat) :
    RoleSet :=
  RoleSet.of callee ((players.zipIdx.filter fun (player, _) => set.has player).map (·.2))

/-- The signature of the decision. -/
def DescriptionSignature.decision (signature : DescriptionSignature) : Signature where
  naturals := signature.naturals
  parameters := [signature.claim, signature.transcript]
  result := signature.output
  interface := signature.decisionInterface

/-! ## Scopes -/

/-- Whether a role of the set holds the value. -/
def Holders.among (holders : Holders) (set : RoleSet) : Bool :=
  match holders with
  | .everyone => true
  | .roles members => members.any set.has

/-- Where a translation stands. A level counts the program's values from the first; a position
is a distance from the use. -/
structure Scope where
  /-- For each value of the joint environment, the nearest first: the level of the program's
  value that is it, if the program holds it. -/
  context : List (Option Nat)
  /-- The number of the program's values in scope. -/
  depth : Nat
  /-- The levels of the wire values of the block so far, the latest first. -/
  wire : List Nat := []
  /-- The level of the transcript that a decision reads, and the entry it reads next. -/
  source : Nat := 0
  entry : Nat := 0
  /-- The number of calls passed. -/
  calls : Nat := 0

/-- The position of the program's value at a level. -/
def Scope.at (scope : Scope) (level : Nat) : Nat :=
  scope.depth - 1 - level

/-- The level in the program of a value of the joint environment. There is none where the
value is not in scope or the program does not hold it. -/
def Scope.level (scope : Scope) (joint : Nat) : Except ProjectError Nat :=
  match scope.context[joint]? with
  | some (some level) => pure level
  | _ => throw (.notHeld joint)

/-- Whether each value of the joint environment that a loop is over is in scope. One that the
program does not hold is no error: the program's loop is not over it. -/
def Scope.over (scope : Scope) (joints : List Nat) : Except ProjectError Unit :=
  joints.forM fun joint =>
    if scope.context[joint]?.isSome then pure () else throw (.notHeld joint)

/-- The position in the program of a value of the joint environment. -/
def Scope.position (scope : Scope) (joint : Nat) : Except ProjectError Nat :=
  scope.at <$> scope.level joint

/-- After a statement of the program that binds a value of the joint environment. -/
def Scope.bind (scope : Scope) : Scope :=
  { scope with context := some scope.depth :: scope.context, depth := scope.depth + 1 }

/-- After a statement of the program that binds no value of the joint environment. -/
def Scope.extra (scope : Scope) : Scope :=
  { scope with depth := scope.depth + 1 }

/-- After a step whose value the program does not hold. -/
def Scope.skip (scope : Scope) : Scope :=
  { scope with context := none :: scope.context }

/-- After a step whose value is the program's value at a level. -/
def Scope.bindAt (scope : Scope) (level : Nat) : Scope :=
  { scope with context := some level :: scope.context }

/-- The program's value at a level is on the wire. -/
def Scope.onWire (scope : Scope) (level : Nat) : Scope :=
  { scope with wire := level :: scope.wire }

/-- The positions of the wire values of the block, in order. -/
def Scope.wirePositions (scope : Scope) : List Nat :=
  scope.wire.reverse.map scope.at

/-- The parts of the tuple at `level`, from part `start`, bound one by one: a part that the
program holds is a value of the joint environment; the others are not in the tuple. -/
def Scope.unpack (level : Nat) : Nat → List (Bool × Ty) → Scope → List Statement × Scope
  | _, [], scope => ([], scope)
  | part, (true, type) :: rest, scope =>
    let (statements, after) := Scope.unpack level (part + 1) rest scope.bind
    (.compute type (.project (scope.at level) part) :: statements, after)
  | part, (false, _) :: rest, scope => Scope.unpack level part rest scope.skip

/-- The positions of the values whose mark is true: a mark for each value. -/
def Scope.held (scope : Scope) : List Bool → List Nat → Except ProjectError (List Nat)
  | [], [] => pure []
  | true :: marks, joint :: rest => do
    let first ← scope.position joint
    let others ← scope.held marks rest
    pure (first :: others)
  | false :: marks, _ :: rest => scope.held marks rest
  | _, _ => throw .results

/-- The statement of an action in a scope. -/
def Action.statement (scope : Scope) : Action → Except ProjectError Statement
  | .compute type value => .compute type <$> value.rename scope.position
  | .call type slot naturals arguments =>
    .call type slot naturals <$> arguments.mapM scope.position

/-! ## The program of a set of roles -/

mutual

/-- The statements of a step in the program of `set`. `base` is the slot of the first call. -/
def Step.program (set : RoleSet) (base : Nat) :
    Step → Scope → Except ProjectError (List Statement × Scope)
  | .own role action, scope =>
    if set.has role then do
      let statement ← action.statement scope
      pure ([statement], scope.bind)
    else pure ([], scope.skip)
  | .perform role type key statics arguments, scope =>
    if set.has role then do
      let positions ← arguments.mapM scope.position
      pure ([.op type key statics positions], scope.bind)
    else pure ([], scope.skip)
  | .shared action, scope => do
    let statement ← action.statement scope
    pure ([statement], scope.bind)
  | .send sender type value, scope =>
    if set.has sender then do
      let level ← scope.level value
      pure ([.op Core.unit Core.send.key ⟨[], [type]⟩ [scope.at level]],
        (scope.extra.bindAt level).onWire level)
    else pure ([.op type Core.receive.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
  | .sendTo sender receiver type value, scope =>
    let channel : StaticArgs := ⟨[set.address sender, set.address receiver], [type]⟩
    match set.has sender, set.has receiver with
    | true, true => do
      let level ← scope.level value
      pure ([], scope.bindAt level)
    | true, false => do
      let level ← scope.level value
      pure ([.op Core.unit Core.sendTo.key channel [scope.at level]], scope.extra.bindAt level)
    | false, true => pure ([.op type Core.receiveFrom.key channel []], scope.bind)
    | false, false => pure ([], scope.skip)
  | .sendOracle sender kind statics payload, scope =>
    let handle : Ty := .handle kind statics.naturals statics.families
    if set.has sender then do
      let position ← scope.position payload
      pure ([.op handle (.ofKind kind .send) statics [position]], scope.bind.onWire scope.depth)
    else pure ([.op handle (.ofKind kind .receive) statics []], scope.bind.onWire scope.depth)
  | .coin verifier type, scope =>
    pure ([.op type (if set.has verifier then Core.coin.key else Core.getCoin.key) ⟨[], [type]⟩ []],
      scope.bind.onWire scope.depth)
  | .tell _ _ _, scope => pure ([], scope)
  | .branch roles form subject results arms, scope =>
    if roles.among set then do
      let marks := results.map (·.holders.among set)
      let cases : Option Ty :=
        if roles.isEveryone then some (.variant (Protocol.transcripts arms)) else none
      let type : Ty :=
        .tuple (cases.toList ++ ((results.filter (·.holders.among set)).map (·.type)))
      let selected ← scope.position subject
      let (bodies, calls) ← Protocol.arms set base cases form.binds type marks 0 arms scope
      let branched := { scope.extra with calls := calls }
      let (first, opened) : List Statement × Scope :=
        match cases with
        | some wire => ([.compute wire (.project 0 0)], branched.extra.onWire branched.depth)
        | none => ([], branched)
      let (rest, after) :=
        Scope.unpack scope.depth cases.toList.length (marks.zip (results.map (·.type))) opened
      pure (.branch type form selected bodies :: first ++ rest, after)
    else pure ([], results.foldl (fun scope _ => scope.skip) scope)
  | .loop bound carried over (.mk steps positions), scope => do
    let marks := carried.map (·.holders.among set)
    let held := carried.filter (·.holders.among set)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let started := scope.extra
    scope.over over
    let read := over.filterMap fun joint => (scope.context[joint]?).join
    let items := over.foldl (fun inner joint =>
      match scope.context[joint]? with
      | some (some _) => inner.bind
      | _ => inner.skip) { started with wire := [] }
    let (opening, inner) :=
      Scope.unpack items.depth 0 (marks.zip (carried.map (·.type.atCarried))) items.extra
    let (statements, last) ← Step.programs set base steps inner
    let next ← last.extra.held marks positions
    let initial ← held.mapM (scope.position ·.initial)
    let closing : List Statement :=
      [.compute round (.tuple last.wirePositions),
       .compute state.atNext (.tuple next),
       .compute (.tuple [state.atNext, round]) (.tuple [0, 1])]
    let looped := { started.extra with calls := last.calls }
    let (finals, after) :=
      Scope.unpack looped.depth 0
        (marks.zip (carried.map (·.type.atRound bound (.literal 0)))) looped.extra
    pure ([.compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence round bound]) bound state 0
        (read.map started.at) round (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals ++
      [.compute (.sequence round bound) (.project (after.at started.depth) 1)],
      after.bind.onWire after.depth)
  | .call _ naturals roles claim witnesses output results transcript, scope => do
    let marks := roles.map set.has
    let own : Ty := .tuple (((marks.zip results).filter (·.1)).map (·.2))
    let called := scope.extra
    let (rest, after) :=
      Scope.unpack (called.depth + 2) 0 (marks.zip results)
        (called.extra.onWire called.depth).bind.extra
    let claimed ← scope.position claim
    let given ← scope.held marks witnesses
    pure (.call (.tuple [transcript, output, own]) (base + scope.calls)
        (naturals ++ roles.map set.address) (claimed :: given) ::
      .compute transcript (.project 0 0) ::
      .compute output (.project 1 1) ::
      .compute own (.project 2 2) :: rest,
      { after with calls := after.calls + 1 })
termination_by structural step => step

/-- The statements of steps in the program of `set`. -/
def Step.programs (set : RoleSet) (base : Nat) :
    List Step → Scope → Except ProjectError (List Statement × Scope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.program set base scope
    let (others, after) ← Step.programs set base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch in the program of `set`, and the number of calls passed. An arm
yields the tuple of its transcript's case, if the branch is among everyone (`cases` is then
the variant of the arms' transcripts), and of the results that the set holds. -/
def Protocol.arms (set : RoleSet) (base : Nat) (cases : Option Ty) (payload : Nat) (type : Ty)
    (marks : List Bool) : Nat → List Protocol → Scope → Except ProjectError (List Body × Nat)
  | _, [], scope => pure ([], scope.calls)
  | index, .mk steps positions :: rest, scope => do
    let inner := { (if payload == 0 then scope else scope.bind) with wire := [] }
    let (statements, last) ← Step.programs set base steps inner
    let (closing, closed) : List Statement × Scope :=
      match cases with
      | some wire =>
        ([.compute (.tuple (Step.wires steps)) (.tuple last.wirePositions),
          .compute wire (.inject index 0)], last.extra.extra)
      | none => ([], last)
    let held ← closed.held marks positions
    let items := (if cases.isSome then [0] else []) ++ held
    let (bodies, calls) ←
      Protocol.arms set base cases payload type marks (index + 1) rest
        { scope with calls := last.calls }
    pure (.mk (statements ++ closing ++ [.compute type (.tuple items)]) 0 :: bodies, calls)
termination_by structural _ protocols => protocols

end

/-- The scope at the start of a description's body in the program of `set`: the claim, and
the witnesses of the roles of the set. -/
def Scope.start (set : RoleSet) : Scope :=
  (List.range set.count).foldl
    (fun scope role => if set.has role then scope.bind else scope.skip)
    { context := [some 0], depth := 1 }

/-- The definition that the roles of `roles` run during the interaction; the error where the
description has none for them. -/
def project (description : Description) (roles : List Nat) : Except ProjectError Def := do
  let signature := description.signature
  description.shape
  roles.forM (roleBelow signature.roles.length)
  let callees ← description.callees
  let set := RoleSet.of signature roles
  match description.body with
  | .mk steps positions =>
    let (statements, last) ←
      Step.programs set description.slots.length steps (Scope.start set)
    match positions with
    | [] => throw .results
    | claim :: results =>
      let marks := (List.range set.count).map set.has
      let own : Ty := .tuple ((set.inside signature).map (·.result))
      let kept ← last.extra.held marks results
      let output ← last.extra.extra.position claim
      pure
        { vocabulary := description.vocabulary
          families := description.families
          interfaces := description.interfaces
          slots := description.slots ++ callees.map fun (callee, players) =>
            callee.program (set.called callee players)
          packages := []
          signature := signature.program set
          body := .mk (statements ++
            [.compute (.tuple (Step.wires steps)) (.tuple last.wirePositions),
             .compute own (.tuple kept),
             .compute (.tuple [.tuple (Step.wires steps), signature.output, own])
               (.tuple [1, output, 0])]) 0 }

/-! ## The decision -/

/-- The value of type `type` that the decision reads next off its transcript. -/
def Scope.read (scope : Scope) (type : Ty) : Statement :=
  .compute type (.project (scope.at scope.source) scope.entry)

/-- A body that ends the run by an exit: from the value that the exit does not bind it gives
the value of type `type`. -/
def ending (which : Exit) (type : Ty) : Body :=
  .mk [.exit which, .branch type .variant 0 []] 0

/-- What a decision does where the transcript's case is of another arm than the subject
selects: it rejects. The transcript is given to the decision, so this is a case that the giver
can reach, and a stop is no verdict on what was given: only a rejection says that the
transcript is not accepted. -/
abbrev otherArm (type : Ty) : Body := ending .reject type

mutual

/-- The statements of a step in the decision. -/
def Step.decision (base : Nat) : Step → Scope → Except ProjectError (List Statement × Scope)
  | .own _ _, scope => pure ([], scope.skip)
  | .perform _ _ _ _ _, scope => pure ([], scope.skip)
  | .shared action, scope => do
    let statement ← action.statement scope
    pure ([statement], scope.bind)
  | .send _ type _, scope =>
    pure ([scope.read type], { scope.bind with entry := scope.entry + 1 })
  | .sendTo _ _ _ _, scope => pure ([], scope.skip)
  | .sendOracle _ kind statics _, scope =>
    pure ([scope.read (.handle kind statics.naturals statics.families)],
      { scope.bind with entry := scope.entry + 1 })
  | .coin _ type, scope =>
    pure ([scope.read type], { scope.bind with entry := scope.entry + 1 })
  | .tell check naturals arguments, scope => do
    let positions ← arguments.mapM scope.position
    pure ([.call .bool check naturals positions,
      .branch Core.unit .boolean 0
        [ending .reject Core.unit,
         .mk [.compute Core.unit (.tuple [])] 0]],
      scope.extra.extra)
  | .branch roles form subject results arms, scope =>
    match roles with
    | .roles _ => pure ([], results.foldl (fun scope _ => scope.skip) scope)
    | .everyone => do
      let marks := results.map (·.holders.isEveryone)
      let cases := Protocol.transcripts arms
      let type : Ty := .tuple ((results.filter (·.holders.isEveryone)).map (·.type))
      let taken := { scope.extra with entry := scope.entry + 1 }
      let selected ← taken.position subject
      let (bodies, calls) ←
        Protocol.decisions base form.binds cases.length type marks 0 arms taken
      let (rest, after) :=
        Scope.unpack taken.depth 0 (marks.zip (results.map (·.type)))
          { taken.extra with calls := calls }
      pure (scope.read (.variant cases) :: .branch type form selected bodies :: rest, after)
  | .loop bound carried over (.mk steps positions), scope => do
    let marks := carried.map (·.holders.isEveryone)
    let held := carried.filter (·.holders.isEveryone)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let taken := { scope.extra with entry := scope.entry + 1 }
    let started := taken.extra
    taken.over over
    let read := over.filterMap fun joint => (taken.context[joint]?).join
    let items := over.foldl (fun inner joint =>
      match taken.context[joint]? with
      | some (some _) => inner.bind
      | _ => inner.skip) started
    let (opening, inner) :=
      Scope.unpack (items.depth + 1) 0 (marks.zip (carried.map (·.type.atCarried)))
        items.extra.extra
    let reading := { inner with source := items.depth, entry := 0 }
    let (statements, last) ← Step.decisions base steps reading
    let next ← last.held marks positions
    let initial ← held.mapM (taken.position ·.initial)
    let closing : List Statement :=
      [.compute state.atNext (.tuple next),
       .compute Core.unit (.tuple []),
       .compute (.tuple [state.atNext, Core.unit]) (.tuple [1, 0])]
    let looped :=
      { started.extra with calls := last.calls, source := scope.source, entry := taken.entry }
    let (finals, after) :=
      Scope.unpack looped.depth 0
        (marks.zip (carried.map (·.type.atRound bound (.literal 0)))) looped.extra
    pure ([scope.read (.sequence round bound),
      .compute (state.atRound (.literal 0) bound) (.tuple initial),
      .loop (.tuple [state.atRound bound (.literal 0), .sequence Core.unit bound]) bound state 0
        ((read ++ [scope.depth]).map started.at) Core.unit
        (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atRound bound (.literal 0)) (.project 0 0)] ++ finals,
      after.bindAt scope.depth)
  | .call _ naturals _ claim _ output results transcript, scope => do
    let taken := { scope.extra with entry := scope.entry + 1 }
    let claimed ← taken.position claim
    pure ([scope.read transcript,
      .call output (base + scope.calls) naturals [claimed, 0]],
      { results.foldl (fun scope _ => scope.skip) taken.bind with calls := scope.calls + 1 })
termination_by structural step => step

/-- The statements of steps in the decision. -/
def Step.decisions (base : Nat) :
    List Step → Scope → Except ProjectError (List Statement × Scope)
  | [], scope => pure ([], scope)
  | step :: rest, scope => do
    let (first, middle) ← step.decision base scope
    let (others, after) ← Step.decisions base rest middle
    pure (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch among everyone in the decision, and the number of calls passed. The
arm that the subject selects opens the transcript's case; in its own case it decides the
arm, and the other cases are rejected. The transcript's case is the scope's latest value. -/
def Protocol.decisions (base : Nat) (payload : Nat) (count : Nat) (type : Ty)
    (marks : List Bool) : Nat → List Protocol → Scope → Except ProjectError (List Body × Nat)
  | _, [], scope => pure ([], scope.calls)
  | index, .mk steps positions :: rest, scope => do
    let arm := if payload == 0 then scope else scope.bind
    let reading := { arm.extra with source := arm.depth, entry := 0 }
    let (statements, last) ← Step.decisions base steps reading
    let held ← last.held marks positions
    let own : Body := .mk (statements ++ [.compute type (.tuple held)]) 0
    let (bodies, calls) ←
      Protocol.decisions base payload count type marks (index + 1) rest
        { scope with calls := last.calls }
    pure (.mk [.branch type .variant (arm.at (scope.depth - 1))
        (List.replicate index (otherArm type) ++ own ::
          List.replicate (count - index - 1) (otherArm type))] 0 :: bodies, calls)
termination_by structural _ protocols => protocols

end

/-- The definition that decides from the claim and the transcript; the error where the
description has none. -/
def decision (description : Description) : Except ProjectError Def := do
  let signature := description.signature
  description.shape
  let callees ← description.callees
  match description.body with
  | .mk steps positions =>
    let (statements, last) ←
      Step.decisions description.slots.length steps
        { context := List.replicate signature.roles.length none ++ [some 0], depth := 2,
          source := 1 }
    match positions with
    | [] => throw .results
    | claim :: _ =>
      let result ← last.position claim
      pure
        { vocabulary := description.vocabulary
          families := description.families
          interfaces := description.interfaces
          slots := description.slots ++ callees.map fun (callee, _) => callee.decision
          packages := []
          signature := signature.decision
          body := .mk statements result }

end

end Quod.Datum
