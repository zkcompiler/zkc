module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# The programs of a description

A description gives three things, each by one structural function from data to data.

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
- `decision description`: the definition that decides after the interaction, from the claim
  and the transcript: it reads the public values off the transcript, computes the shared
  values again, calls each told check and rejects where one is false, and returns the output
  claim. Every side runs this same program, under the package that answers its queries on that
  side. A transcript whose case is not the arm that the subject selects does not come from
  the interaction, but whoever gives the transcript can give such a one; there the decision
  rejects.

A program of a description that calls another calls that one's program by a slot; its slots
are the description's and then one for each call, in order.

SKELETON: real.
-/

namespace Quod.Datum

@[expose] public section

/-! ## The transcript's type -/

mutual

/-- What a step puts on the public wire. -/
def Step.wire : Step → List Ty
  | .own _ _ => []
  | .shared _ => []
  | .send _ receivers type _ =>
    match receivers with
    | [] => [type]
    | _ :: _ => []
  | .sendOracle _ kind statics _ => [.handle kind statics.naturals statics.families]
  | .coin _ type => [type]
  | .tell _ _ _ => []
  | .branch roles _ _ _ arms =>
    match roles with
    | .everyone => [.variant (Protocol.transcripts arms)]
    | .roles _ => []
  | .loop bound _ body => [.sequence body.transcript bound]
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
  | .loop _ _ body => body.calls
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
def RoleSet.address (set : RoleSet) (role : Nat) : NatExpr :=
  .parameter (set.addresses + role)

/-- The operations that the program of a set of roles leaves unbound, computed from the
records of the roles: the own operations of its members; what its members say in public; the
other end of what the roles outside say in public; `sendTo` where a member sends in private
to a role outside, and `receiveFrom` where a role outside sends to a member. The check of a
description compares the records with the body, so this is what the program performs. -/
def DescriptionSignature.interface (signature : DescriptionSignature) (set : RoleSet) :
    List OperationKey :=
  let roles := (List.range set.count).filterMap fun role =>
    (signature.roles[role]?).map fun record => (set.has role, record)
  let inside := (roles.filter (·.1)).map (·.2)
  let outside := (roles.filter (!·.1)).map (·.2)
  (inside.flatMap (·.own) ++ inside.flatMap (·.says) ++
    (outside.flatMap (·.says)).filterMap Core.hearing ++
    (if inside.any (·.tells.any (!set.has ·)) then [Core.sendTo.key] else []) ++
    (if outside.any (·.tells.any set.has) then [Core.receiveFrom.key] else [])).eraseDups

/-- The signature of the program of a set of roles. Its naturals are the description's and
then the address of each role. -/
def DescriptionSignature.program (signature : DescriptionSignature) (set : RoleSet) :
    Signature where
  naturals := signature.naturals + signature.roles.length
  parameters := signature.claim :: set.members.map signature.witness
  result := .tuple [signature.transcript, signature.output,
    .tuple (set.members.map signature.result)]
  interface := signature.interface set

/-- The set of the roles of a called description that the caller's set plays: the roles whose
player is in the set. -/
def RoleSet.called (set : RoleSet) (callee : DescriptionSignature) (players : List Nat) :
    RoleSet :=
  RoleSet.of callee ((List.range players.length).filter fun role => set.has (players.getD role 0))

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

/-- The position in the program of a value of the joint environment. -/
def Scope.position (scope : Scope) (joint : Nat) : Nat :=
  match scope.context[joint]? with
  | some (some level) => scope.at level
  | _ => 0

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
def Scope.bindAt (scope : Scope) (level : Option Nat) : Scope :=
  { scope with context := level :: scope.context }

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

/-- The positions of the values among `positions` whose mark is true. -/
def Scope.held (scope : Scope) (marks : List Bool) (positions : List Nat) : List Nat :=
  ((marks.zip positions).filter (·.1)).map (scope.position ·.2)

/-! ## The program of a set of roles -/

mutual

/-- The statements of a step in the program of `set`. `base` is the slot of the first call. -/
def Step.program (set : RoleSet) (base : Nat) : Step → Scope → List Statement × Scope
  | .own role statement, scope =>
    if set.has role then ([statement.rename scope.position 0], scope.bind) else ([], scope.skip)
  | .shared statement, scope => ([statement.rename scope.position 0], scope.bind)
  | .send sender receivers type value, scope =>
    let level := (scope.context[value]?).join
    match receivers with
    | [] =>
      if set.has sender then
        ([.op Core.unit Core.send.key ⟨[], [type]⟩ [scope.position value]],
          (scope.extra.bindAt level).onWire (level.getD 0))
      else ([.op type Core.receive.key ⟨[], [type]⟩ []], scope.bind.onWire scope.depth)
    | _ :: _ =>
      if set.has sender then
        let outside := receivers.filter (!set.has ·)
        let (statements, sent) := outside.foldl
          (fun (done : List Statement × Scope) receiver =>
            (done.1 ++ [.op Core.unit Core.sendTo.key
              ⟨[set.address sender, set.address receiver], [type]⟩ [done.2.position value]],
              done.2.extra))
          (([] : List Statement), scope)
        (statements, sent.bindAt level)
      else
        match receivers.filter set.has with
        | [] => ([], scope.skip)
        | first :: others =>
          (.op type Core.receiveFrom.key ⟨[set.address sender, set.address first], [type]⟩ [] ::
            others.map fun receiver =>
              .op type Core.receiveFrom.key ⟨[set.address sender, set.address receiver], [type]⟩ [],
            others.foldl (fun scope _ => scope.extra) scope.bind)
  | .sendOracle sender kind statics payload, scope =>
    (if set.has sender then
        [.op (.handle kind statics.naturals statics.families) (.ofKind kind .send) statics
          [scope.position payload]]
      else [.op (.handle kind statics.naturals statics.families) (.ofKind kind .receive) statics []],
      scope.bind.onWire scope.depth)
  | .coin verifier type, scope =>
    ([.op type (if set.has verifier then Core.coin.key else Core.getCoin.key) ⟨[], [type]⟩ []],
      scope.bind.onWire scope.depth)
  | .tell _ _ _, scope => ([], scope)
  | .branch roles form subject results arms, scope =>
    if roles.among set then
      let marks := results.map (·.holders.among set)
      let wire : List Ty :=
        if roles.isEveryone then [.variant (Protocol.transcripts arms)] else []
      let type : Ty := .tuple (wire ++ ((results.filter (·.holders.among set)).map (·.type)))
      let (bodies, calls) :=
        Protocol.arms set base roles.isEveryone form.binds (wire.headD Core.unit) type marks 0
          arms scope
      let branched := { scope.extra with calls := calls }
      let (first, opened) : List Statement × Scope :=
        if roles.isEveryone then
          ([.compute (wire.headD Core.unit) (.project 0 0)],
            branched.extra.onWire branched.depth)
        else ([], branched)
      let (rest, after) :=
        Scope.unpack scope.depth wire.length (marks.zip (results.map (·.type))) opened
      (.branch type form (scope.position subject) bodies :: first ++ rest, after)
    else
      ([], { results.foldl (fun scope _ => scope.skip) scope with
        calls := scope.calls + (Protocol.callsAll arms).length })
  | .loop bound carried (.mk steps positions), scope =>
    let marks := carried.map (·.holders.among set)
    let held := carried.filter (·.holders.among set)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let started := scope.extra
    let (opening, inner) :=
      Scope.unpack started.depth 0 (marks.zip (carried.map (·.type)))
        { started.extra with wire := [] }
    let (statements, last) := Step.programs set base steps inner
    let closing : List Statement :=
      [.compute round (.tuple last.wirePositions),
       .compute state.atNext (.tuple (last.extra.held marks positions)),
       .compute (.tuple [state.atNext, round]) (.tuple [0, 1])]
    let looped := { started.extra with calls := last.calls }
    let (finals, after) :=
      Scope.unpack looped.depth 0 (marks.zip (carried.map (·.type.atIndex bound))) looped.extra
    ([.compute (state.atIndex (.literal 0)) (.tuple (held.map (scope.position ·.initial))),
      .loop (.tuple [state.atIndex bound, .sequence round bound]) bound state 0 round
        (.mk (opening ++ statements ++ closing) 0),
      .compute (state.atIndex bound) (.project 0 0)] ++ finals ++
      [.compute (.sequence round bound) (.project (after.at started.depth) 1)],
      after.bind.onWire after.depth)
  | .call _ naturals roles claim witnesses output results transcript, scope =>
    let marks := roles.map set.has
    let own : Ty := .tuple (((marks.zip results).filter (·.1)).map (·.2))
    let called := scope.extra
    let (rest, after) :=
      Scope.unpack (called.depth + 2) 0 (marks.zip results)
        (called.extra.onWire called.depth).bind.extra
    (.call (.tuple [transcript, output, own]) (base + scope.calls)
        (naturals ++ roles.map set.address)
        (scope.position claim :: scope.held marks witnesses) ::
      .compute transcript (.project 0 0) ::
      .compute output (.project 1 1) ::
      .compute own (.project 2 2) :: rest,
      { after with calls := after.calls + 1 })
termination_by structural step => step

/-- The statements of steps in the program of `set`. -/
def Step.programs (set : RoleSet) (base : Nat) : List Step → Scope → List Statement × Scope
  | [], scope => ([], scope)
  | step :: rest, scope =>
    let (first, middle) := step.program set base scope
    let (others, after) := Step.programs set base rest middle
    (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch in the program of `set`, and the number of calls passed. An arm
yields the tuple of its transcript's case, if the branch is among everyone, and of the results
that the set holds. -/
def Protocol.arms (set : RoleSet) (base : Nat) (isPublic : Bool) (payload : Nat) (wire : Ty)
    (type : Ty) (marks : List Bool) : Nat → List Protocol → Scope → List Body × Nat
  | _, [], scope => ([], scope.calls)
  | index, .mk steps positions :: rest, scope =>
    let inner := { (if payload == 0 then scope else scope.bind) with wire := [] }
    let (statements, last) := Step.programs set base steps inner
    let (closing, closed) : List Statement × Scope :=
      if isPublic then
        ([.compute (.tuple (Step.wires steps)) (.tuple last.wirePositions),
          .compute wire (.inject index 0)], last.extra.extra)
      else ([], last)
    let items := (if isPublic then [0] else []) ++ closed.held marks positions
    let (bodies, calls) :=
      Protocol.arms set base isPublic payload wire type marks (index + 1) rest
        { scope with calls := last.calls }
    (.mk (statements ++ closing ++ [.compute type (.tuple items)]) 0 :: bodies, calls)
termination_by structural _ protocols => protocols

end

/-- The scope at the start of a description's body in the program of `set`: the claim, and
the witnesses of the roles of the set. -/
def Scope.start (set : RoleSet) : Scope :=
  (List.range set.count).foldl
    (fun scope role => if set.has role then scope.bind else scope.skip)
    { context := [some 0], depth := 1 }

/-- The definition that the roles of `roles` run during the interaction. -/
def project (description : Description) (roles : List Nat) : Def :=
  let signature := description.signature
  let set := RoleSet.of signature roles
  match description.body with
  | .mk steps positions =>
    let (statements, last) :=
      Step.programs set description.slots.length steps (Scope.start set)
    let marks := (List.range set.count).map set.has
    let own : Ty := .tuple (set.members.map signature.result)
    { vocabulary := description.vocabulary
      families := description.families
      slots := description.slots ++ description.body.calls.map (fun (protocol, players) =>
        let callee := (description.protocols[protocol]?).getD signature
        callee.program (set.called callee players))
      packages := description.packages
      signature := signature.program set
      body := .mk (statements ++
        [.compute (.tuple (Step.wires steps)) (.tuple last.wirePositions),
         .compute own (.tuple (last.extra.held marks positions.tail)),
         .compute (.tuple [.tuple (Step.wires steps), signature.output, own])
           (.tuple [1, last.extra.extra.position (positions.headD 0), 0])]) 0 }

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
def Step.decision (base : Nat) : Step → Scope → List Statement × Scope
  | .own _ _, scope => ([], scope.skip)
  | .shared statement, scope => ([statement.rename scope.position 0], scope.bind)
  | .send _ receivers type _, scope =>
    match receivers with
    | [] => ([scope.read type], { scope.bind with entry := scope.entry + 1 })
    | _ :: _ => ([], scope.skip)
  | .sendOracle _ kind statics _, scope =>
    ([scope.read (.handle kind statics.naturals statics.families)],
      { scope.bind with entry := scope.entry + 1 })
  | .coin _ type, scope => ([scope.read type], { scope.bind with entry := scope.entry + 1 })
  | .tell check naturals arguments, scope =>
    ([.call .bool check naturals (arguments.map scope.position),
      .branch Core.unit .boolean 0
        [ending .reject Core.unit,
         .mk [.compute Core.unit (.tuple [])] 0]],
      scope.extra.extra)
  | .branch roles form subject results arms, scope =>
    match roles with
    | .roles _ =>
      ([], { results.foldl (fun scope _ => scope.skip) scope with
        calls := scope.calls + (Protocol.callsAll arms).length })
    | .everyone =>
      let marks := results.map (·.holders.isEveryone)
      let cases := Protocol.transcripts arms
      let type : Ty := .tuple ((results.filter (·.holders.isEveryone)).map (·.type))
      let taken := { scope.extra with entry := scope.entry + 1 }
      let (bodies, calls) :=
        Protocol.decisions base form.binds cases.length type marks 0 arms taken
      let (rest, after) :=
        Scope.unpack taken.depth 0 (marks.zip (results.map (·.type)))
          { taken.extra with calls := calls }
      (scope.read (.variant cases) :: .branch type form (taken.position subject) bodies :: rest,
        after)
  | .loop bound carried (.mk steps positions), scope =>
    let marks := carried.map (·.holders.isEveryone)
    let held := carried.filter (·.holders.isEveryone)
    let state : Ty := .tuple (held.map (·.type))
    let round : Ty := .tuple (Step.wires steps)
    let taken := { scope.extra with entry := scope.entry + 1 }
    let started := taken.extra
    let (opening, inner) :=
      Scope.unpack started.depth 0 (marks.zip (carried.map (·.type))) started.extra
    let reading := { inner.extra with source := inner.depth, entry := 0 }
    let (statements, last) := Step.decisions base steps reading
    let closing : List Statement :=
      [.compute state.atNext (.tuple (last.held marks positions)),
       .compute Core.unit (.tuple []),
       .compute (.tuple [state.atNext, Core.unit]) (.tuple [1, 0])]
    let looped :=
      { started.extra with calls := last.calls, source := scope.source, entry := taken.entry }
    let (finals, after) :=
      Scope.unpack looped.depth 0 (marks.zip (carried.map (·.type.atIndex bound))) looped.extra
    ([scope.read (.sequence round bound),
      .compute (state.atIndex (.literal 0)) (.tuple (held.map (taken.position ·.initial))),
      .loop (.tuple [state.atIndex bound, .sequence Core.unit bound]) bound state 0 Core.unit
        (.mk (opening ++
          .compute round (.function Core.sequenceGet.key
            ⟨[bound.lift 1 0, .index 0], [round.lift 1 1]⟩ [inner.at scope.depth]) ::
          statements ++ closing) 0),
      .compute (state.atIndex bound) (.project 0 0)] ++ finals,
      after.bindAt (some scope.depth))
  | .call _ naturals _ claim _ output results transcript, scope =>
    let taken := { scope.extra with entry := scope.entry + 1 }
    ([scope.read transcript,
      .call output (base + scope.calls) naturals [taken.position claim, 0]],
      { results.foldl (fun scope _ => scope.skip) taken.bind with calls := scope.calls + 1 })
termination_by structural step => step

/-- The statements of steps in the decision. -/
def Step.decisions (base : Nat) : List Step → Scope → List Statement × Scope
  | [], scope => ([], scope)
  | step :: rest, scope =>
    let (first, middle) := step.decision base scope
    let (others, after) := Step.decisions base rest middle
    (first ++ others, after)
termination_by structural steps => steps

/-- The arms of a branch among everyone in the decision, and the number of calls passed. The
arm that the subject selects opens the transcript's case; in its own case it decides the
arm, and the other cases are rejected. The transcript's case is the scope's latest value. -/
def Protocol.decisions (base : Nat) (payload : Nat) (count : Nat) (type : Ty)
    (marks : List Bool) : Nat → List Protocol → Scope → List Body × Nat
  | _, [], scope => ([], scope.calls)
  | index, .mk steps positions :: rest, scope =>
    let arm := if payload == 0 then scope else scope.bind
    let reading := { arm.extra with source := arm.depth, entry := 0 }
    let (statements, last) := Step.decisions base steps reading
    let own : Body :=
      .mk (statements ++ [.compute type (.tuple (last.held marks positions))]) 0
    let (bodies, calls) :=
      Protocol.decisions base payload count type marks (index + 1) rest
        { scope with calls := last.calls }
    (.mk [.branch type .variant (arm.at (scope.depth - 1))
        (List.replicate index (otherArm type) ++ own ::
          List.replicate (count - index - 1) (otherArm type))] 0 :: bodies, calls)
termination_by structural _ protocols => protocols

end

/-- The definition that decides from the claim and the transcript. -/
def decision (description : Description) : Def :=
  let signature := description.signature
  match description.body with
  | .mk steps positions =>
    let (statements, last) :=
      Step.decisions description.slots.length steps
        { context := List.replicate signature.roles.length none ++ [some 0], depth := 2,
          source := 1 }
    { vocabulary := description.vocabulary
      families := description.families
      slots := description.slots ++ description.body.calls.map (fun (protocol, _) =>
        ((description.protocols[protocol]?).getD signature).decision)
      packages := description.packages
      signature := signature.decision
      body := .mk statements (last.position (positions.headD 0)) }

end

end Quod.Datum
