module

public import Quod.Description.Shape
public import Quod.Description.Transcript

/-!
# Shared state of program and decision generation

Both generators track joint positions separately from physical values. Each also
records static calls at the point where it assigns the slot of the instruction.
The record survives restoration of the outer scope after an arm or a loop.
-/

namespace Quod.Datum

@[expose] public section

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
  /-- In instruction order across all arms and loop bodies. -/
  sites : Array CallSite := #[]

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

/-- Assign a slot immediately after the caller's ordinary slots and the earlier sites.
Only a live program needs the addresses of the players. -/
def Scope.invoke (scope : Scope) (base : Nat) (site : CallSite) (live : Option RoleSet)
    (result : Ty) (arguments : List Nat) : Statement × Array CallSite :=
  let addresses := match live with
    | some set => site.players.map set.address
    | none => []
  (.call result (base + scope.sites.size) (site.naturals ++ addresses) arguments,
    scope.sites.push site)

end

end Quod.Datum
