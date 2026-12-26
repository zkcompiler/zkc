module

public import Quod.Datum.Check.Code
public import Quod.Description.Layout
public import Quod.Description.Mention

/-!
# Typing an interaction

Check the written description in a single environment before choosing any roles, and return
the derivation (`Layout`): each step with the values it binds and its entries on the public
transcript. A `Bound` records both the type and the holders of a value. In particular, holding private
copies at all named roles does not make a value available to the decision or to an
observer with no roles. Positions count from the newest binding, as in ordinary code.

Use ordinary code checking at the place of the source. The generated addresses and
callee slots are absent there. Check a step against the record of the role performing
it, even when a particular projection would erase the step.
-/

namespace Quod.Datum

@[expose] public section

/-- A local effect may ask a query or invoke a service, without communicating. -/
def Interface.localOnly (bounds : List InterfaceBound) (interface : Interface) : Bool :=
  interface.keys.all InterfaceBound.localOnly.admits &&
    interface.parameters.all fun
      | .direct p => bounds[p]? == some .queries || bounds[p]? == some .localOnly
      | .hear _ => false

/-- Every announcement has a corresponding hearing, at every permitted instantiation. -/
def Announcement.valid (bounds : List InterfaceBound) : Announcement → Bool
  | .fixed k => (Core.hearing k).isSome
  | .sends i => bounds[i]? == some .sent

/-- All public and private types use only the declared naturals and families, and every operation
that the record of a role or the interface of the decision lists is declared. -/
def DescriptionSignature.scoped (vocabulary : Vocabulary) (families : List FamilySignature)
    (bounds : List InterfaceBound) (signature : DescriptionSignature) : Bool :=
  ([signature.claim, signature.output, signature.transcript] ++
      signature.roles.flatMap fun role => [role.witness, role.result]).all
    (vocabulary.forms signature.naturals families 0) &&
    signature.decisionInterface.scoped vocabulary bounds &&
    signature.roles.all fun r => r.own.scoped vocabulary bounds &&
      (Announcement.keys r.says).all vocabulary.declaresOperation &&
      (Announcement.indices r.says).all (· < bounds.length)

/-- The roles keep their local work separate from announcements and private sends. -/
def DescriptionSignature.rolesValid (bounds : List InterfaceBound)
    (signature : DescriptionSignature) : Bool :=
  signature.roles.all fun r =>
    r.own.localOnly bounds && r.says.all (Announcement.valid bounds) &&
      r.tells.all (· < signature.roles.length)

/-- Why a description is refused where it has no program or no decision. -/
def ProjectError.refusal : ProjectError → CheckError
  | .notHeld _ => .role "a value that the role does not hold"
  | .noRole _ => .role "no such role"
  | .outsideBranch => .role "outside the branch"
  | .noHolder => .role "no holder"
  | .call _ => .scope "called description"
  | .results => .scope "results"
  | .untyped refusal => refusal

/-- Every reader has the value. Public readers include the observer with no roles. -/
def Holders.covers (holders : Holders) : Holders → Bool
  | .everyone => holders.isEveryone
  | .roles readers =>
    match holders with
    | .everyone => true
    | .roles members => readers.all members.contains

/-- The original environment of declarations. A description installs no packages directly,
and provides no kind. -/
def Description.place (d : Description) : Place :=
  ⟨d.vocabulary, d.signature.naturals, d.families, d.interfaces, d.slots, [], false,
    none⟩

namespace Joint

def demand (holds : Bool) (why : CheckError) : Except CheckError Unit :=
  if holds then .ok () else .error why

def record (d : Description) (role : Nat) : Except CheckError Role :=
  match d.signature.roles[role]? with
  | some entry => .ok entry
  | none => .error (.role "no such role")

/-- Use the same membership and nonempty rules as the generators. -/
def within (d : Description) (holders allowed : Holders) : Except CheckError Unit :=
  (holders.within d.signature.roles.length allowed).mapError ProjectError.refusal

def heldBy (context : List Bound) (readers : Holders) (position : Nat) : Bool :=
  match context[position]? with
  | some entry => entry.holders.covers readers
  | none => false

def matchesAt (context : List Bound) (readers : Holders) (position : Nat) (type : Ty) : Bool :=
  match context[position]? with
  | some entry => entry.holders.covers readers && entry.type == type
  | none => false

def unavailable : CheckError := .role "a value that the role does not hold"

/-- The same rule handles an action of one role and an action repeated publicly.
A shared action can only call a slot with no effects. -/
def action (d : Description) (indices : Nat) (context : List Bound) (readers : Holders)
    (effects : Interface) : Action → Except CheckError (List Bound)
  | .compute type value => do
    let _ ← value.rename (m := Except CheckError) fun position =>
      if heldBy context readers position then .ok position else .error unavailable
    demand (d.place.scopes indices type) (d.vocabulary.refusal type.mentions "type")
    d.place.checkExpression indices (context.map (·.type)) type value
    pure (⟨readers, type⟩ :: context)
  | .call type slot naturals arguments => do
    demand (arguments.all (heldBy context readers)) unavailable
    demand (d.place.scopes indices type) (d.vocabulary.refusal type.mentions "type")
    d.place.checkStatement effects indices (context.map (·.type))
      (.call type slot naturals arguments)
    pure (⟨readers, type⟩ :: context)

/-- A child acts with the permissions of its actual players. Two distinct formal roles
may have the same player. A handover between them stays within that player. -/
def permits (players : List Nat) (player : Nat) (actual formal : Role) : Bool :=
  formal.own.inside actual.own && formal.says.all actual.says.contains &&
    formal.tells.all fun other => match players[other]? with
      | some receiver => receiver == player || actual.tells.contains receiver
      | none => false

/-- Match the signature at this occurrence. Check lengths before any paired traversal. -/
def invoke (d : Description) (indices : Nat) (context : List Bound)
    (protocol : Nat) (naturals : List Size) (players : List Nat) (claim : Nat)
    (witnesses : List Nat) (output : Ty) (results : List Ty) (transcript : Ty) :
    Except CheckError (List Bound) := do
  let some callee := d.protocols[protocol]? | throw (.scope "called description")
  demand (players.length == callee.roles.length && witnesses.length == players.length &&
    results.length == players.length) (.scope "called description")
  let records ← players.mapM (record d)
  firstRefused (d.place.naturalRules indices callee.naturals naturals)
  let inst := Ty.instantiate naturals []
  demand (heldBy context .everyone claim) unavailable
  demand (matchesAt context .everyone claim (inst callee.claim)) (.type "arguments")
  let roles := players.zip callee.roles
  demand ((roles.zip (witnesses.zip results)).all fun ((player, role), witness, result) =>
    matchesAt context (.roles [player]) witness (inst role.witness) &&
      result == inst role.result) (.type "arguments")
  demand (output == inst callee.output && transcript == inst callee.transcript) (.type "result")
  demand ((output :: transcript :: results).all (d.place.scopes indices))
    (d.vocabulary.refusal (Ty.mentionsAll (output :: transcript :: results)) "type")
  demand ((roles.zip records).all fun ((player, formal), actual) =>
    permits players player actual formal) (.role "interface")
  demand (callee.decisionInterface.inside d.signature.decisionInterface) (.role "interface")
  pure ((players.zip results).reverse.map (fun (player, result) =>
    (⟨.roles [player], result⟩ : Bound)) ++ ⟨.everyone, output⟩ :: ⟨.everyone, transcript⟩ :: context)

/-- The inner scope has both round indices. Each iterated value retains the holders of
the sequence. Carried values may have different holders from one another. -/
def enterLoop (d : Description) (indices : Nat) (context : List Bound) (bound : Size)
    (carried : List Carried) (over : List Nat) : Except CheckError (List Bound) := do
  demand (d.place.sizes indices bound) (.scope "bound")
  carried.forM fun value => do
    within d value.holders .everyone
    demand (d.place.scopes (indices + 2) value.type)
      (d.vocabulary.refusal value.type.mentions "state")
    demand (heldBy context value.holders value.initial) unavailable
    demand (matchesAt context value.holders value.initial
      (value.type.atRound (.literal 0) bound)) (.type "initial")
  let items ← over.mapM fun (pos : Nat) =>
    match context[pos]? with
    | some ⟨who, .sequence item n⟩ =>
      if n == bound then pure (⟨who, item⟩ : Bound) else throw (.type "over")
    | _ => throw (.type "over")
  pure ((carried.map fun value =>
    (⟨value.holders, value.type.atCarried⟩ : Bound)).reverse ++ items.reverse ++
    context.map fun entry => ⟨entry.holders, entry.type.lift 2 0⟩)

mutual

/-- The node of a step of a block among `allowed`, under `indices` public naturals, in a
context. The context after the step is the node's values on the context before it. -/
def checkStep (d : Description) (allowed : Holders) (indices : Nat) :
    Step → List Bound → Except CheckError LayoutNode
  | step@(.own role task), context => do
    within d (.roles [role]) allowed
    let actor ← record d role
    let after ← action d indices context (.roles [role]) actor.own task
    pure (.node step (after.take 1) [] [])
  | step@(.perform role type key statics arguments), context => do
    within d (.roles [role]) allowed
    let actor ← record d role
    demand (arguments.all (heldBy context (.roles [role]))) unavailable
    demand (!Core.isInteraction key) (.role "step")
    demand (d.place.scopes indices type) (d.vocabulary.refusal type.mentions "type")
    d.place.checkStatement ⟨actor.own.keys, []⟩ indices (context.map (·.type))
      (.op type key statics arguments)
    pure (.node step [⟨.roles [role], type⟩] [] [])
  | step@(.shared task), context => do
    within d .everyone allowed
    let after ← action d indices context .everyone ⟨[], []⟩ task
    pure (.node step (after.take 1) [] [])
  | step@(.send sender type value), context => do
    within d .everyone allowed
    let actor ← record d sender
    demand (heldBy context (.roles [sender]) value) unavailable
    d.place.checkStatement ⟨Announcement.keys actor.says, []⟩ indices (context.map (·.type))
      (.op Core.unit Core.send.key ⟨[], [type]⟩ [value])
    pure (.node step [⟨.everyone, type⟩] [type] [])
  | step@(.sendTo sender receiver type value), context => do
    within d (.roles [sender, receiver]) allowed
    let actor ← record d sender
    demand (sender != receiver) (.role "a send to itself")
    demand (actor.tells.contains receiver) (.role "step")
    demand (heldBy context (.roles [sender]) value) unavailable
    d.place.checkStatement ⟨[Core.sendTo.key], []⟩ indices (context.map (·.type))
      (.op Core.unit Core.sendTo.key ⟨[.literal sender, .literal receiver], [type]⟩ [value])
    pure (.node step [⟨.roles [sender, receiver], type⟩] [] [])
  | step@(.sendOracle sender kind statics payload), context => do
    within d .everyone allowed
    let actor ← record d sender
    demand (heldBy context (.roles [sender]) payload) unavailable
    let handle : Ty := .handle kind statics.naturals statics.families
    demand (d.place.scopes indices handle) (d.vocabulary.refusal handle.mentions "type")
    d.place.checkStatement ⟨Announcement.keys actor.says, []⟩ indices (context.map (·.type))
      (.op handle (.ofKind kind .send) statics [payload])
    pure (.node step [⟨.everyone, handle⟩] [handle] [])
  | step@(.coin verifier type), context => do
    within d .everyone allowed
    let actor ← record d verifier
    demand (d.place.scopes indices type) (d.vocabulary.refusal type.mentions "type")
    d.place.checkStatement ⟨Announcement.keys actor.says, []⟩ indices (context.map (·.type))
      (.op type Core.coin.key ⟨[], [type]⟩ [])
    pure (.node step [⟨.everyone, type⟩] [type] [])
  | step@(.tell check naturals arguments), context => do
    within d .everyone allowed
    demand (arguments.all (heldBy context .everyone)) unavailable
    d.place.checkStatement d.signature.decisionInterface indices
      (context.map (·.type)) (.call .bool check naturals arguments)
    pure (.node step [] [] [])
  | step@(.branch roles form subject results arms), context => do
    within d roles allowed
    results.forM fun bound => within d bound.holders roles
    demand (results.all (d.place.scopes indices ·.type))
      (d.vocabulary.refusal (Ty.mentionsAll (results.map (·.type))) "type")
    demand (heldBy context roles subject) unavailable
    let payloads ← match (context[subject]?).bind (form.payloads ·.type arms.length) with
      | some payloads => pure payloads
      | none => .error (.type "branch")
    let blocks ← checkArms d roles indices results context arms payloads
    let wire : List Ty := match roles with
      | .everyone => [.variant (blocks.map LayoutBlock.transcript)]
      | .roles _ => []
    pure (.node step results.reverse wire blocks)
  | step@(.loop bound carried over (.mk steps positions)), context => do
    within d .everyone allowed
    let inner ← enterLoop d indices context bound carried over
    let (nodes, last) ← checkSteps d .everyone (indices + 2) steps inner
    demand (positions.length == carried.length) (.scope "results")
    demand ((positions.zip carried).all fun (position, value) =>
      matchesAt last value.holders position value.type.atNext) (.type "round")
    let round : Ty := .tuple (LayoutNode.wires nodes)
    demand (d.place.scopes (indices + 2) round) (d.vocabulary.refusal round.mentions "item")
    pure (.node step (⟨.everyone, .sequence round bound⟩ ::
      (carried.map fun value =>
         (⟨value.holders, value.type.atRound bound (.literal 0)⟩ : Bound)).reverse)
      [.sequence round bound] [.mk nodes positions])
  | step@(.invoke protocol naturals roles claim witnesses output results transcript),
      context => do
    within d .everyone allowed
    let after ←
      invoke d indices context protocol naturals roles claim witnesses output results transcript
    pure (.node step (after.take (results.length + 2)) [transcript] [])
termination_by structural step => step

/-- The nodes of steps, and the context after them. -/
def checkSteps (d : Description) (allowed : Holders) (indices : Nat) :
    List Step → List Bound → Except CheckError (List LayoutNode × List Bound)
  | [], context => pure ([], context)
  | step :: rest, context => do
    let node ← checkStep d allowed indices step context
    let (nodes, last) ← checkSteps d allowed indices rest (node.binds ++ context)
    pure (node :: nodes, last)
termination_by structural steps => steps

/-- The layouts of the arms of a branch among `roles`: each arm, with its payload held by the
roles, yields a value of each result, held by the result's holders and of its type. -/
def checkArms (d : Description) (roles : Holders) (indices : Nat) (results : List Bound)
    (context : List Bound) : List Protocol → List (Option Ty) →
      Except CheckError (List LayoutBlock)
  | [], [] => pure []
  | .mk steps positions :: rest, payload :: payloads => do
    let inner := (payload.toList.map fun type => (⟨roles, type⟩ : Bound)) ++ context
    let (nodes, last) ← checkSteps d roles indices steps inner
    demand (positions.length == results.length) (.scope "results")
    demand ((positions.zip results).all fun (position, bound) =>
      matchesAt last bound.holders position bound.type) (.type "arm")
    let others ← checkArms d roles indices results context rest payloads
    pure (.mk nodes positions :: others)
  | _, _ => .error (.type "arms")
termination_by structural protocols => protocols

end

end Joint

/-- Check the records of the caller and every protocol slot, even unused slots. -/
def Description.headerRules (d : Description) : List (Bool × CheckError) :=
  [(d.signature.scoped d.vocabulary d.families d.interfaces,
     d.vocabulary.refusal d.signature.mentions "signature"),
   (d.protocols.all (·.scoped d.vocabulary d.families d.interfaces),
     d.vocabulary.refusal (d.protocols.flatMap (·.mentions)) "called description"),
   (d.slots.all (·.scoped d.vocabulary d.families d.interfaces),
     d.vocabulary.refusal (d.slots.flatMap (·.mentions)) "slot"),
   (d.signature.rolesValid d.interfaces, .role "record"),
   (d.signature.decisionInterface.localOnly d.interfaces, .role "decision"),
   (d.protocols.all (·.rolesValid d.interfaces), .role "called record"),
   (d.protocols.all (·.decisionInterface.localOnly d.interfaces), .role "called decision"),
   (d.packages.isEmpty, .scope "package")]

/-- Type the source at the joint environment and return its derivation. No role selection
enters this judgment. -/
def Description.layout (description : Description) : Except CheckError Layout := do
  description.vocabulary.check
  firstRefused (description.headerRules)
  let signature := description.signature
  let start : List Bound :=
    (signature.roles.zipIdx.map fun (entry, role) =>
      (⟨.roles [role], entry.witness⟩ : Bound)).reverse ++
      [⟨.everyone, signature.claim⟩]
  match description.body with
  | .mk steps positions => do
    let (nodes, last) ← Joint.checkSteps description .everyone 0 steps start
    match positions with
    | [] => .error (.scope "results")
    | claim :: results =>
      Joint.demand (results.length == signature.roles.length) (.scope "results")
      Joint.demand (Joint.matchesAt last .everyone claim signature.output) (.type "result")
      Joint.demand ((results.zip signature.roles.zipIdx).all fun (position, entry, role) =>
        Joint.matchesAt last (.roles [role]) position entry.result) (.type "result")
      Joint.demand (Ty.tuple (LayoutNode.wires nodes) == signature.transcript) (.type "result")
      pure ⟨start, .mk nodes positions⟩

/-- Whether the source types at the joint environment: the verdict of its layout. -/
def Description.typed (description : Description) : Except CheckError Unit :=
  description.layout.map fun _ => ()

end

end Quod.Datum
