module

public import Zkc.Frontend.Emit.Named
import Zkc.Frontend.Semantics.StandardTypes

public section

set_option autoImplicit false

/-!
# The emission of a protocol body to the named program

Placement computes the holders of source values and the participants of control. The
emitter reads its tables and preserves the source evaluation order, including the written
order of call arguments. A message is one flow to all its recipients. The core assigns the
sender and receiver actions at each role projection. Local computations inside a protocol
use the same region and operation emitter as functions.

A value with a handle or a claim of an oracle in it is the names of its parts (`Typing.View`),
each computed and held by the roles that the placement gives the part: a port, a result and an
argument of such a type are one port, one result and one operand a part. The events of an
oracle are requests of the kind to its commitment and flows:

- a send is the holder's `commit` request, which gives the token and what the commitment keeps,
  and the flow of the token to the reader;
- a query is the rows that the opener computes, `K::answer` of the data at each position, and
  their flow to the reader; one that is not deferred is opened at once, and a deferred one
  leaves a claim a position: the pair of what the commitment keeps and the position at the
  opener, the linear record of the token, the position and the row at the reader;
- an `open` is the opener's `opening` request of each block of claims on one token, at the
  positions; one flow of the proofs; and the reader's `check` request of each block, at the
  token, the positions, the rows and its proof. The claims that one deferred query bound are
  one block, and stay one where a loop in sequence collects them, an iteration after another;
  any other claim is a block of its own, since nothing says that two such claims are on one
  token.
-/

namespace Zkc.Frontend.Emit.Named

open Zkc.Vocabulary.Project

open Syntax Static
open Typing (EmitM EmitFailure toTy View hasView)

abbrev ProtocolInstruction (b : Bindings) := Core.Instruction (Core.ProtocolRaw b.vocabulary) (List Core.Role)
abbrev ProtocolRegion (b : Bindings) := Core.Region (Core.ProtocolRaw b.vocabulary) (List Core.Role)

structure ProtocolContext where
  roles : Typed.Roles
  roster : Array String

variable {b : Bindings}

mutual
  /-- Place local operations and their nested control at the computing roles. -/
  def placeInstruction (who : List Core.Role) :
      Core.Instruction (Core.LocalRaw b.vocabulary) Unit → ProtocolInstruction b
    | .op key results op args => .op key results (.compute who op) args
    | .guard key _ test why => .guard key who test why
    | .choose key _ test rs yes no => .choose key who test rs (placeRegion who yes) (placeRegion who no)
    | .cases key _ value rs arms => .cases key who value rs (placeArms who arms)
    | .loop key _ count starts rs body => .loop key who count starts rs (placeRegion who body)
    | .block key ordinal rs body => .block key ordinal rs (placeRegion who body)
    | .attempt key _ rs body => .attempt key who rs (placeRegion who body)
  def placeRegion (who : List Core.Role) : LocalRegion b → ProtocolRegion b
    | .mk inputs steps results => .mk inputs (placeSteps who steps) results
  def placeArms (who : List Core.Role) : List (LocalRegion b) → List (ProtocolRegion b)
    | [] => []
    | arm :: arms => placeRegion who arm :: placeArms who arms
  def placeSteps (who : List Core.Role) :
      List (Core.Instruction (Core.LocalRaw b.vocabulary) Unit) → List (ProtocolInstruction b)
    | [] => []
    | step :: rest => placeInstruction who step :: placeSteps who rest
end

def pushStep (instruction : ProtocolInstruction b) : NamedM b Unit :=
  modify fun state => { state with steps := state.steps.modify (state.steps.size - 1) (·.push instruction) }

def emitStepAt (tag : Tag) (step : Core.Key → List ValueName → ProtocolInstruction b) (count : Nat) :
    NamedM b (Core.Key × List ValueName) := do
  let results ← (List.range count).mapM fun _ => fresh
  let key ← freshKey tag
  pushStep (step key results)
  return (key, results)

def emitStep (tag : Tag) (step : Core.Key → List ValueName → ProtocolInstruction b) (count : Nat) :
    NamedM b (List ValueName) := do
  return (← emitStepAt tag step count).2

def protocolOp (tag : Tag) (op : Core.ProtocolRaw b.vocabulary) (args : List ValueName) :
    NamedM b ValueName := do
  let [result] ← emitStep tag (fun key rs => .op key rs op args) 1 | defect "expected one result"
  return result

def computeAt {α : Type} (roles : List Nat) (action : NamedM b α) : NamedM b α := do
  modify fun state => { state with frames := state.frames.push #[] }
  let result ← action
  let state ← get
  let steps := state.frames.back!
  set { state with frames := state.frames.pop }
  unless roles.isEmpty do
    for step in steps do pushStep (placeInstruction roles step)
  return result

def locatedExpr (roles : List Core.Role) (expr : Typed.Expr) : NamedM b ValueName := do
  let value ← computeAt roles (emitExpr expr)
  protocolOp expr.info.id (.narrow roles) [value]

/-- Builds a region of a protocol body with its own inputs: `action` emits its instructions and
gives the names it returns. A name bound in the region does not leave it. -/
def inProtocolRegion (inputs : List ValueName) (action : NamedM b (List ValueName)) :
    NamedM b (ProtocolRegion b) := do
  let saved := (← get).names
  let types := (← get).types
  modify fun state => { state with steps := state.steps.push #[] }
  let returned ← action
  let state ← get
  let instructions := state.steps.back!
  set { state with steps := state.steps.pop, names := saved, types }
  return .mk inputs instructions.toList returned

namespace ProtocolContext

def computing (context : ProtocolContext) (node : Typed.NodeId) : List Nat :=
  ((context.roles.computing[node]?).getD RoleSet.empty).toArray.toList

def participants (context : ProtocolContext) (node : Typed.NodeId) : List Nat :=
  ((context.roles.participants[node]?).getD RoleSet.empty).toArray.toList

def holders (context : ProtocolContext) (binder : LocalId) : List Nat :=
  ((context.roles.holders[binder]?).getD (RoleSet.all context.roster.size)).toArray.toList

end ProtocolContext

def exitUpdates (context : ProtocolContext) (tag : Tag) (updates : Array LocalId) : NamedM b (List ValueName) :=
  updates.toList.mapM fun id => do
    if let some bound := (← get).names[id]? then
      if bound matches .placed .. | .tuple _ then
        throw (EmitFailure.waiting "an update of a name of handles or of claims")
    protocolOp tag (.narrow (context.holders id)) [← currentOf id]

/-! ## Handles and claims -/

/-- The parts of a value with a handle or a claim in it, each computed by the roles that hold
it: `roles` are the holders of the value with its reader. -/
def placedParts (type : ClosedType) (roles : List Nat) (reader : Nat)
    (part : View → NamedM b ValueName) : NamedM b Bound := do
  let partOf (view : View) : NamedM b (Option ValueName) := do
    unless hasView view type do return none
    let who := view.roles roles reader
    if who.isEmpty then defect "a part of a handle or a claim that no role holds"
    return some (← computeAt who (part view))
  return .placed (← partOf .shared) (← partOf .holders) (← partOf .reader)

/-- A part of a value with a handle or a claim in it, computed and kept by the roles that hold
the part: `roles` are the holders of the value with its reader. -/
def locatedView (view : View) (roles : List Nat) (reader : Nat) (expr : Typed.Expr) :
    NamedM b ValueName := do
  let who := view.roles roles reader
  if who.isEmpty then defect "a part of a handle or a claim that no role holds"
  let value ← computeAt who (emitView view expr)
  -- the reader's part is linear and at the reader alone already
  if view == .reader then return value
  protocolOp expr.info.id (.narrow who) [value]

/-- The parts of a value of a type: those that the type has when it has a handle or a claim in
it, and the value itself otherwise. -/
def partsOf (type : ClosedType) : List View :=
  if type.placed then View.all.filter (hasView · type) else [.shared]

/-- A binding of a value with a handle or a claim in it: a name alone gives what it is bound
to, and any other value is computed part by part. -/
def emitPlacedBind (context : ProtocolContext) (binder : Typed.Binder) (value : Typed.Expr) :
    NamedM b Unit := do
  if let .local _ source := value then
    if let some bound := (← get).names[source]? then
      if bound matches .placed .. | .tuple _ then
        bind binder.id bound
        return
  let some reader := context.roles.readers[binder.id]?
    | defect "a name of a handle or a claim without its reader"
  bind binder.id (← placedParts value.type (context.holders binder.id) reader (emitView · value))

/-- A pattern on a tuple with a handle or a claim in it: each part of the tuple is taken apart
by the roles that hold it, and a binder has the components of the parts. -/
def emitPlacedUnpack (context : ProtocolContext) (mark : Typed.Mark)
    (binders : Array (Option Typed.Binder)) (value : Typed.Expr) : NamedM b Unit := do
  if let .local _ source := value then
    if let some (.tuple parts) := (← get).names[source]? then
      for (binder, part) in binders.zip parts do
        if let some binder := binder then bind binder.id part
      return
  let .tuple components _ := value.type
    | throw (EmitFailure.waiting "a pattern on a value with a handle or a claim that is no tuple")
  let some reader := binders.findSome? fun binder =>
      binder.bind fun binder => context.roles.readers[binder.id]?
    | defect "a pattern on a value with a handle or a claim, without its reader"
  let roles := context.computing mark.id
  let taken (view : View) : NamedM b (Option (List ValueName)) := do
    unless hasView view value.type do return none
    let who := view.roles roles reader
    if who.isEmpty then defect "a part of a handle or a claim that no role holds"
    some <$> computeAt who do
      let whole ← emitView view value
      let aggregate ← viewTy view value.type
      emit mark.id (fun k rs => .op k rs (.owned .take [aggregate] []) [whole]) components.size
  let shared ← taken .shared
  let holders ← taken .holders
  let reader ← taken .reader
  for (binder, index) in binders.zipIdx do
    let some binder := binder | continue
    let component := components[index]?.getD binder.type
    let part (view : View) (names : Option (List ValueName)) : Option ValueName :=
      if hasView view component then names.bind (·[index]?) else none
    if component.placed then
      bind binder.id (.placed (part .shared shared) (part .holders holders) (part .reader reader))
    else
      let some name := part .shared shared | defect "a component of a pattern without its value"
      bind binder.id (.value name)

/-- A request of a kind of oracle to its commitment, by one role. -/
def oracleRequest (tag : Tag) (kind : InstanceId) (request : Typing.OracleRequest) (role : Nat)
    (result : LinkedType) (operand : ValueName) : NamedM b ValueName :=
  protocolOp tag (.event (.given (.request (request.key kind)) role []) result) [operand]

def tupleOf (types : List LinkedType) : LinkedType := .tuple (types.foldr Core.Tys.cons .nil)

/-- `h <- send e to r as oracle<K>`: the holder commits to the data and sends the token. -/
def emitOracleSend (context : ProtocolContext) (mark : Typed.Mark) (binder : Option Typed.Binder)
    (payload : Typed.Expr) (kind : InstanceId) (reader : Nat) : NamedM b Unit := do
  let some sender := context.roles.senders[mark.id]?
    | defect "an oracle send whose sender the placement pass did not find"
  unless context.computing payload.info.id == [sender] do
    throw (EmitFailure.waiting "a send of an oracle whose data several roles hold")
  let types ← (Typing.kindTypes kind : EmitM _)
  let tag := payload.info.id
  let token ← (Typing.tokenTy kind : EmitM _)
  let keptTy ← (Typing.keptTy kind : EmitM _)
  let result := tupleOf [token, keptTy]
  let (data, operand) ← computeAt [sender] do
    let data ← emitExpr payload
    let unit ← unitValue tag
    let operand ← builtin tag .make [tupleOf [Typing.unitTy, types.data, Typing.unitTy]] []
      [unit, data, unit]
    return (data, operand)
  let committed ← oracleRequest tag kind .commit sender result operand
  let (made, kept) ← computeAt [sender] do
    return (← builtin tag .get [result] [0] [committed], ← builtin tag .get [result] [1] [committed])
  let sent ← protocolOp mark.id (.event (.flow .message sender [reader]) token) [made]
  let held ← computeAt [sender]
    (builtin tag .make [tupleOf [keptTy, types.data]] [] [kept, data])
  if let some binder := binder then bind binder.id (.placed (some sent) (some held) none)

/-- A block of claims on one token, as an opening reads it: what the commitment keeps and the
positions at the opener; the token, the positions and the rows at the reader. -/
structure OpenedBlock where
  kind : InstanceId
  types : Typing.KindTypes
  size : Nat
  kept : ValueName
  openerPositions : ValueName
  token : ValueName
  readerPositions : ValueName
  rows : ValueName

/-- The opening of blocks of claims, in order: the opener's `opening` request of each block at
what the commitment keeps and the positions; one flow of the proofs, the instruction of the
site, tagged `site`; and the reader's `check` request of each block at the token, the
positions, the rows and the proof. The flow carries the proof of one block, and the tuple of
the proofs of several. Of no block nothing is emitted. -/
def emitOpenings (site tag : Tag) (opener reader : Nat) (blocks : List OpenedBlock) :
    NamedM b Unit := do
  if blocks.isEmpty then return
  let mut proofs := []
  let mut proofTys := []
  for block in blocks do
    let keptTy ← (Typing.keptTy block.kind : EmitM _)
    let proofTy ← (Typing.proofTy block.kind block.size : EmitM _)
    let operand ← computeAt [opener] do
      let unit ← unitValue tag
      builtin tag .make
        [tupleOf [Typing.unitTy, keptTy, .seq block.types.position (some block.size)]] []
        [unit, block.kept, block.openerPositions]
    proofs := proofs ++ [← oracleRequest tag block.kind .opening opener proofTy operand]
    proofTys := proofTys ++ [proofTy]
  let (told, toldTy) ← match proofs, proofTys with
    | [only], [proofTy] => pure (only, proofTy)
    | several, _ =>
      let type := tupleOf proofTys
      pure (← computeAt [opener] (builtin tag .make [type] [] several), type)
  let sent ← protocolOp site (.event (.flow .message opener [reader]) toldTy) [told]
  let received ← match proofs with
    | [_] => pure [sent]
    | several =>
      computeAt [reader]
        (emit tag (fun k rs => .op k rs (.owned .take [toldTy] []) [sent]) several.length)
  for ((block, proof), proofTy) in (blocks.zip received).zip proofTys do
    let tokenTy ← (Typing.tokenTy block.kind : EmitM _)
    let operand ← computeAt [reader] do
      let unit ← unitValue tag
      builtin tag .make
        [tupleOf [Typing.unitTy, tokenTy,
          .seq block.types.position (some block.size), .seq block.types.row (some block.size),
          proofTy]] []
        [unit, block.token, block.readerPositions, block.rows, proof]
    discard <| oracleRequest tag block.kind .check reader Typing.unitTy operand

/-- A query at one handle: the rows that the opener computes and tells, then their opening at
once, or a claim a position. -/
def emitQuery (context : ProtocolContext) (mark : Typed.Mark) (binder : Option Typed.Binder)
    (handle positions : Typed.Expr) (count : Option Nat) (deferred : Bool)
    (data position : Typed.Binder) (row : Typed.Expr) : NamedM b Unit := do
  let some (opener, reader) := context.roles.openings[mark.id]?
    | defect "a query whose opener the placement pass did not find"
  let some kind := handle.type.handleKind? | defect "a query at a value that is no handle"
  let types ← (Typing.kindTypes kind : EmitM _)
  let tag := handle.info.id
  let size := count.getD 1
  let positionsTy : LinkedType := .seq types.position (some size)
  let rowsTy : LinkedType := .seq types.row (some size)
  let heldTy ← viewTy .holders handle.type
  -- the positions at the opener and at the reader: the collection, and each position
  let both := context.computing positions.info.id
  let (asked, each) ← computeAt both do
    let asked ← emitExpr positions
    match count with
    | some n =>
      let each ← emit tag (fun k rs => .op k rs (.owned .take [positionsTy] []) [asked]) n
      return (asked, each)
    | none => return (← builtin tag .make [positionsTy] [] [asked], [asked])
  -- the opener computes the row of the kind at each position, and tells the rows
  let (kept, told) ← computeAt [opener] do
    let held ← emitView .holders handle
    let kept ← builtin tag .get [heldTy] [0] [held]
    bind data.id (.value (← builtin tag .get [heldTy] [1] [held]))
    let mut rows := #[]
    for one in each do
      bind position.id (.value one)
      rows := rows.push (← emitExpr row)
    match count with
    | some _ => return (kept, ← builtin tag .make [rowsTy] [] rows.toList)
    | none =>
      let some only := rows[0]? | defect "a query at one position without its row"
      return (kept, only)
  let sent ← protocolOp mark.id
    (.event (.flow .message opener [reader]) (if count.isSome then rowsTy else types.row)) [told]
  if deferred then
    -- a claim a position: the opener's pair, and the reader's record
    let owedTy := tupleOf [← (Typing.keptTy kind : EmitM _), types.position]
    let claimTy ← (Typing.claimTy kind types : EmitM _)
    let owed ← computeAt [opener] do
      let all ← each.mapM fun one => builtin tag .make [owedTy] [] [kept, one]
      match count, all with
      | none, [only] => pure only
      | _, _ => builtin tag .make [.seq owedTy (some size)] [] all
    let claims ← computeAt [reader] do
      let token ← emitView .shared handle
      let rows ← match count with
        | some n => emit tag (fun k rs => .op k rs (.owned .take [rowsTy] []) [sent]) n
        | none => pure [sent]
      let all ← (each.zip rows).mapM fun (one, row) =>
        builtin tag .make [claimTy] [] [token, one, row]
      match count, all with
      | none, [only] => pure only
      | _, _ => builtin tag .make [.seq claimTy (some size)] [] all
    if let some binder := binder then
      bind binder.id (.tuple #[.value sent, .placed none (some owed) (some claims) (blocks := [size])])
  else
    let (token, rows) ← computeAt [reader] do
      let token ← emitView .shared handle
      match count with
      | some _ => return (token, sent)
      | none => return (token, ← builtin tag .make [rowsTy] [] [sent])
    -- the opening is the second instruction of the site, after the rows
    emitOpenings mark.id tag opener reader
      [{ kind, types, size, kept, openerPositions := asked, token, readerPositions := asked, rows }]
    if let some binder := binder then bind binder.id (.value sent)

/-- One claim of an `open`, as its opener and its reader have it. -/
structure OpenedClaim where
  kind : InstanceId
  kept : ValueName
  openerPosition : ValueName
  token : ValueName
  readerPosition : ValueName
  row : ValueName

/-- The single claims in a part of a value of claims, in the order of the value: a collection
and a tuple are taken apart. -/
partial def claimLeaves (tag : Tag) (view : View) (type : ClosedType) (value : ValueName) :
    NamedM b (List (InstanceId × ValueName)) := do
  match type with
  | .nominal "oracle.claim" _ => return [(← (Typing.kindOf type : EmitM _), value)]
  | .seq element (some count) =>
    let aggregate ← viewTy view type
    let parts ← emit tag (fun k rs => .op k rs (.owned .take [aggregate] []) [value]) count
    return (← parts.mapM (claimLeaves tag view element)).flatten
  | .tuple components _ =>
    let aggregate ← viewTy view type
    let parts ← emit tag (fun k rs => .op k rs (.owned .take [aggregate] []) [value]) components.size
    return (← (components.toList.zip parts).mapM fun (component, part) =>
      claimLeaves tag view component part).flatten
  | _ => throw (EmitFailure.waiting "an `open` of claims in a collection whose size is not static")

/-- The number of single claims in a value of a type, in which every collection with a claim
has a static size. -/
partial def claimCount : ClosedType → Option Nat
  | .nominal "oracle.claim" _ => some 1
  | .seq element (some count) => (claimCount element).map (count * ·)
  | .seq element none => if claimCount element == some 0 then some 0 else none
  | .tuple components _ => components.foldlM (fun total component => (total + ·) <$> claimCount component) 0
  | _ => some 0

/-- The sizes of the blocks that the claims of a value are in, in the order of the value: those
of the name that the value reads. -/
def blocksOf (value : Typed.Expr) : NamedM b (List Nat) := do
  let .local _ source := value | return []
  match (← get).names[source]? with
  | some (.placed _ _ _ blocks) => return blocks
  | _ => return []

/-- `open c₁, …, cₙ`: the blocks of the claims in the order written, each opened. -/
def emitOpen (context : ProtocolContext) (mark : Typed.Mark) (claims : Array Typed.OpenClaim) :
    NamedM b Unit := do
  if claims.isEmpty then return
  let some (opener, reader) := context.roles.openings[mark.id]?
    | defect "an `open` whose opener the placement pass did not find"
  let mut blocks : Array (Tag × List OpenedClaim) := #[]
  for claim in claims do
    match claim with
    | .held value =>
      let tag := value.info.id
      let sizes ← blocksOf value
      let owed ← computeAt [opener] do
        let leaves ← claimLeaves tag .holders value.type (← emitView .holders value)
        leaves.mapM fun (kind, pair) => do
          let types ← (Typing.kindTypes kind : EmitM _)
          let owedTy := tupleOf [← (Typing.keptTy kind : EmitM _), types.position]
          return (← builtin tag .get [owedTy] [0] [pair], ← builtin tag .get [owedTy] [1] [pair])
      let records ← computeAt [reader] do
        let leaves ← claimLeaves tag .reader value.type (← emitView .reader value)
        leaves.mapM fun (kind, record) => do
          let types ← (Typing.kindTypes kind : EmitM _)
          let claimTy ← (Typing.claimTy kind types : EmitM _)
          let [token, place, row] ← emit tag
              (fun k rs => .op k rs (.owned .take [claimTy] []) [record]) 3
            | defect "a claim has a token, a position and a row"
          return (kind, token, place, row)
      let opened : List OpenedClaim := (owed.zip records).map
        fun ((kept, openerPosition), (kind, token, readerPosition, row)) =>
          { kind, kept, openerPosition, token, readerPosition, row }
      -- the blocks of the value in order, and every claim after them alone
      let mut rest := opened
      for size in sizes do
        unless size ≤ rest.length do defect "a block of more claims than its value has"
        blocks := blocks.push (tag, rest.take size)
        rest := rest.drop size
      for one in rest do blocks := blocks.push (tag, [one])
    | .inPlace _ handle position row =>
      let tag := handle.info.id
      let some kind := handle.type.handleKind? | defect "a claim in place on a value that is no handle"
      let heldTy ← viewTy .holders handle.type
      let (kept, openerPosition) ← computeAt [opener] do
        let held ← emitView .holders handle
        return (← builtin tag .get [heldTy] [0] [held], ← emitExpr position)
      let (token, readerPosition, told) ← computeAt [reader] do
        return (← emitView .shared handle, ← emitExpr position, ← emitExpr row)
      blocks := blocks.push
        (tag, [{ kind, kept, openerPosition, token, readerPosition, row := told }])
  -- the blocks that have a claim, each with its positions and its rows as collections
  let mut opened : List OpenedBlock := []
  for (tag, block) in blocks do
    let some first := block.head? | continue
    let types ← (Typing.kindTypes first.kind : EmitM _)
    let size := block.length
    let openerPositions ← computeAt [opener]
      (builtin tag .make [.seq types.position (some size)] [] (block.map (·.openerPosition)))
    let (readerPositions, rows) ← computeAt [reader] do
      return (← builtin tag .make [.seq types.position (some size)] [] (block.map (·.readerPosition)),
        ← builtin tag .make [.seq types.row (some size)] [] (block.map (·.row)))
    opened := opened ++ [{ kind := first.kind, types, size, kept := first.kept, openerPositions,
                           token := first.token, readerPositions, rows }]
  let some (tag, _) := blocks[0]? | return
  emitOpenings mark.id tag opener reader opened

mutual
  partial def emitProtocolStmts (context : ProtocolContext)
      (statements : Array Typed.Stmt) : NamedM b Unit := do
    for statement in statements do emitProtocolStmt context statement

  /-- Emit a statement with the roles computed by placement. -/
  partial def emitProtocolStmt (context : ProtocolContext) :
      Typed.Stmt → NamedM b Unit
    | statement@(.bind mark binder value _) =>
      if binder.type.placed then emitPlacedBind context binder value
      else computeAt (context.computing mark.id) (emitStmt statement)
    | statement@(.unpack mark binders value _) =>
      if value.type.placed then emitPlacedUnpack context mark binders value
      else computeAt (context.computing mark.id) (emitStmt statement)
    | statement@(.update mark _ value _) =>
      if value.type.placed then
        throw (EmitFailure.waiting "an update of a name of handles or of claims")
      else computeAt (context.computing mark.id) (emitStmt statement)
    | statement@(.guard mark ..) =>
      computeAt (context.computing mark.id) (emitStmt statement)
    | .scope _ body => emitProtocolStmts context body
    | .«if» mark condition onTrue onFalse control => do
      let participants := context.participants mark.id
      let subject ← computeAt participants (emitExpr condition)
      let arm (statements : Array Typed.Stmt) : NamedM b (ProtocolRegion b) :=
        inProtocolRegion [] do
          emitProtocolStmts context statements
          exitUpdates context mark.id control.updates
      let whenTrue ← arm onTrue
      let whenFalse ← arm onFalse
      let results ← emitStep mark.id (fun key rs => .choose key participants subject rs whenTrue whenFalse)
        control.updates.size
      rebind control results
    | .«match» mark scrutinee binder inst cases control => do
      if scrutinee.type.placed || cases.any (fun (.«case» _ _ payload _) =>
          payload.any fun binder => binder.any (·.type.placed)) then
        throw (EmitFailure.waiting "a `match` on a value with a handle or a claim in it")
      let participants := context.participants mark.id
      let subject ← computeAt participants (emitExpr scrutinee)
      if let some binder := binder then bind binder.id (.value subject)
      let alternatives ← match (← readThe Typing.EmitInput).table.content? inst with
        | some (.«variant» alternatives) => pure alternatives
        | _ => defect "a match on a variant whose alternatives are not evaluated"
      let mut regions := #[]
      for index in [0:alternatives.size] do
        let some (.«case» _ _ payload body) := cases.find? fun (.«case» _ covered _ _) => covered.contains index
          | defect "an alternative that no case covers"
        let payloadTypes := alternatives[index]!.2
        let input ← fresh
        let region ← inProtocolRegion [input] do
          -- the payload is held by every participant, who takes its parts
          computeAt participants do
            if payloadTypes.size == 1 then
              if let some (some binder) := payload[0]? then bind binder.id (.value input)
            else unpackParts mark.id payload input (payloadType payloadTypes)
          emitProtocolStmts context body
          exitUpdates context mark.id control.updates
        regions := regions.push region
      let results ← emitStep mark.id
        (fun key rs => .cases key participants subject rs regions.toList) control.updates.size
      rebind control results
    | .«for» mark loop control => emitProtocolFor context mark loop control
    | .event mark _ what => emitEvent context mark what
    | .error .. => defect "a body with an error node is emitted"

  /-- A loop of a protocol body. -/
  partial def emitProtocolFor (context : ProtocolContext) (mark : Typed.Mark)
      (loop : Typed.Loop) (control : Typed.Control) : NamedM b Unit := do
    let .loop index domain collected body := loop
    let tag := mark.id
    let participants := context.participants tag
    -- A loop with one typing for every iteration has one core loop, whose results are values:
    -- handles and claims are collected by a loop in sequence, a block an iteration.
    let single := body matches .uniform .. | .empty ..
    if single && collected.any (·.type.placed) then
      throw (EmitFailure.waiting "a loop of one typing that collects handles or claims")
    if let .collection source item _ := domain then
      if source.type.placed || item.type.placed then
        throw (EmitFailure.waiting "a loop over a collection of handles or of claims")
    let iterations ← match body with
      | .uniform statements values =>
        let prepared ← computeAt participants (emitDomain tag domain)
        let carried ← exitUpdates context tag control.updates
        let number ← fresh
        let inputs ← control.updates.toList.mapM fun _ => fresh
        let region ← inProtocolRegion (number :: inputs) do
          rebind control inputs
          computeAt participants (bindLoopItem tag prepared domain index number none)
          emitProtocolStmts context statements
          let mut returned := #[]
          for value in values do
            returned := returned.push
              (← locatedExpr (context.computing value.info.id) value)
          return (← exitUpdates context tag control.updates) ++ returned.toList
        let (key, results) ← emitStepAt tag (fun key rs => .loop key participants prepared.count carried rs region)
          (values.size + control.updates.size)
        if prepared.count matches .count _ then
          modify fun s => { s with dynamicLoops := s.dynamicLoops.push (key, participants) }
        for (binder, value) in collected.toList.zip (results.drop control.updates.size) do bind binder.id (.value value)
        rebind control (results.take control.updates.size)
        return
      | .stepped iterations => pure iterations
      -- of a loop of no iteration nothing is emitted
      | .empty .. => pure #[]
    if iterations.isEmpty then
      -- the collection is evaluated once all the same, by the roles that placement names
      -- when its evaluation can stop
      if let .collection source _ _ := domain then
        discard <| computeAt (context.computing source.info.id) (emitDomain tag domain)
      for binder in collected do
        if binder.type.placed then
          throw (EmitFailure.waiting "a loop of no iteration that collects handles or claims")
        let .seq element _ := binder.type | defect "a collected name that is no collection"
        let value ← computeAt (context.holders binder.id)
          (do builtin tag .make [.seq (← ty element) (some 0)] [] [])
        bind binder.id (.value value)
      return
    -- a loop in sequence: its domain once, then a block per iteration
    let prepared ← computeAt participants (emitDomain tag domain)
    -- of each collected name, an iteration at a time: the name of each part of its value
    -- (`partsOf` the name's type), and the type of the value
    let mut gathered : Array (Array (List ValueName × ClosedType)) := collected.map fun _ => #[]
    -- of each collected name: the blocks of its claims, an iteration after another, while
    -- every iteration's number of claims is known
    let mut marks : Array (Option (List Nat)) := collected.map fun _ => some []
    for (.iteration k statements values) in iterations do
      -- the `mut` names from outside that this iteration updates
      let inner := Typed.updatedIn statements
      let updated := control.updates.filter inner.contains
      -- the block: its instructions, the names it returns, and the type of each at its end
      let saved := (← get).names
      let before := (← get).types
      modify fun state => { state with steps := state.steps.push #[] }
      computeAt participants do
        let position ← match domain with
          | .collection .. => literal tag .nat (.nat k)
          | .range .. => pure 0
        bindLoopItem tag prepared domain index position (some k)
      emitProtocolStmts context statements
      let mut values' : Array (List ValueName × ClosedType) := #[]
      for ((value, binder), place) in (values.zip collected).zipIdx do
        let computing := context.computing value.info.id
        if binder.type.placed then
          let some reader := context.roles.readers[binder.id]?
            | defect "a collected name of handles or of claims without its reader"
          let parts ← (partsOf binder.type).mapM fun view => locatedView view computing reader value
          values' := values'.push (parts, value.type)
          -- the blocks of the iteration's value, and each claim after them alone
          let sizes ← blocksOf value
          marks := marks.modify place fun mark => do
            let count ← claimCount value.type
            guard (sizes.sum ≤ count)
            return (← mark) ++ sizes ++ List.replicate (count - sizes.sum) 1
        else
          values' := values'.push ([← locatedExpr computing value], value.type)
      let finals ← exitUpdates context tag updated
      let state ← get
      let types := updated.map fun binder => (state.types[binder]?).getD ClosedType.nat
      let instructions := state.steps.back!
      set { state with steps := state.steps.pop, names := saved, types := before }
      let returned := values'.toList.flatMap (·.1)
      let region : ProtocolRegion b := .mk [] instructions.toList (finals ++ returned)
      let results ← emitStep tag (fun key rs => .block key k rs region) (updated.size + returned.length)
      rebind { updates := updated, carried := types } (results.take updated.size)
      let mut rest := results.drop updated.size
      let mut next := #[]
      for (all, (parts, type)) in gathered.zip values' do
        next := next.push (all.push (rest.take parts.length, type))
        rest := rest.drop parts.length
      gathered := next
    for ((binder, values), mark) in (collected.zip gathered).zip marks do
      if binder.type.placed then
        -- each part of the collected name: the collection or the tuple of that part of the
        -- value of each iteration, made by the roles that hold the part
        let some reader := context.roles.readers[binder.id]?
          | defect "a collected name of handles or of claims without its reader"
        let roles := context.holders binder.id
        let mut made : Array (View × ValueName) := #[]
        for (view, index) in (partsOf binder.type).zipIdx do
          let who := view.roles roles reader
          if who.isEmpty then defect "a part of a handle or a claim that no role holds"
          let names := values.toList.filterMap (·.1[index]?)
          let value ← computeAt who do
            match binder.type with
            | .seq element (some count) =>
              builtin tag .make [.seq (← viewTy view element) (some count)] [] names
            | _ =>
              builtin tag .make [tupleOf (← values.toList.mapM fun (_, type) => viewTy view type)] []
                names
          made := made.push (view, value)
        let part (view : View) : Option ValueName := (made.find? (·.1 == view)).map (·.2)
        bind binder.id (.placed (part .shared) (part .holders) (part .reader) (mark.getD []))
      else
        let names := values.toList.filterMap (·.1.head?)
        let value ← computeAt (context.holders binder.id) do
          match binder.type with
          | .seq element (some count) => builtin tag .make [.seq (← ty element) (some count)] [] names
          | _ => builtin tag .make [← tupleTy (values.map (·.2))] [] names
        bind binder.id (.value value)

  /-- Emit an event and bind its results. -/
  partial def emitEvent (context : ProtocolContext) (mark : Typed.Mark) :
      Typed.Event → NamedM b Unit
    | .send binder payload _ receivers => do
      let some sender := context.roles.senders[mark.id]?
        | defect "a send whose sender the placement pass did not find"
      let value ← computeAt [sender] (emitExpr payload)
      let result ← protocolOp mark.id (.event (.flow .message sender receivers.toList) (← ty payload.type)) [value]
      if let some name := binder then bind name.id (.value result)
    | .draw binder law owner receivers => emitCoin mark.id binder law owner receivers.toList
    | .sample binder law owner => emitCoin mark.id binder law owner []
    | .attempt .. => throw (EmitFailure.waiting "an `attempt` (a later layer)")
    | .oracleSend binder payload kind _ reader => emitOracleSend context mark binder payload kind reader
    | .query binder handle _ positions count deferred data position row =>
      emitQuery context mark binder handle positions count deferred data position row
    | .open claims => emitOpen context mark claims
    | .apply results callee arguments specification roleMap order proofArguments => do
      -- each argument at the mapped holders of its port, in the order written; an argument
      -- with a handle or a claim in it is one operand a part
      let mut operands : Array (List ValueName) := arguments.map fun _ => []
      for position in order do
        let some argument := arguments[position]? | defect "an argument without its port"
        let roles := context.computing argument.info.id
        if argument.type.placed then
          let some reader := context.roles.argumentReaders[argument.info.id]?
            | defect "an argument of handles or of claims without its reader"
          let mut parts := []
          for view in View.all do
            if hasView view argument.type then
              parts := parts ++ [← computeAt (view.roles roles reader) (emitView view argument)]
          operands := operands.set! position parts
        else
          operands := operands.set! position [← computeAt roles (emitExpr argument)]
      -- one result a part of each result of the callee
      let declared ← match (← readThe Typing.EmitInput).table.content? callee with
        | some (.protocol _ declared) => pure (declared.map (·.2))
        | _ => pure #[]
      let types : Array ClosedType := results.zipIdx.map fun (binder, index) =>
        match binder, declared[index]? with
        | some binder, _ => binder.type
        | none, some (some type) => type
        | none, _ => .nat
      let views (type : ClosedType) : List View :=
        if type.placed then View.all.filter (hasView · type) else [.shared]
      let count := (types.map fun type => (views type).length).foldl (· + ·) 0
      let (site, given) ← emitStepAt mark.id
        (fun key rs => .op key rs (.apply ⟨callee⟩ roleMap.toList) operands.toList.flatten) count
      modify fun state => { state with
        specification := state.specification.push ⟨site, callee, specification, proofArguments⟩ }
      let mut rest := given
      for (binder, type) in results.zip types do
        let parts := views type
        let names := rest.take parts.length
        rest := rest.drop parts.length
        let some binder := binder | continue
        if type.placed then
          let part (view : View) : Option ValueName :=
            (parts.zip names).findSome? fun (found, name) => if found == view then some name else none
          bind binder.id (.placed (part .shared) (part .holders) (part .reader))
        else if let [name] := names then bind binder.id (.value name)

  partial def emitCoin (tag : Tag) (binder : Option Typed.Binder) (law : Typed.RowRef)
      (owner : Core.Role) (others : List Core.Role) : NamedM b Unit := do
    let some row := Typing.rowOf? law.request | throw (EmitFailure.waiting s!"unknown law {law.name}")
    let (.sampling, #[out]) := (row.kind, row.outputs) | defect "expected a sampling law with one result"
    let some t := StandardNames.typeOf? out | throw (EmitFailure.waiting "a law on a project type")
    unless law.name == "law.uniform" do throw (EmitFailure.waiting s!"unresolved law {law.name}")
    let result ← protocolOp tag (.event (.given (.coin (.uniform t)) owner others) (← ty out)) []
    if let some name := binder then bind name.id (.value result)
end

structure ProtocolEmission (b : Bindings) where
  definition : Core.Definition b.vocabulary
  sourceNodes : Array Tag
  specification : Array ApplicationArguments
  dynamicLoops : Array (Core.Key × List Core.Role)

/-- A protocol instance as a protocol of the named program: its ports that are not `spec`,
each once with its holders; its body; its results, each computed by its holders. -/
def emitProtocol (context : Context b) (protocol : ProtocolContext) (key : Core.Key)
    (body : Typed.ProtocolBody) : EmitM (ProtocolEmission b) := do
  let action : NamedM b (Core.Definition b.vocabulary) := do
    let mut inputs := #[]
    let mut ports := #[]
    for port in body.deployedPorts do
      let type := port.binder.type
      if type.placed then
        -- a port with a handle or a claim in it: one input a part, at the roles of the part
        let some reader := port.reader | defect "a port of handles or of claims without its reader"
        let roles := (port.holders.insert reader).toArray.toList
        let mut names : Array (Option ValueName) := #[]
        for view in View.all do
          if hasView view type then
            let name ← fresh
            inputs := inputs.push name
            ports := ports.push
              (⟨← viewTy view type, view.roles roles reader⟩ : Core.LTy b.vocabulary)
            names := names.push (some name)
          else names := names.push none
        bind port.binder.id (.placed (names[0]?.join) (names[1]?.join) (names[2]?.join))
      else
        let name ← fresh
        bind port.binder.id (.value name)
        inputs := inputs.push name
        ports := ports.push (⟨← ty type, port.holders.toArray.toList⟩ : Core.LTy b.vocabulary)
    emitProtocolStmts protocol body.statements
    let mut returned := #[]
    let mut outputs := #[]
    for result in body.results do
      let type := result.value.type
      if type.placed then
        -- a result with a handle or a claim in it: one result a part
        let some reader := result.reader | defect "a result of handles or of claims without its reader"
        let roles := (result.holders.insert reader).toArray.toList
        for view in partsOf type do
          returned := returned.push (← locatedView view roles reader result.value)
          outputs := outputs.push
            (⟨← viewTy view type, view.roles roles reader⟩ : Core.LTy b.vocabulary)
      else
        let holders := result.holders.toArray.toList
        returned := returned.push (← locatedExpr holders result.value)
        outputs := outputs.push (⟨← ty type, holders⟩ : Core.LTy b.vocabulary)
    let steps := ((← get).steps[0]?).getD #[]
    return .protocol key body.roster.size ports.toList outputs.toList (.mk inputs.toList steps.toList returned.toList)
  let (definition, state) ← (action.run context).run {}
  return ⟨definition, state.sourceNodes, state.specification, state.dynamicLoops⟩

end Zkc.Frontend.Emit.Named
