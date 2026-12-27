module

public import Quod.Frontend.Code

/-!
# Protocols in a text

A protocol is written once for all its roles, and gives one description. Each line is a step or
several, in the order of the text:

- `x = e` is computed by everyone, and with `@P`, or in the block of `P`, by the role `P`.
- `send` and `draw` bind what everyone then holds, and a private `send` what two roles hold.
- `guard @V f(…)` tells the definition `f`. Another check is lifted to a definition.
- A call names who plays each role of the protocol called. A role of the same name plays itself.

What the text does not name has one meaning. The claim is the one port of everyone, and the tuple
of several; the same holds for what a role starts with and for the results. Who has no port starts
with an empty tuple. That one is given where a protocol is called for whose claim, or for whose
role, the text has no argument; a role that has ports computes an empty tuple for it. An empty tuple
that everyone computes last stands for the results that the text does not name. No value that the
text names is taken for one that it does not name.

Arguments and results are computed in the order of the text, each by who gives it, and are then made
one value for each holder. So the slots of the description are in the order in which the first
calls are computed: an argument before what it is given to, and the definition that collects a
name after the body of its loop.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## Roles -/

/-- The role that a name is of. -/
def Frame.role (frame : Frame) (name : Name) : Elab Nat := do
  match frame.roles.idxOf? name.key with
  | some role => return role
  | none => reject name.position (.unknown .role)

/-- The roles that names are of. -/
def Frame.rolesOf (frame : Frame) : List Name → Elab (List Nat)
  | [] => return []
  | name :: rest => do return (← frame.role name) :: (← frame.rolesOf rest)

/-- Whose a value is that is marked with `@`: of one role, or of everyone. -/
def Frame.holder (frame : Frame) : Roles → Elab (Option Nat)
  | .all _ => return none
  | .one name => return some (← frame.role name)
  | .several position names => do
    let found ← frame.rolesOf names
    if found.length = frame.roles.length then return none
    reject position .someHold

/-- Whether a role is of the public verifier. -/
def Frame.verifies (frame : Frame) (role : Nat) : Bool :=
  frame.signature.verifiers.contains role

/-- A message that is not private is to everyone but the sender. -/
def Frame.toOthers (frame : Frame) (sender : Nat) (receivers : Roles) : Elab Unit := do
  let names := match receivers with
    | .all _ => []
    | .one name => [name]
    | .several _ names => names
  let found ← frame.rolesOf names
  match (names.zip found).find? (·.2 = sender) with
  | some (name, _) => reject name.position .receiver
  | none =>
    match receivers with
    | .all _ => return ()
    | _ => if found.length + 1 ≠ frame.roles.length then reject receivers.position .someHear

/-- A private message is to one other role, and neither from nor to a public verifier. -/
def Frame.toOne (frame : Frame) (sender : Nat) (receivers : Roles) : Elab Nat := do
  match receivers with
  | .one name =>
    let receiver ← frame.role name
    if receiver = sender then reject name.position .receiver
    if frame.verifies sender || frame.verifies receiver then reject name.position .privateTo
    return receiver
  | other => reject other.position .privateTo

/-- A value whose sender the text does not say, and who holds it does not tell. Where the value is
refused for a reason of its own, that is the reason. -/
def Site.unsent (site : Site) (value : Exp) : Elab Nat := do
  match ((site.of none).value value).run (← get) with
  | .error found => if found.stage ≠ .protocol then reject found.position found.rule
  | .ok _ => pure ()
  reject value.position .whose

/-- The role that a message is from, where the text does not say it: the one that holds all of a
value that not everyone holds. -/
def Site.sender (site : Site) (frame : Frame) (value : Exp) : Elab Nat := do
  let mut found : List Holders := []
  for (_, binding) in (← get).reads value do
    found := (← holding binding) :: found
  if found.all (·.isEveryone) then return ← site.unsent value
  match (List.range frame.roles.length).filter fun role =>
      found.all fun holders => holders.covers (.roles [role]) with
  | [role] => return role
  | _ => site.unsent value

/-! ## Events -/

/-- The kind of an oracle message, its static arguments, and the type of a message there. -/
def Site.oracle (site : Site) (kind : Exp) : Elab (Key × StaticArgs × Ty) := do
  match kind with
  | .use name statics none =>
    match site.environment.vocabulary.kind? name.key with
    | none => reject name.position (.unknown .kind)
    | some found =>
      let given ← static
        (staticsOf site.environment · name.position found.statics.signature statics)
      return (name.key, given, found.payload.instantiate given.naturals given.families)
  | other => reject other.position .kind

/-- A message: the level of what it binds. -/
def Site.send (site : Site) (frame : Frame) (value : Exp)
    (sender : Option Name) (privately : Bool) (receivers : Roles) (oracle : Option Exp) :
    Elab Nat := do
  let role ← match sender with
    | some name => frame.role name
    | none => site.sender frame value
  if privately then
    let receiver ← frame.toOne role receivers
    if let some kind := oracle then reject kind.position .privateOracle
    let level ← (site.of (some role)).value value
    site.takes Core.sendTo.statics.signature value.position (← typeAt level)
    modify fun state => { state with tells := joined state.tells [(role, receiver)] }
    site.step frame value.position (.sendTo role receiver (← typeAt level) (← placeOf level))
  else
    frame.toOthers role receivers
    let level ← (site.of (some role)).value value
    let made ← match oracle with
      | none =>
        site.takes Core.send.statics.signature value.position (← typeAt level)
        speaks role [Core.send.key]
        site.step frame value.position (.send role (← typeAt level) (← placeOf level))
      | some kind =>
        let (key, statics, message) ← site.oracle kind
        if (← typeAt level) ≠ message then reject value.position .gives
        speaks role [.ofKind key .send]
        site.step frame kind.position (.sendOracle role key statics (← placeOf level))
    hear made
    return made

/-- The type of what an operation draws: a coin or a sample. -/
def Site.drawn (site : Site) (operation : OperationDecl) (written : Exp) : Elab Ty := do
  let type ← static (typeOf site.environment · written)
  site.takes operation.statics.signature written.position type
  return type

/-- A coin: the level of what it binds. -/
def Site.draw (site : Site) (frame : Frame) (type : Exp) (sender : Name) (receivers : Roles) :
    Elab Nat := do
  let role ← frame.role sender
  if !frame.verifies role then reject sender.position .drawer
  frame.toOthers role receivers
  let drawn ← site.drawn Core.coin type
  speaks role [Core.coin.key]
  let made ← site.step frame type.position (.coin role drawn)
  hear made
  return made

/-- A definition is told, at values that everyone holds: a check. -/
def Site.tell (site : Site) (frame : Frame) (position : Position) (slot : Nat)
    (sizes : List Size) (levels : List Nat) (type : Ty) : Elab Unit := do
  if type ≠ .bool then reject position .truth
  asks (((← get).slots[slot]?).map (·.2.interface.keys)).toList.flatten
  let _ ← site.step frame position (.tell slot sizes (← placesOf levels))

/-- The role of a check is the one public verifier. -/
def Frame.checks (frame : Frame) (name : Name) : Elab Unit := do
  if frame.signature.verifiers ≠ [← frame.role name] then reject name.position .checker

/-- A check that is written as an expression. A call of a definition tells that definition. -/
def Site.guard (site : Site) (frame : Frame) (value : Exp) : Elab Unit := do
  let site := site.of none
  let named := match value.bare with
    | .use name statics (some arguments) =>
      (site.environment.definitions.find? (·.name = name.key)).map fun found =>
        (name, found, statics, arguments)
    | _ => none
  let (slot, sizes, levels, type) ← match named with
    | some (name, found, statics, arguments) =>
      callee name found statics arguments (site.values arguments)
    | none => site.lift value.position [value] fun site => site.value value
  site.tell frame value.position slot sizes levels type

/-! ## Calls -/

/-- What a role, or everyone, gives where the text has no argument: the empty tuple that it
starts with, where it has no port, and else one that it computes. -/
def Site.nothing (site : Site) (frame : Frame) (position : Position) (who : Option Nat) :
    Elab Nat := do
  match frame.portless.find? (·.1 = who) with
  | some (_, level) => return level
  | none => (site.of who).unit position

/-- The values of one holder as one value. -/
def Site.bundle (site : Site) (frame : Frame) (position : Position) (who : Option Nat)
    (levels : List Nat) : Elab Nat := do
  if levels.isEmpty then site.nothing frame position who
  else (site.of who).together position levels

/-- What is of one holder, in order. -/
def heldBy {α : Type} (who : Option Nat) (entries : List (Option Nat × α)) : List α :=
  (entries.filter (·.1 = who)).map (·.2)

/-- The arguments of a call in order, each for whom of the protocol called: it is computed by who
plays that role, or by everyone. -/
def Site.given (site : Site) (sizes : List Size) (players : List Nat) :
    List (HeldPort × Exp) → Elab (List (Option Nat × Nat))
  | [] => return []
  | (port, argument) :: rest => do
    let level ← (site.of (port.who.bind (players[·]?))).value argument
    if (← typeAt level) ≠ port.type.instantiate sizes [] then reject argument.position .argument
    return (port.who, level) :: (← site.given sizes players rest)

/-- Who plays each role of a protocol that is called: the role that the text names, and a role of
the same name where it names none. -/
def Frame.players (frame : Frame) (position : Position) (players : List (Name × Name)) :
    List Key → Elab (List Nat)
  | [] => return []
  | formal :: rest => do
    let player ← match players.find? (·.1.key = formal) with
      | some (_, actual) => frame.role actual
      | none => match frame.roles.idxOf? formal with
        | some role => return role :: (← frame.players position players rest)
        | none => reject position .player
    return player :: (← frame.players position players rest)

/-- What each result of a protocol stands for after a call whose transcript is at `level`: the
output is after it, and then what each role gets. -/
def resultBindings (level : Nat) (results : List (Option Nat)) : List Binding :=
  results.zipIdx.map fun (who, place) =>
    { level := match who with
        | none => level + 1
        | some role => level + 2 + role
      path := if (results.filter (· = who)).length = 1 then []
        else [((results.take place).filter (· = who)).length] }

/-- The slot of a protocol that is called. The first call gives it. -/
def protocolSlot (found : ProtocolDefinition) : Elab Nat := do
  let state ← get
  match state.protocols.findIdx? (·.name = found.name) with
  | some slot => return slot
  | none =>
    set { state with protocols := state.protocols ++ [found] }
    return state.protocols.length

/-- The witness of each role of a protocol that is called. -/
def Site.witnesses (site : Site) (frame : Frame) (position : Position)
    (values : List (Option Nat × Nat)) : List (Nat × Nat) → Elab (List Nat)
  | [] => return []
  | (player, formal) :: rest => do
    let level ← site.bundle frame position (some player) (heldBy (some formal) values)
    return level :: (← site.witnesses frame position values rest)

/-- What the roles of a protocol that is called do, as done by who plays them. -/
def performed (signature : DescriptionSignature) (players : List Nat) : Elab Unit := do
  for (player, role) in players.zip signature.roles do
    owns player role.own.keys
    speaks player (Announcement.keys role.says)
    let receivers := (role.tells.filterMap (players[·]?)).filter (· ≠ player)
    modify fun state => { state with tells := joined state.tells (receivers.map (player, ·)) }
  asks signature.decisionInterface.keys

/-- A call of a protocol: what its results stand for. -/
def Site.call (site : Site) (frame : Frame) (name : Name) (statics arguments : List Exp)
    (players : List (Name × Name)) : Elab (List Binding) := do
  match site.environment.protocols.find? (·.name = name.key) with
  | none => reject name.position (.unknown .protocol)
  | some found =>
    let signature := found.code.signature
    if statics.length ≠ signature.naturals then
      reject name.position (.statics signature.naturals)
    let sizes ← static (sizesOf · statics)
    if arguments.length ≠ found.ports.length then
      reject name.position (.arguments found.ports.length)
    if let some (formal, _) := players.find? fun entry => !found.roles.contains entry.1.key then
      reject formal.position (.unknown .role)
    let actors ← frame.players name.position players found.roles
    let given ← site.given sizes actors (found.ports.zip arguments)
    let claim ← site.bundle frame name.position none (heldBy none given)
    let witnesses ← site.witnesses frame name.position given actors.zipIdx
    let slot ← protocolSlot found
    performed signature actors
    let level ← site.step frame name.position (.invoke slot sizes actors (← placeOf claim)
      (← placesOf witnesses) (signature.output.instantiate sizes [])
      (signature.roles.map fun role => role.result.instantiate sizes [])
      (signature.transcript.instantiate sizes []))
    return resultBindings level (found.results.map (·.who))

/-- Give the results of a call their names. Where there are several, a name that nothing reads is
refused, for `_` can stand there. -/
def giveResults (parts : List Part) (bindings : List Binding) : Elab Unit := do
  for (part, binding) in parts.zip bindings do
    if let .named name := part then
      fresh name
      bindName name.key binding
      if parts.length ≠ 1 then owe name

/-! ## Loops -/

/-- The definition that takes an entry of every round out of the transcripts of a loop, at a path
from the round's transcript. The types are over the static naturals of the definition. -/
def column (vocabulary : Vocabulary) (naturals : Nat) (round item : Ty) (bound : Size)
    (path : List Nat) : Def :=
  let steps := path.zipIdx.map fun (part, place) =>
    Statement.compute ((typeOfPart round (path.take (place + 1))).getD item)
      (.project (if place = 0 then 1 else 0) part)
  let items : Ty := .sequence item bound
  { vocabulary := vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨naturals, [.sequence round bound], items, ⟨[], []⟩⟩
    body := .mk [
      .compute (.tuple []) (.tuple []),
      .loop (.tuple [.tuple [], items]) bound (.tuple []) 0 [1] item
        (.mk (steps ++ [.compute (.tuple [.tuple [], item]) (.tuple [path.length, 0])]) 0),
      .compute items (.project 0 1)] 0 }

/-- Collect an entry of every round: everyone calls the definition that takes it out of the
transcripts at `level`. -/
def Site.collect (site : Site) (position : Position) (level : Nat) (path : List Nat) :
    Elab Nat := do
  let indices := (← get).indices
  match closedType site.naturals indices (← typeAt level) with
  | .sequence round bound =>
    match typeOfPart round path with
    | none => reject position .unsaid
    | some item =>
      let code := column site.environment.vocabulary (site.naturals + indices) round item bound path
      match code.check with
      | .error why => reject position (.check why)
      | .ok _ =>
        let slot ← newSlot code []
        let sizes := closedArguments site.naturals indices
        (site.of none).make position
          (.call (code.signature.result.instantiate sizes []) slot sizes [← placeOf level])
  | _ => reject position .sequence

/-- Where a collected name stands in the transcript of a round. -/
def saidAt (source : Name) : Elab (List Nat) := do
  let binding ← lookup source
  match (← get).heard.find? (·.1 = binding.level), binding.role with
  | some (_, entry), none => return entry :: binding.path
  | _, _ => reject source.position .unsaid

/-- Where the collected names stand in the transcript of a round. -/
def saidAll : List (Name × Name) → Elab (List (Name × List Nat))
  | [] => return []
  | (target, source) :: rest => do return (target, ← saidAt source) :: (← saidAll rest)

/-- Whether a step is of one role alone, or computes. -/
def isQuiet : Step → Bool
  | .own _ _ | .perform _ _ _ _ _ | .shared _ => true
  | _ => false

/-- What each carried name stands for before a loop. -/
def carriedBindings : List Key → Elab (List Binding)
  | [] => return []
  | key :: rest => do
    match (← get).names.find? (·.1 = key) with
    | some (_, binding) => return binding :: (← carriedBindings rest)
    | none => carriedBindings rest

/-- Who holds each of the values that names stand for. -/
def holdingAll : List Binding → Elab (List Holders)
  | [] => return []
  | binding :: rest => do return (← holding binding) :: (← holdingAll rest)

/-- The carried names, whose values stand from `level` on. -/
def carriedFrom (level : Nat) (keys : List Key) (before : List Binding) : List (Key × Binding) :=
  (keys.zip before).zipIdx.map fun ((key, binding), place) =>
    (key, { level := level + place, role := binding.role })

/-- A loop of a protocol, whose body is elaborated by `run`. It carries each `mut` name as whoever
holds it does, and its rounds are entries of the transcript. -/
def Site.rounds (site : Site) (frame : Frame) (position : Position) (index : Name) (bound : Exp)
    (carried : List Typed) (collected : List (Name × Name)) (body : List Stmt)
    (run : Elab Unit) : Elab Unit := do
  fresh index
  let scope := (← get).scope
  let count ← static (sizeOf · bound)
  let changed ← carriedKeys carried body
  let before ← carriedBindings changed
  let holders ← holdingAll before
  let (levels, types) ←
    site.starts position (scope.under index.key count false) count carried changed
  let over : List (Key × Binding × Ty) ← site.over count changed (readInRounds index.key body)
  let sequences : List (Key × Binding) := over.map fun (key, binding, _) => (key, binding)
  let outer ← get
  let places ← placesOf (over.map (·.2.1.level))
  let starts ← placesOf levels
  let values := (holders.zip (types.zip starts)).map fun (who, type, start) =>
    (⟨who, type, start⟩ : Carried)
  match Joint.enterLoop (outer.description site frame.signature) outer.indices outer.bounds count
      values places with
  | .error why => reject position (.check why)
  | .ok bounds =>
    let base := outer.context.length
    set { outer with
      scope := scope.under index.key count true
      indices := outer.indices + 2
      context := bounds.map Bound.type
      holders := bounds.map Bound.holders
      names := carriedFrom (base + over.length) changed before ++ outer.names
      items := roundItems index.key base sequences ++ outer.items
      steps := []
      wires := []
      heard := [] }
    run
    let paths ← saidAll collected
    let last ← placesOf (← site.ends position carried changed types)
    leave outer
    let inner ← get
    if changed.isEmpty && inner.steps.all isQuiet then reject position .quietLoop
    set { outer with
      mutables := inner.mutables.take outer.mutables.length
      unread := inner.unread
      slots := inner.slots
      asked := inner.asked
      protocols := inner.protocols
      own := inner.own
      says := inner.says
      tells := inner.tells }
    let level ← site.step frame position (.loop count values places (.mk inner.steps.reverse last))
    modify fun state => { state with
      names := carriedFrom level changed before ++ state.names }
    let transcripts := level + changed.length
    for (target, path) in paths do
      fresh target
      bindName target.key { level := ← site.collect target.position transcripts path }

/-! ## Statements -/

/-- The site of a statement: of the role that `@` or the block gives, and of everyone where
neither stands. -/
def Site.marked (site : Site) (frame : Frame) (block : Option Nat) (held : Option Roles) :
    Elab Site := do
  match held with
  | some roles => return site.of (← frame.holder roles)
  | none => return site.of block

/-- The site of what one role does. -/
def Site.acting (site : Site) (frame : Frame) (block : Option Nat) (position : Position)
    (held : Option Roles) : Elab Site := do
  let site ← site.marked frame block held
  match site.frame.bind (·.who) with
  | some _ => return site
  | none => reject position .actor

/-- A new name is of who computes here. -/
def Site.role (site : Site) : Option Nat := site.frame.bind (·.who)

/-- An update is where the name is: in the block of its role, or outside of every block. -/
def updatesHere (block : Option Nat) (name : Name) : Elab Unit := do
  let state ← get
  if state.mutables.any (·.name.key = name.key) then
    if let some (_, binding) := state.names.find? (·.1 = name.key) then
      let same := match ← holding binding, block with
        | .everyone, none => true
        | .roles [role], some here => role = here
        | _, _ => false
      if !same then reject name.position .updater

mutual

/-- A statement of a protocol, in the block of a role or outside. -/
def Site.act (site : Site) (frame : Frame) (block : Option Nat) : Stmt → Elab Unit
  | .bind _ mutable pattern held value => do
    let site ← site.marked frame block held
    let (binding, named) ← site.source value
    give pattern binding named
    if mutable then
      modify fun state => { state with
        mutables := state.mutables ++ pattern.names.map fun name => ⟨name, false⟩ }
  | .update name value => do
    updatesHere block name
    (site.of block).update name value
  | .sample name held type => do
    let site ← site.acting frame block name.position held
    let drawn ← site.drawn Core.sample type
    let level ← site.make type.position (.op drawn Core.sample.key ⟨[], [drawn]⟩ [])
    give (.whole name) { level, role := site.role } false
  | .ask pattern held operation statics arguments => do
    let site ← site.acting frame block pattern.position held
    give pattern { level := ← site.ask operation statics arguments, role := site.role } false
  | .send pattern value sender privately receivers oracle => do
    give pattern
      { level := ← site.send frame value sender privately receivers oracle } false
  | .draw pattern type sender receivers => do
    give pattern { level := ← site.draw frame type sender receivers } false
  | .call position pattern name statics arguments players => do
    let bindings ← site.call frame name statics arguments players
    match pattern with
    | none => if !bindings.isEmpty then reject position (.results bindings.length)
    | some (.whole name) =>
      if bindings.length ≠ 1 then reject position (.results bindings.length)
      giveResults [.named name] bindings
    | some (.parts _ parts) =>
      if bindings.length ≠ parts.length then reject position (.results bindings.length)
      giveResults parts bindings
  | .guard _ role value => do
    frame.checks role
    site.guard frame value
  | .check position role body => do
    frame.checks role
    let (slot, sizes, levels, type) ← site.lift position (Stmt.expressionsOf body) fun site =>
      site.suite position body
    site.tell frame position slot sizes levels type
  | .block role body => do
    site.actAll frame (some (← frame.role role)) body
  | .loop position index bound carried collected body =>
    site.rounds frame position index bound carried collected body (site.actAll frame block body)
  | .result position _ => reject position .returnLast

/-- Statements of a protocol, in order. -/
def Site.actAll (site : Site) (frame : Frame) (block : Option Nat) : List Stmt → Elab Unit
  | [] => return ()
  | first :: rest => do
    site.act frame block first
    site.actAll frame block rest

end

/-! ## Protocols -/

/-- The ports of a protocol, or its results. -/
def portsOf (environment : Environment) (naturals : Nat) (frame : Frame) :
    List Port → Elab (List HeldPort)
  | [] => return []
  | port :: rest => do
    let who ← frame.holder port.held
    let type ← static fun scope => headType environment scope naturals port.type
    return ⟨port.name.key, who, type⟩ :: (← portsOf environment naturals frame rest)

/-- The type of what one holder has at the ports. -/
def bundled (who : Option Nat) (ports : List HeldPort) : Ty :=
  match heldBy who (ports.map fun port => (port.who, port.type)) with
  | [type] => type
  | types => .tuple types

/-- What the names of the ports of one holder stand for, whose value is at a level. -/
def portNames (who : Option Nat) (level : Nat) (ports : List HeldPort) : List (Key × Binding) :=
  carriedNames (heldBy who (ports.map fun port => (port.who, port.name))) level []

/-- Names in a head are of nothing else, and are in use after it. That a list of them holds no
name twice is a rule of the tree. -/
def reserve : List Name → Elab Unit
  | [] => return ()
  | name :: rest => do
    fresh name
    reserve rest
    modify fun state => { state with reserved := name.key :: state.reserved }

/-- The records of the roles under which every step is allowed. -/
def openRecords (vocabulary : Vocabulary) (roles : List RoleItem)
    (ports results : List HeldPort) : List Role :=
  let keys := Core.sample.key :: (askable vocabulary).keys
  let says := Core.send.key :: Core.coin.key ::
    vocabulary.kinds.map fun kind => OperationKey.ofKind kind.key .send
  roles.zipIdx.map fun (role, place) =>
    ⟨role.isPublic, bundled (some place) ports, bundled (some place) results, ⟨keys, []⟩,
      says.map .fixed, List.range roles.length⟩

/-- What each role does, as the steps have it. -/
def State.records (state : State) (roles : List Role) : List Role :=
  roles.zipIdx.map fun (role, place) =>
    { role with
      own := ⟨(state.own.filter (·.1 = place)).map (·.2), []⟩
      says := (state.says.filter (·.1 = place)).map fun entry => .fixed entry.2
      tells := (state.tells.filter (·.1 = place)).map (·.2) }

/-- The expressions that a protocol returns, one for each of its results. -/
def returned (name : Name) (count : Nat) : Option (Position × Exp) → Elab (List Exp)
  | none => if count = 0 then return [] else reject name.position .noReturn
  | some (position, value) =>
    match count, value with
    | 0, _ => reject position (.results 0)
    | 1, value => return [value]
    | count, .tuple _ parts =>
      if parts.length = count then return parts else reject position (.results count)
    | count, _ => reject position (.results count)

/-- What is returned for the results in order, each computed by who holds the result. A result may
have the name of what the body returns for it, and not of what it returns for another one. -/
def Site.returns (site : Site) (results : List HeldPort) :
    List (HeldPort × Exp) → Elab (List (Option Nat × Nat))
  | [] => return []
  | (port, value) :: rest => do
    if let .use name [] none := value.bare then
      if name.key ≠ port.name && results.any (·.name = name.key) then
        reject name.position .otherResult
    let level ← (site.of port.who).value value
    if (← typeAt level) ≠ port.type then reject value.position .gives
    return (port.who, level) :: (← site.returns results rest)

/-- The results of each holder as one value, where it has any. -/
def Site.yields (site : Site) (position : Position) (values : List (Option Nat × Nat)) :
    List (Option Nat) → Elab (List (Option Nat))
  | [] => return []
  | who :: rest => do
    let own := heldBy who values
    let level ← if own.isEmpty then pure none else some <$> (site.of who).together position own
    return level :: (← site.yields position values rest)

/-- The description of a body that has been elaborated. -/
def State.protocol (state : State) (vocabulary : Vocabulary) (signature : DescriptionSignature)
    (results : List Nat) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := state.slots.map (·.2)
  packages := []
  signature := { signature with
    roles := state.records signature.roles
    transcript := .tuple state.wires
    decisionInterface := ⟨state.asked, []⟩ }
  protocols := state.protocols.map (·.code.signature)
  body := .mk state.steps.reverse results

/-- The ports of the results, in order. -/
def Results.ports : Results → List Port
  | .none => []
  | .one port => [port]
  | .several ports => ports

/-- What the head and the body of a protocol give. -/
structure Performed where
  ports : List HeldPort
  results : List HeldPort
  code : Description
  slots : List Called
  calls : List Key

/-- A protocol with its description, which passes the datum's check of descriptions, as each
definition that the text writes in place passes the check of code. Each declares what it mentions
and nothing else. -/
def checkedProtocol (environment : Environment) (item : ProtocolItem) (made : Performed) :
    Except Refusal ProtocolDefinition :=
  let made := { made with code := made.code.least, slots := made.slots.map Called.least }
  match made.code.check, made.slots.all Called.passes with
  | .error why, _ => refuse item.name.position (.check why)
  | .ok _, false => refuse item.name.position (.check (.type "what is written in place"))
  | .ok _, true =>
    (environment.linkProtocol item.name.position made.code made.slots made.calls).map
      fun linked => {
        name := item.name.key
        exported := item.exported
        naturals := item.naturals.map (·.key)
        roles := item.roles.map (·.name.key)
        ports := made.ports
        results := made.results
        code := made.code
        slots := made.slots
        calls := made.calls
        linked }

/-- The body of a protocol, elaborated from a state whose scope is that of its static naturals. -/
def protocolBody (environment : Environment) (item : ProtocolItem) : Elab Performed := do
  let naturals := item.naturals.length
  let roles := item.roles.map (·.name.key)
  let count := roles.length
  let holders := none :: (List.range count).map some
  reserve (item.roles.map (·.name))
  let plain : Frame := { signature := ⟨0, [], .bool, .bool, .bool, ⟨[], []⟩⟩, roles }
  let ports ← portsOf environment naturals plain item.ports
  let results ← portsOf environment naturals plain item.results.ports
  let head ← get
  reserve (item.ports.map (·.name))
  reserve (item.results.ports.map (·.name))
  let signature : DescriptionSignature := {
    naturals
    roles := openRecords environment.vocabulary item.roles ports results
    claim := bundled none ports
    output := bundled none results
    transcript := .tuple []
    decisionInterface := askable environment.vocabulary }
  let portless := holders.zipIdx.filter fun (who, _) => !ports.any (·.who = who)
  let frame : Frame := { signature, roles, portless }
  let site : Site := ⟨environment, naturals, some frame⟩
  let start : State := { head with
    context := (holders.map (bundled · ports)).reverse
    holders := (holders.map holdersOf).reverse
    names := holders.zipIdx.flatMap fun (who, level) => portNames who level ports }
  set start
  let (body, last) := match item.body.getLast? with
    | some (.result position value) => (item.body.dropLast, some (position, value))
    | _ => (item.body, none)
  site.actAll frame none body
  let returned ← returned item.name results.length last
  let values ← site.returns results (results.zip returned)
  let yielded ← site.yields item.name.position values holders
  let closing ← if yielded.contains none then site.unit item.name.position else pure 0
  leave start
  let places ← placesOf (yielded.map (·.getD closing))
  let state ← get
  return {
    ports
    results
    code := state.protocol environment.vocabulary signature places
    slots := state.slots.map (·.1)
    calls := state.protocols.map (·.name) }

/-- **The description that a protocol of a text gives.** -/
def performing (environment : Environment) (item : ProtocolItem) :
    Except Refusal ProtocolDefinition := do
  let scope ← environment.scope item.name item.naturals
  let (made, _) ← (protocolBody environment item).run { scope, context := [], names := [] }
  checkedProtocol environment item made

end

end Quod.Frontend
