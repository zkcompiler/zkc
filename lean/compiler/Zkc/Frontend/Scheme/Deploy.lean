module

public import Zkc.Frontend.Driver.Bodies
public import Zkc.Frontend.Emit.Root
public import Zkc.Frontend.Static.Members
public import Zkc.Frontend.Semantics.StandardTypes

public section
set_option autoImplicit false

/-!
# A scheme of the source, deployed as a declaration of the core

A `scheme` names a protocol and, in its lines, the modules that deploy it: a suite, a layout.
The core deploys a scheme from a declaration (`Core.Declaration`), which names, for each
member of those modules that a line applies, a definition of the admitted program. This is
where the frontend writes that declaration.

It asks the core what the scheme asks of its modules (`Core.Declaration.asks`, on the admitted
package of the protocol alone): which leaf types are absorbed and written, which coins are
derived. For each it makes the instance of the member of the source that serves it, by one
table: a natural below a bound, an element of a prime field and a group element are the
layout's three leaves; the suite's challenge field, `nonzero` of it and an index below a bound
have a decoder; a draw's units are a `squeeze` at their count. It then emits those instances
with the protocol, has the core admit the package, and asks for the resolution of the
declaration. Nothing of the scheme's schedule is decided here: the core's resolution is the
judge, and a refusal of it is reported in the source's terms.

A scheme *waits* where a line, its suite or a type that it writes belongs to a part that is
not built: it logs nothing, and its report holds the reason. A scheme that breaks a rule of
the language (SC3, SC4, SC5) is refused with a diagnostic.
-/

namespace Zkc.Frontend.Scheme

open Syntax Static
open Zkc.Vocabulary.Project (LinkedType)

/-- The lines of a scheme, read: its construction, the prover and the layout where they are
written, the roles that are offline and ideal, and the first line of a part that is not
built, as the reason the scheme waits. -/
structure Lines where
  construction : Syntax.Construction
  place : Span
  prover : Option Name := none
  layout : Option Path := none
  offline : Array Name := #[]
  ideal : Array Name := #[]
  later : Option String := none

/-- Read the lines of a scheme. A scheme has one `construction` line (SC5), which the
instantiation of the scheme has checked. -/
def readLines (scheme : SchemeEntry) : CompileM Lines := do
  let some (place, construction) := scheme.lines.findSome? fun
      | .construction span construction => some (span, construction)
      | _ => none
    | throw .abandoned
  let mut lines : Lines := { construction, place }
  let later (lines : Lines) (reason : String) : Lines :=
    if lines.later.isSome then lines else { lines with later := some reason }
  for line in scheme.lines do
    match line with
    | .construction .. => pure ()
    | .prover span role =>
      if lines.prover.isSome then
        refuse "SC3" span s!"scheme `{scheme.name}` has a second `prover` line: a scheme has one"
      lines := { lines with prover := some role }
    | .offline _ roles => lines := { lines with offline := lines.offline ++ roles }
    | .ideal _ roles => lines := { lines with ideal := lines.ideal ++ roles }
    | .layout span path adjustments =>
      if lines.layout.isSome then
        refuse "SC5" span s!"scheme `{scheme.name}` has a second `layout` line: a scheme has one"
      lines := { lines with layout := some path }
      if adjustments.isSome then
        lines := later lines "its `layout` line with `carry` or `recover`: carried and recovered sites are not constructed yet"
    | .context .. => lines := later lines "its `context` line: a context in the statement is not constructed yet"
    | .commit .. => lines := later lines "its `commit` line: a commitment scheme is not constructed yet (layer D)"
    | .pin .. => lines := later lines "its `pin` line: a pinned send is not constructed yet"
    | .grind .. => lines := later lines "its `grind` line: grinding is not constructed yet"
    | .retry .. => lines := later lines "its `retry` line: attempts are not constructed yet"
    | .samples .. => lines := later lines "its `samples derived by` line: derived samples are not constructed yet"
  return lines

/-! ## From a type of the core to a member of the source -/

mutual
  /-- A type of a project, as a static argument of a primitive, read back as the source's
  type. -/
  partial def closedOfParameter? : Zkc.Vocabulary.Project.Parameter → Option ClosedType
    | .type .bool _ => some .bool
    | .type .nat _ => some .nat
    | .type (.index bound) _ => some (.index bound)
    | .type (.nominal row) arguments => (ClosedType.nominal row ·) <$> valuesOfParameters? arguments
    | _ => none
  partial def valuesOfParameters? :
      Zkc.Vocabulary.Project.Parameters → Option (Array StaticValue)
    | .nil => some #[]
    | .cons head rest => do
      let value ← match head with
        | .natural value => some (StaticValue.natural value)
        | .moduleRef inst => some (.«module» inst)
        | type => StaticValue.type <$> closedOfParameter? type
      return #[value] ++ (← valuesOfParameters? rest)
end

/-- A type of the core in the source's words, for a message: a standard type and a type of a
project as the source writes them, where they are read back. -/
partial def describeType (state : Compile.State) : LinkedType → String
  | .bool => "`bool`"
  | .nat => "`nat`"
  | .fin bound => s!"`index<{bound}>`"
  | .nominal (.inl key) =>
    match StandardNames.closed? (.nominal key) with
    | some closed => s!"`{renderType state closed}`"
    | none => "a type of the vocabulary"
  | .nominal (.inr parameter) =>
    match closedOfParameter? parameter with
    | some closed => s!"`{renderType state closed}`, a type of the project"
    | none => "a type of the project"
  | .seq item _ => s!"a collection of {describeType state item}"
  | .tuple _ => "a tuple"
  | .record .. => "a record"
  | .variant .. => "an enumeration"

/-- **The leaf of a layout that writes a leaf type of the core**: the names of its writer and
its reader in the interface `zkc::layout::Layout`, and the value of their own static
parameter. A natural below a bound; an element of a prime field; a group element. None for
any other type: no layout has a leaf for it. -/
def leafMember? (vocabulary : Vocabulary) : LinkedType → Option (String × String × StaticValue)
  | .fin bound => some ("write_natural", "read_natural", .natural bound)
  | .nominal (.inl key) => do
    let type ← StandardNames.closed? (.nominal key)
    if hasSort vocabulary type "PrimeField" then some ("write_field", "read_field", .type type)
    else if hasSort vocabulary type "Group" then some ("write_group", "read_group", .type type)
    else none
  | _ => none

/-- A declaration of a module of the library, by the module's path and its own name. -/
def libraryDeclaration? (program : Program) (module name : String) : Option DeclarationId := do
  let owner ← program.modules[module]?
  let inner ← (program.declarations[owner]?).bind (·.inner)
  let .declaration id ← (program.namespaces[inner]?).bind (·.names[name]?) | none
  some id

/-- Whether a module instance implements an interface of the library, by its qualified name. -/
def implements (state : Compile.State) (inst : InstanceId) (interface : String) : Bool :=
  match state.table.entryAt? inst with
  | some { state := .done (.data (.«module» interfaces _)), .. } =>
    interfaces.applications.any fun (id, _) => qualifiedName state.program id == interface
  | _ => false

/-! ## The members that a scheme names -/

/-- A definition that a declaration names: under which slot of which module, how the source
writes it, and the instance once it is made. -/
structure Named where
  slot : Core.Key
  title : String
  instance_ : InstanceId

/-- The members of the scheme's modules, as they are made: those of the suite, those of the
layout, and the bound on the draws of each decoder. A member is made once: a second request
for the same member of the same module at the same values finds the first. -/
structure Members where
  made : Array ((InstanceId × String × Array StaticValue) × InstanceId) := #[]
  functions : Array (DeclarationId × Array StaticValue × InstanceId) := #[]
  suite : Array Named := #[]
  layout : Array Named := #[]
  bounds : Array (InstanceId × Nat) := #[]

/-- Why a member cannot be named, where it is no refusal: the scheme waits. -/
abbrev Waits := String

/-- The body of an instance that a scheme's declaration names, typed; and that a step of a
scheme can apply it: it is typed to the end and cannot stop. A function bound to a row is
applied as it is. -/
def typeNamed (inst : InstanceId) (title : String) (place : Span) : CompileM (Option Waits) := do
  observeApplication inst place
  useQueryReads ⟨.signature, inst⟩
  Typing.typeBody inst place
  match (← get).results.body? inst with
  | some (.done code) =>
    if let some why := code.waiting then return some s!"{title}, which waits for {why}"
    -- a member of an interface cannot stop where the interface does not say so (SP9); this is
    -- for a function that is no member
    if code.canStop then
      refuse "SC5" place
        s!"{title} can stop: a function that a step of a scheme applies has no guard (a reader and a decoder return `Option`)"
    return none
  | some (.row _) => return none
  | some (.protocol code) => return code.waiting.map fun why => s!"{title}, which waits for {why}"
  | some (.waiting why) => return some s!"{title}, which waits for {why}"
  | some (.exhausted exhaustion) => throw (.exhausted exhaustion)
  | some .failed => throw .abandoned
  | _ => throw (.defect s!"{title} has no typed body")

/-- The instance of a member of a module at values of its own static parameters, typed. The
scheme waits where the module gives the member no definition in source. -/
def member (members : Members) (inst : InstanceId) (name : String) (own : Array StaticValue)
    (place : Span) : CompileM (Except Waits (InstanceId × Members)) := do
  let state ← get
  if let some (_, found) := members.made.find? fun ((i, n, values), _) =>
      i == inst && n == name && values.size == own.size &&
        (values.zip own).all fun (a, b) => a.beq b then
    return .ok (found, members)
  let title := s!"`{renderInstance state inst}::{name}`"
  let some found ← memberInstance inst name own { description := title, span := place }
    | return .error s!"{title}: the member of a module bound to the vocabulary is not written in source"
  if let some why ← typeNamed found title place then return .error why
  return .ok (found, { members with made := members.made.push ((inst, name, own), found) })

/-! ## What the core's refusal says in the source's terms -/

/-- The event of the protocol at a site of the core, as the source names it: its name, where
it has one, and its line. An event of a protocol that the scheme's protocol applies is named
by the application. -/
def describeSite (code : Typing.ProtocolCode) (site : Core.Site) : String × Option Span :=
  let key := (site.through.head?.getD site.key).number
  match code.sites.find? (·.instruction == some key) with
  | some entry =>
    let inner := if site.through.isEmpty then "" else "an event of the protocol applied at "
    let name := (entry.name.map (s!"`{·}` ")).getD ""
    (s!"{inner}{name}(line {entry.place.start.line})", some entry.place)
  | none => ("an event of the protocol", none)

/-- **A check of the core's resolution as a rule of the language**: the rule and what it says
of the scheme. A check that no source reaches is a defect of the frontend. -/
def ruleOf : Core.Resolution.Check → String × String
  | .roles =>
    ("SC3", "the protocol does not tell its prover from its verifier: exactly two roles are online, the prover is the one that sends to the other, or the one that does not draw; where no online role sends to the other and none draws, write `prover P`, and a written `prover P` names the computed role")
  | .message => ("SC3", "under `derived` only the prover sends to the verifier")
  | .coin =>
    ("SC3", "a `draw` under `derived` is the verifier's and the prover hears it, or nobody hears it: the role that sends is the prover and the role that draws is the verifier")
  | .request => ("SC3", "a request that the prover or the verifier hears is its own")
  | .bound =>
    ("SC4", "an input is held by the verifier alone; under `construction derived` such an input is `private`")
  | .interactiveFields =>
    ("SC5", "`construction interactive` admits no `layout` and no `samples` line, has two online roles or more, and its prover, where written, is online")
  | .interactiveScope =>
    ("SC5", "`construction interactive` admits no `retry` line, and every guard with the reason `abort` is in an attempt")
  | .scope =>
    ("SC5", "every guard with the reason `abort` is in the region that an attempt of the prover starts")
  | .abortOwner => ("SC5", "a guard with the reason `abort` is the prover's alone")
  | .functions =>
    ("SC5", "a function of the program has a guard with the reason `abort`: only the protocol of a scheme aborts")
  | .layoutUnit => ("SC5", "the unit of the layout is a linear type")
  | .online => ("SC5", "under `derived` every role is online")
  | check => ("defect", s!"a defect of the frontend: the core refuses the declaration that it wrote for the scheme, by its check `{reprStr check}`")

/-- Refuse a scheme for a refusal of the core's resolution. -/
def refuseBy {α : Type} (scheme : SchemeEntry) (lines : Lines) (code : Typing.ProtocolCode)
    (refusal : Core.Resolution.Refusal) : CompileM α := do
  let (rule, text) := ruleOf refusal.check
  let at_ := match refusal.site with
    | some site => s!", at {(describeSite code site).1}"
    | none => ""
  if rule == "defect" then throw (.defect s!"{text}{at_} (scheme `{scheme.name}`)")
  refuse rule lines.place s!"scheme `{scheme.name}`: {text}{at_}"

/-! ## The operation -/

/-- The package of roots of the program, emitted together and admitted by the core. -/
def packageOf (scheme : SchemeEntry) (roots : List InstanceId) :
    CompileM (Except Waits CheckedPackage) := do
  match Typing.emitNamed (← get) roots with
  | .error (.waiting reason) => return .error reason
  | .error (.exhausted exhaustion) => throw (.exhausted exhaustion)
  | .error (.noCoreForm reason) =>
    throw (.defect s!"scheme `{scheme.name}`: a definition that it names has no form in the core: {reason}")
  | .error (.defect message) => throw (.defect message)
  | .ok emission =>
    match (emission.package ⟨[], [], [], [], []⟩).check with
    | .ok package => return .ok package
    | .error refusals =>
      throw (.defect s!"scheme `{scheme.name}`: the core refuses the package of its declaration ({refusals.length} refusals)")

/-- The kind of each role of the roster, by the scheme's `offline` and `ideal` lines. -/
def kindsOf (lines : Lines) (roles : Array String) : List Core.RoleKind :=
  roles.toList.map fun role =>
    if lines.offline.any (·.text == role) then .offline
    else if lines.ideal.any (·.text == role) then .service
    else .online

/-- The static natural member of a module, as a number. -/
def naturalMember (inst : InstanceId) (name : String) (place : Span) : CompileM Nat := do
  let some (.natural value) ← lookupModuleMember inst name place
    | throw (.defect s!"`{name}` is no natural member of `{renderInstance (← get) inst}`")
  return value

/-- The core type of a type of the source. -/
def coreType (type : ClosedType) : CompileM LinkedType := do
  match (Typing.toTy type).run (← get) with
  | .ok found => return found
  | .error (.waiting reason) => throw (.waiting reason)
  | .error (.exhausted exhaustion) => throw (.exhausted exhaustion)
  | .error (.noCoreForm reason) | .error (.defect reason) => throw (.defect reason)

/-- An input of the protocol that the role of a number holds alone, with whether it is marked
`private`: the first that is not marked, or else the first. -/
def aloneInput (state : Compile.State) (scheme : SchemeEntry) (roles : Array String)
    (holder : Nat) : Option (String × Bool) := do
  let key ← state.table.allocatedKey? scheme.protocol
  let declaration ← state.program.declarations[key.declaration]?
  let .protocol node := declaration.node | none
  let role ← roles[holder]?
  let alone := node.head.ports.filterMap fun
    | .port _ name _ placement isPrivate =>
      match placement.holders with
      | .role only => if only.text == role then some (name.text, isPrivate) else none
      | .roles _ several =>
        if several.size == 1 && several.all (·.text == role) then some (name.text, isPrivate)
        else none
    | .spec .. => none
  alone.find? (!·.2) <|> alone[0]?

/-- **Deploy a scheme**: write its declaration of the core and have the core resolve it.

The answer is the scheme deployed with its lines, interactive, or waiting with the reason. A
scheme that breaks a rule of the language is refused: the diagnostic is logged and the item
is abandoned. -/
def deploy (scheme : SchemeEntry) : CompileM SchemeOutcome := do
  let lines ← readLines scheme
  let place := lines.place
  if let some why ← typeNamed scheme.protocol "its protocol" place then
    return .waiting why
  let state ← get
  let some (.protocol code) := state.results.body? scheme.protocol
    | throw (.defect s!"scheme `{scheme.name}` names no typed protocol")
  let prover : Option Core.Role ← match lines.prover with
    | none => pure none
    | some role =>
      match code.roles.findIdx? (· == role.text) with
      | some index => pure (some index)
      | none => refuse "SC3" role.span s!"`{role.text}` is no role of the protocol of scheme `{scheme.name}`"
  let base : Core.Declaration :=
    { key := ⟨scheme.declaration⟩, entry := ⟨scheme.protocol⟩, kinds := kindsOf lines code.roles,
      construction := .interactive, prover, layout := none, retry := none, samples := [],
      grinds := [], commits := [], pins := [] }
  match lines.construction with
  | .authored _ =>
    return .waiting "its construction is `authored`: an authored scheme is not constructed yet"
  | .interactive _ =>
    if let some line := scheme.lines.findSome? fun
        | .layout span .. => some ("layout", span)
        | .samples span .. => some ("samples", span)
        | .retry span .. => some ("retry", span)
        | .grind span .. => some ("grind", span)
        | _ => none then
      refuse "SC5" line.2 s!"`construction interactive` admits no `{line.1}` line"
    if let some why := lines.later then return .waiting why
    let package ← match ← packageOf scheme [scheme.protocol] with
      | .ok package => pure package
      | .error why => return .waiting s!"its protocol, which waits for {why}"
    match base.resolve package.bindings.encoder package.admitted with
    | .ok none => return .interactive package base
    | .ok (some _) => throw (.defect s!"scheme `{scheme.name}`: an interactive declaration has lines")
    | .error refusal => refuseBy scheme lines code refusal
  | .derived _ path =>
    if let some why := lines.later then return .waiting why
    if !lines.offline.isEmpty then
      return .waiting "its `offline` line: an offline role is not constructed yet"
    if !lines.ideal.isEmpty then
      return .waiting "its `ideal` line: an ideal role is not constructed yet"
    let some declared := state.program.declarations[scheme.declaration]?
      | throw (.defect "a scheme without its declaration")
    let env : Env := { file := declared.file }
    -- the suite and the layout, as module instances
    let suiteText := exprText (.path path.span path)
    let .«module» suite ← evalWrittenAny env (.path path.span path)
      | refuse "SC5" path.span "the suite of `derived` is a path to a module that implements `zkc::construction::Suite`; a catalogue suite is a module of `zkc::suites`"
    unless implements (← get) suite "zkc::construction::Suite" do
      refuse "SC5" path.span "the suite of `derived` is a path to a module that implements `zkc::construction::Suite`; a catalogue suite is a module of `zkc::suites`"
    let layout ← match lines.layout with
      | some layoutPath =>
        let .«module» found ← evalWrittenAny env (.path layoutPath.span layoutPath)
          | refuse "SC5" layoutPath.span "the layout of a scheme is a path to a module that implements `zkc::layout::Layout`"
        unless implements (← get) found "zkc::layout::Layout" do
          refuse "SC5" layoutPath.span "the layout of a scheme is a path to a module that implements `zkc::layout::Layout`"
        pure found
      | none =>
        let some canonical := libraryDeclaration? state.program "zkc::layout" "canonical"
          | throw (.defect "the library has no `zkc::layout::canonical`")
        instantiate canonical #[] { description := "zkc::layout::canonical", span := place }
    -- what the scheme asks, on the package of the protocol alone: it reads no member, so a
    -- rule that the scheme breaks is refused whatever its suite is
    let first ← match ← packageOf scheme [scheme.protocol] with
      | .ok package => pure package
      | .error why => return .waiting s!"its protocol, which waits for {why}"
    let unnamed : Core.Declaration :=
      { base with construction := .derived { members := [] }, layout := some ⟨{ members := [] }, [], []⟩ }
    let asked ← match unnamed.asks first.admitted with
      | .ok (some asked) => pure asked
      | .ok none => throw (.defect s!"scheme `{scheme.name}`: a derived declaration asks nothing")
      | .error refusal =>
        let verifier : Option Core.Role :=
          (first.admitted.program.findProtocol ⟨scheme.protocol⟩).bind fun found =>
            (Core.proverAndVerifier found.1 unnamed).map (·.2)
        match refusal.check, verifier.bind (aloneInput (← get) scheme code.roles) with
        | .bound, some (name, true) =>
          return .waiting s!"its input `{name}`, which is private to the verifier: a private input of the verifier under `derived` is not constructed yet"
        | .bound, some (name, false) =>
          refuse "SC4" place s!"scheme `{scheme.name}`: `{name}` is held by the verifier alone; under `construction derived` such an input is `private`"
        | _, _ => refuseBy scheme lines code refusal
    let some (.definition _) ← lookupModuleMember suite "start" place
      | return .waiting s!"its suite `{suiteText}`, which is bound to the vocabulary: the members of a suite of the catalogue are not written in source yet"
    let some (.«module» units) ← lookupModuleMember suite "Units" place
      | throw (.defect s!"the suite `{suiteText}` has no module member `Units`")
    let some (.type suiteUnit) ← lookupModuleMember units "Unit" place
      | throw (.defect s!"the units of the suite `{suiteText}` have no type member `Unit`")
    let some (.type challenge) ← lookupModuleMember suite "Challenge" place
      | throw (.defect s!"the suite `{suiteText}` has no type member `Challenge`")
    let unitTy ← coreType suiteUnit
    let challengeTy ← coreType challenge
    let vocabulary ← getVocabulary
    let mut members : Members := {}
    -- the suite's start and absorption
    for (slot, name) in [(Core.SuiteSlot.start, "start"), (Core.SuiteSlot.absorb, "absorb")] do
      match ← member members suite name #[] place with
      | .ok (found, next) =>
        members := { next with suite := next.suite.push ⟨slot, name, found⟩ }
      | .error why => return .waiting why
    -- the leaves of the suite's units, for what is absorbed
    for (site, leaf) in asked.statementLeaves ++ asked.messageLeaves do
      let some (writer, reader, own) := leafMember? vocabulary leaf
        | let what := match site with
            | some site => s!"the message {(describeSite code site).1}"
            | none => "the statement"
          return .waiting s!"{what}, which holds a value of the type {describeType (← get) leaf}: no layout has a leaf for this type yet"
      for (slot, name) in [(Core.SuiteSlot.unitWrite, writer), (Core.SuiteSlot.unitRead, reader)] do
        match ← member members units name #[own] place with
        | .ok (found, next) =>
          members := if next.suite.any (fun named => named.slot == slot && named.instance_ == found) then next
            else { next with suite := next.suite.push ⟨slot, name, found⟩ }
        | .error why => return .waiting why
    -- the leaves of the layout, for what the proof holds
    for (site, leaf) in asked.heldLeaves do
      let some (writer, reader, own) := leafMember? vocabulary leaf
        | let what := match site with
            | some site => (describeSite code site).1
            | none => "a value"
          return .waiting s!"{what}, which the proof holds, of the type {describeType (← get) leaf}: no layout has a leaf for this type yet"
      for (slot, name) in [(Core.LayoutSlot.write, writer), (Core.LayoutSlot.read, reader)] do
        match ← member members layout name #[own] place with
        | .ok (found, next) =>
          members := if next.layout.any (fun named => named.slot == slot && named.instance_ == found) then next
            else { next with layout := next.layout.push ⟨slot, name, found⟩ }
        | .error why => return .waiting why
    -- the decoders of the coins, and the `squeeze` at the count of each draw
    let challengeUnits ← naturalMember suite "ChallengeUnits" place
    let positionUnits ← naturalMember suite "PositionUnits" place
    let challengeDraws ← naturalMember suite "ChallengeDraws" place
    let positionDraws ← naturalMember suite "PositionDraws" place
    let mut counts : Array Nat := #[]
    for (site, _, type) in asked.derived do
      let plan := Core.DrawPlan.of (V := first.bindings.vocabulary) unitTy type
      counts := counts ++ plan.unitCounts.toArray
      for decoded in plan.decoderTypes do
        let decoder : Option (InstanceId × Nat × Nat) ←
          if decoded == challengeTy then
            match ← member members suite "challenge" #[] place with
            | .ok (found, next) => members := next; pure (some (found, challengeUnits, challengeDraws))
            | .error why => return .waiting why
          else if nonzeroOf challengeTy == some decoded then
            let some function := libraryDeclaration? state.program "zkc::construction" "nonzero_challenge"
              | throw (.defect "the library has no `zkc::construction::nonzero_challenge`")
            let found ← match members.functions.find? fun (id, values, _) =>
                id == function && values.size == 1 && values.all (·.beq (.«module» suite)) with
              | some (_, _, found) => pure found
              | none =>
                let found ← instantiate function #[.«module» suite]
                  { description := s!"zkc::construction::nonzero_challenge<{suiteText}>", span := place }
                if let some why ← typeNamed found "`zkc::construction::nonzero_challenge`" place then
                  return .waiting why
                members := { members with functions := members.functions.push (function, #[.«module» suite], found) }
                pure found
            pure (some (found, challengeUnits, challengeDraws))
          else
            match decoded with
            | .fin bound =>
              match ← member members suite "position" #[.natural bound] place with
              | .ok (found, next) => members := next; pure (some (found, positionUnits, positionDraws))
              | .error why => return .waiting why
            | _ => pure none
        let some (found, count, bound) := decoder
          | refuse "SC5" place
              s!"scheme `{scheme.name}`: {(describeSite code site).1} draws a value of the type {describeType (← get) decoded}; the suite `{suiteText}` decodes its challenge field `{renderType (← get) challenge}`, `nonzero` of it, `bool`, `index<n>`, and tuples and sized collections of them. Draw units and apply a function"
        counts := counts.push count
        unless members.suite.any (fun named => named.slot == Core.SuiteSlot.decode && named.instance_ == found) do
          members := { members with
            suite := members.suite.push ⟨Core.SuiteSlot.decode, "decoder", found⟩,
            bounds := members.bounds.push (found, bound) }
    for count in counts do
      match ← member members suite "squeeze" #[.natural count] place with
      | .ok (found, next) =>
        members := if next.suite.any (fun named => named.slot == Core.SuiteSlot.squeeze && named.instance_ == found) then next
          else { next with suite := next.suite.push ⟨Core.SuiteSlot.squeeze, "squeeze", found⟩ }
      | .error why => return .waiting why
    -- the package of the protocol with the members, and the declaration over it
    let named := (members.suite ++ members.layout).map (·.instance_)
    let roots := named.toList.eraseDups ++ [scheme.protocol]
    let package ← match ← packageOf scheme roots with
      | .ok package => pure package
      | .error why => return .waiting why
    let reference (list : Array Named) : Core.ModuleRef :=
      { members := list.toList.map fun named => (named.slot, ⟨named.instance_⟩) }
    let declaration : Core.Declaration :=
      { base with
        construction := .derived (reference members.suite) none
          (members.bounds.toList.map fun (found, bound) => (⟨found⟩, bound)),
        layout := some ⟨reference members.layout, [], []⟩ }
    match resolved : declaration.resolve package.bindings.encoder package.admitted with
    | .ok (some resolvedLines) => return .deployed package declaration resolvedLines resolved
    | .ok none => throw (.defect s!"scheme `{scheme.name}`: a derived declaration has no lines")
    | .error refusal => refuseBy scheme lines code refusal
where
  /-- The type of the elements of a field that are not zero, where the type is a field's. -/
  nonzeroOf : LinkedType → Option LinkedType
    | .nominal (.inl (.field field)) => some (.nominal (.inl (.nonzero field)))
    | _ => none

/-- **The report of a scheme**: what `deploy` answers, with an abandoned item as a refusal
and a wait of something that it read as a wait of the scheme. A defect of the frontend is
logged as one. -/
def report (scheme : SchemeEntry) : CompileM SchemeReport := do
  let outcome ← tryCatchThe Interrupt (deploy scheme) fun interrupt =>
    match interrupt with
    | .abandoned | .skipped => pure .refused
    | .waiting reason => pure (.waiting reason)
    | .exhausted exhaustion => pure (.exhausted exhaustion)
    | .defect message => do
      logError "defect" scheme.span (.ofText s!"a defect of the frontend: {message}")
        (origin := .emission)
      pure (.defect message)
    | .staticIndex name => do
      let message := s!"the index `{name}` in a static position, outside its loop"
      logError "defect" scheme.span (.ofText s!"a defect of the frontend: {message}")
        (origin := .emission)
      pure (.defect message)
  return { scheme := scheme.declaration, name := scheme.name, outcome }

/-- **The phase of schemes**: every scheme of the program deployed, reported in the order of
the schemes. -/
def reportSchemes : CompileM Unit := do
  let mut reports := #[]
  for scheme in (← get).results.schemes do
    reports := reports.push (← report scheme)
  modifyResults fun results => { results with schemeReports := reports }

end Zkc.Frontend.Scheme
