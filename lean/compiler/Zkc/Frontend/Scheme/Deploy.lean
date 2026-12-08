module

public import Zkc.Frontend.Driver.Bodies
public import Zkc.Frontend.Driver.ModuleUses
public import Zkc.Frontend.Emit.Root
public import Zkc.Frontend.Static.Members
public import Zkc.Frontend.Static.Infer
public import Zkc.Frontend.Semantics.StandardTypes

public section
set_option autoImplicit false

/-!
# A scheme of the source, deployed as a declaration of the core

A `scheme` names a protocol and, in its lines, the modules that deploy it: a suite, a layout,
the commitment scheme of each kind of oracle.
The core deploys a scheme from a declaration (`Core.Declaration`), which names, for each
member of those modules that a line applies, a definition of the admitted program. This is
where the frontend writes that declaration.

The rules of the language that a scheme can break are checked here, on the source's own terms,
before the core is asked anything: which role proves and which verifies (SC3), from the flows
of the protocol; the inputs that the verifier holds alone (SC4); the lines that a construction
admits, the roles that `offline` and `ideal` name, the suite and the layout as modules of
their interfaces, the draws that the suite decodes, and the commitment scheme of each kind of
oracle that the closed protocol sends or takes: one `commit` line a kind, a module that
realizes the kind, the keys written exactly where the module has them (SC5). A refusal of the core after
these is a defect of the frontend, and is reported as one: no table gives a check of the core
a rule of the language.

It then asks the core what the scheme asks of its modules (`Core.Declaration.asks`, on the
admitted package of the protocol alone): which leaf types are absorbed and written, which
coins are derived. For each it makes the instance of the member of the source that serves it,
by one table: a natural below a bound, an element of a prime field, one that is not zero and
a group element have a leaf; the suite's challenge field, `nonzero` of it and an index below a
bound have a decoder; a draw's units are a `squeeze` at their count. It emits those instances
with the protocol, has the core admit the package, and asks for the resolution of the
declaration. Nothing of the scheme's schedule is decided here: the core's resolution is the
judge.

A kind of oracle under a commitment scheme has the scheme's types in the stored program: its
token is the digest, what the committer keeps is the scheme's state, and the proof of a block of
`n` rows is the scheme's `Proof<n>`. The numbers `n` are read from the core: the protocol is
emitted once under no commitment scheme, and the core says which requests it has, an opening
with its number of rows among them. It is then emitted with the types, and the line of the core
names the members `commit`, `opening<n>` and `check<n>` that the requests are at, made as the
suite's and the layout's are. A scheme of roles that run as they are waits where it writes a
`commit` line, and so does one whose commitment scheme has a key or hides.

A scheme *waits* where a line, its suite, a guard or a type that it writes belongs to a part
that is not built: it logs nothing, and its report holds the reason. The rules above are
checked before a wait is answered, so a scheme that breaks one is refused whatever it waits
for, with two limits. The rule on draws reads the suite's unit, which a suite bound to the
vocabulary does not have written: under such a suite the scheme waits and the rule is not
checked. And the rules of a line that the deployment does not construct (`pin`, `carry`,
`recover`, `samples`, `retry`, the flows of an offline role) are that line's: they are not
checked while the line waits. So is the rule on the site of a key of a `commit` line (a send of
an offline role, of the key's type): a commitment scheme with a key is not constructed.
-/

namespace Zkc.Frontend.Scheme

open Syntax Static
open Zkc.Vocabulary.Project (LinkedType)

/-- A `commit` line as written: its place, the pattern of the kinds that it covers, the path of
their commitment scheme, and the keys that it writes. -/
structure CommitLine where
  span : Span
  subject : Expr
  scheme : Path
  keys : Array Syntax.Key := #[]
  deriving Inhabited

/-- The lines of a scheme, read: its construction, the prover and the layout where they are
written, the roles that are offline and ideal, its `commit` lines, and the first line of a part
that is not built, as the reason the scheme waits. -/
structure WrittenLines where
  construction : Syntax.Construction
  place : Span
  prover : Option Name := none
  layout : Option Path := none
  offline : Array Name := #[]
  ideal : Array Name := #[]
  commits : Array CommitLine := #[]
  later : Option String := none

/-- Read the lines of a scheme. A scheme has one `construction` line (SC5), which the
instantiation of the scheme has checked. -/
def readLines (scheme : SchemeEntry) : CompileM WrittenLines := do
  let some (place, construction) := scheme.lines.findSome? fun
      | .construction span construction => some (span, construction)
      | _ => none
    | throw .abandoned
  let mut lines : WrittenLines := { construction, place }
  let later (lines : WrittenLines) (reason : String) : WrittenLines :=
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
    | .commit span subject path keys =>
      lines := { lines with commits := lines.commits.push ⟨span, subject, path, keys.getD #[]⟩ }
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
  | .sealed _ representation => s!"a sealed {describeType state representation}"

/-- How the source writes a leaf type of the core: by a member of the layout at a value of its
own static parameter, or by a function of the library over the layout and a type. -/
inductive Leaf where
  | ofLayout (writer reader : String) (own : StaticValue)
  | ofLibrary (writer reader : String) (type : ClosedType)

/-- **The leaf that writes a leaf type of the core**: a natural below a bound, an element of
a prime field and a group element are members of the interface `zkc::layout::Layout`; an
element of a prime field that is not zero is written as the element (TY14), by two functions
of `zkc::layout` over any layout. None for any other type: no layout has a leaf for it. -/
def leafOf? (vocabulary : Vocabulary) : LinkedType → Option Leaf
  | .fin bound => some (.ofLayout "write_natural" "read_natural" (.natural bound))
  | .nominal (.inl key) => do
    match ← StandardNames.closed? (.nominal key) with
    | .nonzero field =>
      if hasSort vocabulary field "PrimeField" then
        some (.ofLibrary "write_nonzero" "read_nonzero" field)
      else none
    | type =>
      if hasSort vocabulary type "PrimeField" then
        some (.ofLayout "write_field" "read_field" (.type type))
      else if hasSort vocabulary type "Group" then
        some (.ofLayout "write_group" "read_group" (.type type))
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
layout, those of the commitment schemes, and the bound on the draws of each decoder. A member is made once: a second request
for the same member of the same module at the same values finds the first. -/
structure Members where
  made : Array ((InstanceId × String × Array StaticValue) × InstanceId) := #[]
  functions : Array (DeclarationId × Array StaticValue × InstanceId) := #[]
  suite : Array Named := #[]
  layout : Array Named := #[]
  /-- The members of the commitment scheme of each kind, by the kind. -/
  commits : Array (InstanceId × Named) := #[]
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

/-- The instance of a function of the library at static arguments, typed. A second request for
the same function at the same arguments finds the first. -/
def function (members : Members) (module name : String) (arguments : Array StaticValue)
    (place : Span) : CompileM (Except Waits (InstanceId × Members)) := do
  let state ← get
  let some declaration := libraryDeclaration? state.program module name
    | throw (.defect s!"the library has no `{module}::{name}`")
  if let some (_, _, found) := members.functions.find? fun (id, values, _) =>
      id == declaration && values.size == arguments.size &&
        (values.zip arguments).all fun (a, b) => a.beq b then
    return .ok (found, members)
  let title :=
    s!"`{module}::{name}<{", ".intercalate (arguments.map (renderValue state)).toList}>`"
  let found ← instantiate declaration arguments { description := title, span := place }
  if let some why ← typeNamed found title place then return .error why
  return .ok (found,
    { members with functions := members.functions.push (declaration, arguments, found) })

/-- The writer and the reader of a leaf, as instances, over a layout module. -/
def leaf (members : Members) (layout : InstanceId) (how : Leaf) (place : Span) :
    CompileM (Except Waits ((InstanceId × InstanceId) × Members)) := do
  match how with
  | .ofLayout writer reader own =>
    match ← member members layout writer #[own] place with
    | .error why => return .error why
    | .ok (written, next) =>
      match ← member next layout reader #[own] place with
      | .error why => return .error why
      | .ok (read, last) => return .ok ((written, read), last)
  | .ofLibrary writer reader type =>
    let arguments := #[StaticValue.«module» layout, .type type]
    match ← function members "zkc::layout" writer arguments place with
    | .error why => return .error why
    | .ok (written, next) =>
      match ← function next "zkc::layout" reader arguments place with
      | .error why => return .error why
      | .ok (read, last) => return .ok ((written, read), last)

/-! ## Who proves and who verifies (SC3) -/

/-- A send or a draw of a protocol, by roles of the scheme's protocol: who sends or draws, to
whom, and how the source names the event. -/
structure Flow where
  role : Nat
  others : Array Nat
  text : String
  /-- The type of a drawn value. -/
  drawn : Option ClosedType := none

/-- **The sends and the draws of a protocol instance**, through its applications, each role
mapped through the role maps to a role of the scheme's protocol (SC3, step 1). -/
partial def flowsOf (state : Compile.State) (inst : InstanceId) (rename : Nat → Nat) :
    Array Flow × Array Flow := Id.run do
  let some (.protocol code) := state.results.body? inst | return (#[], #[])
  let name (site : Nat) : String :=
    match code.sites[site]? with
    | some entry => s!"{(entry.name.map (s!"`{·}`")).getD "a value"} (line {entry.place.start.line})"
    | none => "a value"
  let mut sends := #[]
  let mut draws := #[]
  for flow in code.flows do
    match flow with
    | .exchange sender receiver _ site | .oracle sender receiver _ site =>
      sends := sends.push { role := rename sender, others := #[rename receiver], text := name site }
    | .draw owner receivers law site =>
      draws := draws.push
        { role := rename owner, others := receivers.map rename, text := name site,
          drawn := (state.results.rows[law]?).bind (·.outputs[0]?) }
    | .apply callee roleMap =>
      let (inner, innerDraws) := flowsOf state callee fun role => rename (roleMap[role]?.getD role)
      sends := sends ++ inner
      draws := draws ++ innerDraws
  return (sends, draws)

/-- **The oracles that a protocol instance sends**, through its applications: the kind of each,
and how the source names the send (SC5). -/
partial def sentOracles (state : Compile.State) (inst : InstanceId) : Array (InstanceId × String) :=
  Id.run do
    let some (.protocol code) := state.results.body? inst | return #[]
    let mut found := #[]
    for flow in code.flows do
      match flow with
      | .oracle _ _ kind site =>
        let text := match code.sites[site]? with
          | some entry =>
            (entry.name.map (s!"`sites.{·}`")).getD s!"a send (line {entry.place.start.line})"
          | none => "a send"
        found := found.push (kind, text)
      | .apply callee _ => found := found ++ sentOracles state callee
      | _ => pure ()
    return found

/-- The kinds of the handles and of the claims in a type. -/
partial def kindsIn : ClosedType → Array InstanceId
  | .nominal "oracle.handle" #[.«module» kind] | .nominal "oracle.claim" #[.«module» kind] => #[kind]
  | .seq element _ => kindsIn element
  | .tuple components _ => components.flatMap kindsIn
  | _ => #[]

/-- The steps of a written reference that names a declaration, with the static arguments
written on them and the values that its place fixes. -/
def declarationSteps (env : Env) (reference : Lowered.Reference) :
    CompileM (Option (Array (DeclarationId × Option (Array Lowered.StaticArgument)) ×
      StaticEnvironment)) := do
  match ← evalReference env reference with
  | .declarations steps scopes => return some (steps, scopes)
  | _ => return none

/-- **Whether the pattern of a `commit` line covers a kind**: the pattern names the kind's
module, and each argument that it writes is the kind's; `_` stands for any argument. -/
def CommitLine.covers (line : CommitLine) (env : Env) (kind : InstanceId) : CompileM Bool := do
  let refusal := "the subject of a `commit` line is a primitive kind, with `_` for any of its arguments"
  let .reference reference ← lowerWritten (Names.Written.expr env.file line.subject)
    | refuse "SC5" line.span refusal
  let some (steps, scopes) ← declarationSteps env reference | refuse "SC5" line.span refusal
  let some (id, _) := steps.back? | refuse "SC5" line.span refusal
  let state ← get
  let some key := state.table.allocatedKey? kind | throw (.defect "a kind of oracle without its key")
  unless key.declaration == id do return false
  let written ← assignArguments env steps scopes line.span
  let parameters := deployedParameters state.program (← declaration id)
  return (parameters.zip key.arguments).all fun ((parameter, _), value) =>
    match written[parameter]? with
    | some asked => asked.beq value
    | none => true

/-- **The commitment scheme of a `commit` line at a kind**: the module that the line names, its
static arguments that the line does not write found by matching the `Commitment<K′>` of its
header against the kind (SP6). Refused where they are not determined, and where the module
does not realize the kind. -/
def CommitLine.moduleAt (line : CommitLine) (env : Env) (kind : InstanceId) :
    CompileM InstanceId := do
  let state ← get
  let program := state.program
  let place := line.scheme.span
  let text := exprText (.path place line.scheme)
  let refusal := "the scheme of a `commit` line is a path to a module that implements `zkc::commitment::Commitment`"
  let some reference ← lowerWritten (Names.Written.pathReference env.file line.scheme)
    | throw .abandoned
  let some (steps, scopes) ← declarationSteps env reference | refuse "SC5" place refusal
  let some (index, _) := steps.back? | refuse "SC5" place refusal
  let candidate ← declaration index
  let some interface := libraryDeclaration? program "zkc::commitment" "Commitment"
    | throw (.defect "the library has no `zkc::commitment::Commitment`")
  let some bound := Names.implementing? candidate | refuse "SC5" place refusal
  let candidateEnv : Env := { file := candidate.file }
  let some (_, header) := (← boundInterfaces candidateEnv bound).find? (·.1 == interface)
    | refuse "SC5" place refusal
  -- the arguments that the line writes are fixed; the others are found from the kind
  let assigned ← assignArguments env steps scopes place
  let mut problem ← Infer.startProblem index assigned
  let some resolution := state.resolutions.find? candidate.file header | throw .abandoned
  let some last := resolution.segments.back? | throw .abandoned
  let written ← Infer.writtenTerms #[(interface, last.staticArgs)] (fun _ => false)
  let parameters := deployedParameters program (← declaration interface)
  for ((parameter, _), value) in parameters.zip #[StaticValue.«module» kind] do
    if let some (_, term) := written.find? (·.1 == parameter) then
      problem ← Infer.matchTerm problem (.context candidate.file []) term value
  problem ← Infer.retry problem
  let realizes := s!"`{text}` does not realize `{renderInstance state kind}`"
  if let some unknown := problem.remaining[0]? then
    let name := ((program.scopes[unknown.scope]?).bind (·.parameters[unknown.index]?)).map (·.name.text)
    refuse "SC5" place
      s!"{realizes}: its argument `{name.getD "?"}` is not determined by `{exprText (.path header.span header)}`"
  unless problem.conflicts.isEmpty do refuse "SC5" place realizes
  let values ← requiredArguments index problem.known place
  let found ← instantiate index values { description := s!"`{text}`", span := place }
  let some (.«module» interfaces _) := (← get).table.content? found
    | throw (.defect s!"`{text}` at a kind is no module")
  unless interfaces.applications.any
      (fun (id, arguments) => id == interface && arguments == #[StaticValue.«module» kind]) do
    refuse "SC5" place realizes
  return found

/-- **The commitment scheme of each primitive kind that the closed protocol sends or takes at a
port** (SC5), under a construction with a proof: the one `commit` line whose pattern covers the
kind, with the line's module at the kind. A kind that no line covers is refused, and so is one
that two lines cover. An interactive scheme runs its roles as they are, and its oracles are the
world's. -/
def commitmentsOf (scheme : SchemeEntry) (env : Env) (lines : WrittenLines) (place : Span) :
    CompileM (Array (InstanceId × InstanceId × CommitLine)) := do
  let state ← get
  let primitive (kind : InstanceId) : Bool := !implements state kind "zkc::oracle::Derived"
  let mut asked : Array (InstanceId × String) := #[]
  for (kind, sent) in sentOracles state scheme.protocol do
    if primitive kind then asked := asked.push (kind, s!"sent at {sent}")
  if let some (.protocol ports _) := state.results.content? scheme.protocol then
    for (name, type) in ports do
      for kind in (type.map kindsIn).getD #[] do
        if primitive kind then asked := asked.push (kind, s!"taken at the port `{name}`")
  let mut found : Array (InstanceId × InstanceId × CommitLine) := #[]
  for (kind, how) in asked do
    if found.any (·.1 == kind) then continue
    let covering ← lines.commits.filterM (·.covers env kind)
    match covering with
    | #[] =>
      refuse "SC5" place
        s!"scheme `{scheme.name}`: no `commit` line matches `{renderInstance state kind}` {how}"
    | #[line] => found := found.push (kind, ← line.moduleAt env kind, line)
    | _ =>
      refuse "SC5" (covering[1]?.map (·.span)).get!
        s!"scheme `{scheme.name}`: two `commit` lines match `{renderInstance state kind}`; a kind has one commitment scheme"
  return found

/-- **The prover and the verifier of a scheme with a proof** (SC3, step 3), by their places
in the roster: exactly two roles are online; at most one online role sends to the other, at
most one draws to the other, and not the same; the prover is the one that sends, or the one
that does not draw; where none sends and none draws the scheme writes `prover P`; and a
written `prover P` names the computed role. -/
def proverAndVerifier (scheme : SchemeEntry) (lines : WrittenLines) (code : Typing.ProtocolCode)
    (construction : String) (online : Array Nat) (written : Option Nat)
    (flows : Array Flow × Array Flow) :
    CompileM (Nat × Nat) := do
  let role (index : Nat) : String := code.roles[index]?.getD "?"
  let #[first, second] := online
    | refuse "SC3" lines.place
        s!"scheme `{scheme.name}`: under `{construction}` exactly two roles are online; {", ".intercalate (online.map role).toList} are online"
  let between (flow : Flow) : Bool :=
    online.contains flow.role && flow.others.any fun other => other != flow.role && online.contains other
  let sends := flows.1.filter between
  let draws := flows.2.filter between
  let other (index : Nat) : Nat := if index == first then second else first
  if let some send := sends[0]? then
    if let some second := sends.find? (·.role != send.role) then
      refuse "SC3" lines.place
        s!"scheme `{scheme.name}`: under `{construction}` only the prover sends: {role send.role} sends {send.text} and {role second.role} sends {second.text}"
  if let some draw := draws[0]? then
    if let some second := draws.find? (·.role != draw.role) then
      refuse "SC3" lines.place
        s!"scheme `{scheme.name}`: under `{construction}` only the verifier draws: {role draw.role} draws {draw.text} and {role second.role} draws {second.text}"
  let computed : Option (Nat × String) ← match sends[0]?, draws[0]? with
    | some send, some draw =>
      if send.role == draw.role then
        refuse "SC3" lines.place
          s!"scheme `{scheme.name}`: {role send.role} sends {send.text} and draws {draw.text}: the role that sends is the prover and the role that draws is the verifier, and under `{construction}` they differ"
      pure (some (send.role, s!"{role send.role} sends to the other online role"))
    | some send, none => pure (some (send.role, s!"{role send.role} sends to the other online role"))
    | none, some draw => pure (some (other draw.role, s!"{role draw.role} draws"))
    | none, none => pure none
  match computed, written with
  | some (prover, why), some named =>
    unless named == prover do
      refuse "SC3" lines.place
        s!"scheme `{scheme.name}`: `prover {role named}` contradicts the protocol: {why}, so the prover is {role prover}"
    return (prover, other prover)
  | some (prover, _), none => return (prover, other prover)
  | none, some named =>
    unless online.contains named do
      refuse "SC3" lines.place s!"scheme `{scheme.name}`: `prover {role named}` names a role that is not online"
    return (named, other named)
  | none, none =>
    refuse "SC3" lines.place
      s!"scheme `{scheme.name}`: cannot tell the prover from the verifier of `{code.name}`: no online role sends to the other and none draws; write `prover P`"

/-! ## What the core's refusal says -/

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

/-- **A refusal of the core is a defect of the frontend**: the rules of the language that a
source can break are checked before the core is asked, so the core refuses only a declaration
that the frontend wrote wrongly. -/
def defectBy {α : Type} (scheme : SchemeEntry) (code : Typing.ProtocolCode)
    (refusal : Core.Resolution.Refusal) : CompileM α :=
  let at_ := match refusal.site with
    | some site => s!", at {(describeSite code site).1}"
    | none => ""
  throw (.defect s!"scheme `{scheme.name}`: the core refuses its declaration by the check `{reprStr refusal.check}`{at_}, and no rule of the language refused the scheme first")

mutual
  /-- Whether a region of the core has a guard with the reason `abort`. -/
  partial def regionAborts {Op Who : Type} : Core.Region Op Who → Bool
    | .mk _ body _ => body.any instructionAborts
  partial def instructionAborts {Op Who : Type} : Core.Instruction Op Who → Bool
    | .op .. => false
    | .guard _ _ _ why => why == .abort
    | .choose _ _ _ _ onTrue onFalse => regionAborts onTrue || regionAborts onFalse
    | .cases _ _ _ _ arms => arms.any regionAborts
    | .loop _ _ _ _ _ body => regionAborts body
    | .block _ _ _ body => regionAborts body
    | .attempt _ _ _ body => regionAborts body
end

/-- Whether a definition of a package has a guard with the reason `abort`. -/
def packageAborts (package : CheckedPackage) : Bool :=
  package.named.definitions.any fun
    | .fn _ _ _ _ _ body _ => regionAborts body
    | .protocol _ _ _ _ body => regionAborts body

/-! ## The operation -/

/-- The package of roots of the program, emitted together and admitted by the core, under the
commitment of each kind of oracle that the scheme's lines give. -/
def packageOf (scheme : SchemeEntry) (roots : List InstanceId)
    (commitments : Std.HashMap InstanceId Typing.KindCommitment := {}) :
    CompileM (Except Waits CheckedPackage) := do
  match Typing.emitNamed (← get) roots commitments with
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
def kindsOf (lines : WrittenLines) (roles : Array String) : List Core.RoleKind :=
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
  match (Typing.toTy type).run { toState := ← get } with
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

/-- A path of a scheme's line as a module instance that implements an interface of the
library (SC5). -/
def moduleOf (env : Env) (path : Path) (interface refusal : String) : CompileM InstanceId := do
  let .«module» found ← evalWrittenAny env (.path path.span path) | refuse "SC5" path.span refusal
  unless implements (← get) found interface do refuse "SC5" path.span refusal
  return found

/-- The commitment scheme of a kind of oracle under a scheme: the kind, the module of its line
at the kind, the kind's `answer`, and the types of the digest and of what the committer keeps. -/
structure KindScheme where
  kind : InstanceId
  module : InstanceId
  answer : InstanceId
  digest : LinkedType
  kept : LinkedType

/-- **The commitment scheme of each kind of the closed protocol, with the types of its digest
and of what the committer keeps** (SC5). A key is written exactly where the scheme has one: a
scheme whose key's type is not `()` and whose line does not write the key is refused, and so is
a line that writes a key of a scheme that has none. The scheme waits where a commitment
scheme waits, has a key, or hides: none of these is constructed. -/
def kindSchemes (scheme : SchemeEntry) (env : Env) (lines : WrittenLines) (place : Span) :
    CompileM (Except Waits (Array (InstanceId × InstanceId × LinkedType × LinkedType))) :=
  recoverWith (waits := true) (fallback := fun
    | .waiting why =>
      pure (Except.error s!"its `commit` line, whose commitment scheme waits for {why}")
    | interrupt => throw interrupt) do
  let found ← commitmentsOf scheme env lines place
  let mut result := #[]
  let mut later : Option Waits := none
  for (kind, module, line) in found do
    let typeOf (name : String) : CompileM (ClosedType × LinkedType) := do
      let some (.type type) ← lookupModuleMember module name place
        | throw (.defect s!"a commitment scheme without its type member `{name}`")
      return (type, ← coreType type)
    let text := renderInstance (← get) module
    for (name, which, word, article) in [("ProverKey", KeyKind.proverKey, "prover_key", "a prover"),
        ("VerifierKey", KeyKind.verifierKey, "verifier_key", "a verifier")] do
      let (type, core) ← typeOf name
      let written := line.keys.find? (·.kind == which)
      match core == Typing.unitTy, written with
      | true, some key =>
        refuse "SC5" key.span
          s!"`{text}` has no key of {article}: its `{name}` is `()`, and the line writes no `{word}`"
      | false, none =>
        refuse "SC5" line.span
          s!"`{text}` has {article} key of type `{renderType (← get) type}`: write `{word} = sites.x`, a pinned send of an offline role"
      | false, some _ =>
        later := later <|> some "its `commit` line with a key: a commitment scheme with a key is not constructed yet"
      | true, none => pure ()
    unless (← typeOf "Blinding").2 == Typing.unitTy do
      later := later <|> some s!"its commitment scheme `{text}`, which hides: a blinding is not constructed yet"
    result := result.push (kind, module, (← typeOf "Digest").2, (← typeOf "State").2)
  if let some why := later then return .error why
  return .ok result

/-- A member of the commitment scheme of a line, typed. A wait of the member, in its typing or
in forming its instance, is the line's. -/
def commitMember (members : Members) (module : InstanceId) (name : String)
    (own : Array StaticValue) (place : Span) : CompileM (Except Waits (InstanceId × Members)) := do
  let waits (why : Waits) : Waits := s!"its `commit` line, whose commitment scheme waits for {why}"
  let found ← recoverWith (waits := true) (member members module name own place) fun
    | .waiting why => pure (Except.error why)
    | interrupt => throw interrupt
  return found.mapError waits

/-- **Deploy a scheme**: write its declaration of the core and have the core resolve it.

The answer is the scheme deployed with its lines, interactive, or waiting with the reason. A
scheme that breaks a rule of the language is refused: the diagnostic is logged and the item
is abandoned. The rules are checked first, each on the source's own terms; the waits are
answered after them; the core is asked last. -/
def deploy (scheme : SchemeEntry) : CompileM SchemeOutcome := do
  let lines ← readLines scheme
  let place := lines.place
  if let some why ← typeNamed scheme.protocol "its protocol" place then
    return .waiting why
  let state ← get
  let some (.protocol code) := state.results.body? scheme.protocol
    | throw (.defect s!"scheme `{scheme.name}` names no typed protocol")
  let some declared := state.program.declarations[scheme.declaration]?
    | throw (.defect "a scheme without its declaration")
  let env : Env := { file := declared.file }
  -- the roles that the lines name are roles of the roster, each named once (SC3, SC5)
  let written : Option Nat ← match lines.prover with
    | none => pure none
    | some role =>
      match code.roles.findIdx? (· == role.text) with
      | some index => pure (some index)
      | none => refuse "SC3" role.span s!"`{role.text}` is no role of the protocol of scheme `{scheme.name}`"
  let mut seen : Array String := #[]
  for (line, role) in lines.offline.map (("offline", ·)) ++ lines.ideal.map (("ideal", ·)) do
    unless code.roles.contains role.text do
      refuse "SC5" role.span s!"`{line} {role.text}`: `{role.text}` is no role of the protocol of scheme `{scheme.name}`"
    if seen.contains role.text then
      refuse "SC5" role.span s!"`{line} {role.text}`: the role is named twice in the `offline` and `ideal` lines of scheme `{scheme.name}`"
    seen := seen.push role.text
  let kinds := kindsOf lines code.roles
  let online := (Array.range code.roles.size).filter fun index => kinds[index]? == some .online
  -- the lines that the construction admits, and its suite and layout as modules (SC5)
  let admitsNo (construction : String) (refused : List String) : CompileM Unit := do
    if let some (line, span) := scheme.lines.findSome? fun
        | .layout span .. => some ("layout", span)
        | .samples span .. => some ("samples", span)
        | .retry span .. => some ("retry", span)
        | .grind span .. => some ("grind", span)
        | _ => none then
      if refused.contains line then
        refuse "SC5" span s!"`construction {construction}` admits no `{line}` line"
  let suite : Option (InstanceId × String) ← match lines.construction with
    | .interactive _ => admitsNo "interactive" ["layout", "samples", "retry", "grind"]; pure none
    | .authored _ => admitsNo "authored" ["samples", "grind"]; pure none
    | .derived _ path =>
      let found ← moduleOf env path "zkc::construction::Suite"
        "the suite of `derived` is a path to a module that implements `zkc::construction::Suite`; a catalogue suite is a module of `zkc::suites`"
      pure (some (found, exprText (.path path.span path)))
  let layout : Option InstanceId ← match lines.construction, lines.layout with
    | .interactive _, _ => pure none
    | _, some path =>
      some <$> moduleOf env path "zkc::layout::Layout"
        "the layout of a scheme is a path to a module that implements `zkc::layout::Layout`"
    | _, none =>
      let some canonical := libraryDeclaration? state.program "zkc::layout" "canonical"
        | throw (.defect "the library has no `zkc::layout::canonical`")
      some <$> instantiate canonical #[] { description := "zkc::layout::canonical", span := place }
  let base : Core.Declaration :=
    { key := ⟨scheme.declaration⟩, entry := ⟨scheme.protocol⟩, kinds,
      construction := .interactive, prover := written, layout := none, retry := none,
      samples := [], grinds := [], commits := [], pins := [] }
  -- a guard with the reason `abort` belongs to an attempt, which is not constructed
  let abortWaits := "a guard with the reason `abort`: attempts are not constructed yet"
  let (suite, suiteText) ← match suite with
    | none =>
      match lines.construction with
      | .interactive _ =>
        -- an interactive scheme runs two online roles or more, and its prover is online (SC3)
        unless online.size ≥ 2 do
          refuse "SC3" place
            s!"scheme `{scheme.name}`: `construction interactive` runs two online roles or more; {if online.isEmpty then "none is" else s!"{", ".intercalate (online.map (code.roles[·]?.getD "?")).toList} alone is"} online"
        if let some named := written then
          unless online.contains named do
            refuse "SC3" place s!"scheme `{scheme.name}`: `prover {code.roles[named]?.getD "?"}` names a role that is not online"
        if let some why := lines.later then return .waiting why
        unless lines.commits.isEmpty do
          return .waiting "its `commit` line under `construction interactive`: roles that run as they are over a commitment scheme are not constructed yet"
        let package ← match ← packageOf scheme [scheme.protocol] with
          | .ok package => pure package
          | .error why => return .waiting s!"its protocol, which waits for {why}"
        if packageAborts package then return .waiting abortWaits
        match base.resolve package.bindings.encoder package.admitted with
        | .ok none => return .interactive package base
        | .ok (some _) => throw (.defect s!"scheme `{scheme.name}`: an interactive declaration has lines")
        | .error refusal => defectBy scheme code refusal
      | _ =>
        -- the prover and the verifier of an authored scheme are computed as a derived one's
        -- (SC3), and an input of its verifier alone is marked `private` (SC4)
        let (_, verifier) ← proverAndVerifier scheme lines code "authored" online written
          (flowsOf state scheme.protocol id)
        if let some (name, false) := aloneInput state scheme code.roles verifier then
          refuse "SC4" place s!"scheme `{scheme.name}`: `{name}` is held by {code.roles[verifier]?.getD "the verifier"} alone; under `construction authored` such an input is `private`"
        match ← kindSchemes scheme env lines place with
        | .error why => return .waiting why
        | .ok _ =>
          return .waiting "its construction is `authored`: an authored scheme is not constructed yet"
    | some found => pure found
  let some layout := layout | throw (.defect "a derived scheme without a layout")
  -- who proves and who verifies, from the flows (SC3); the verifier's own inputs (SC4)
  let (prover, verifier) ← proverAndVerifier scheme lines code "derived" online written
    (flowsOf state scheme.protocol id)
  let alone := aloneInput state scheme code.roles verifier
  if let some (name, false) := alone then
    refuse "SC4" place s!"scheme `{scheme.name}`: `{name}` is held by {code.roles[verifier]?.getD "the verifier"} alone; under `construction derived` such an input is `private`"
  -- a kind of oracle that the protocol sends or takes has one `commit` line, and its scheme's
  -- keys are written exactly where it has them (SC5)
  let schemes ← kindSchemes scheme env lines place
  -- the units of the suite and of the layout are no linear types (SC5)
  let unitOf (inst : InstanceId) (what : String) : CompileM (Option LinkedType) := do
    let some (.type unit) ← lookupModuleMember inst "Unit" place | return none
    let found ← coreType unit
    if Core.Ty.isLinear (Zkc.Vocabulary.Project.Bindings.vocabulary {}) found then
      refuse "SC5" place s!"scheme `{scheme.name}`: the unit of {what} is a linear type"
    return some found
  let _ ← unitOf layout "its layout"
  -- every draw between the two roles is of a law that the suite decodes from its units (SC5).
  -- The rule reads the suite's unit and its challenge field; a suite bound to the vocabulary
  -- has no unit written, and its scheme waits for it below
  let inSource := (← lookupModuleMember suite "start" place) matches some (.definition _)
  let decoders : Option (InstanceId × LinkedType × ClosedType × LinkedType) ←
    if inSource then
      let some (.«module» units) ← lookupModuleMember suite "Units" place
        | throw (.defect s!"the suite `{suiteText}` has no module member `Units`")
      let some unitTy ← unitOf units s!"its suite `{suiteText}`"
        | throw (.defect s!"the units of the suite `{suiteText}` have no type member `Unit`")
      let some (.type challenge) ← lookupModuleMember suite "Challenge" place
        | throw (.defect s!"the suite `{suiteText}` has no type member `Challenge`")
      let challengeTy ← coreType challenge
      for draw in (flowsOf state scheme.protocol id).2 do
        unless draw.role == verifier && draw.others.contains prover do continue
        let some drawn := draw.drawn | throw (.defect s!"the draw {draw.text} has no type")
        let plan := Core.DrawPlan.of (V := Zkc.Vocabulary.Project.Bindings.vocabulary {}) unitTy
          (← coreType drawn)
        for decoded in plan.decoderTypes do
          let decodes := decoded == challengeTy || nonzeroOf challengeTy == some decoded ||
            positionBound? decoded != none
          unless decodes do
            refuse "SC5" place
              s!"scheme `{scheme.name}`: {draw.text} draws a value of the type {describeType (← get) decoded}; the suite `{suiteText}` decodes its challenge field `{renderType (← get) challenge}`, `nonzero` of it, `bool`, `index<n>`, and tuples and sized collections of them. Draw units and apply a function"
      pure (some (units, unitTy, challenge, challengeTy))
    else pure none
  -- the waits
  if let some why := lines.later then return .waiting why
  if !lines.offline.isEmpty then
    return .waiting "its `offline` line: an offline role is not constructed yet"
  if !lines.ideal.isEmpty then
    return .waiting "its `ideal` line: an ideal role is not constructed yet"
  if let some (name, true) := alone then
    return .waiting s!"its input `{name}`, which is private to the verifier: a private input of the verifier under `derived` is not constructed yet"
  -- the commitment scheme of each kind, and the kind's `answer` as a member in source
  let schemes ← match schemes with
    | .ok schemes => pure schemes
    | .error why => return .waiting why
  let mut members : Members := {}
  let mut kinds : Array KindScheme := #[]
  for (kind, module, digest, kept) in schemes do
    match ← member members kind "answer" #[] place with
    | .error why => return .waiting why
    | .ok (answer, next) =>
      members := next
      kinds := kinds.push { kind, module, answer, digest, kept }
  -- the lines of the core, with the members that are named so far
  let commitLines (members : Members) : List Core.Commitment :=
    kinds.toList.map fun entry =>
      { name := ⟨entry.kind⟩,
        commit := Typing.OracleRequest.key entry.kind .commit,
        opening := Typing.OracleRequest.key entry.kind .opening,
        check := Typing.OracleRequest.key entry.kind .check,
        answer := ⟨entry.answer⟩,
        scheme := ⟨(members.commits.filter (·.1 == entry.kind)).toList.map
          (fun (_, named) => (named.slot, ⟨named.instance_⟩)), []⟩,
        proverKey := none, verifierKey := none }
  let unnamed : Core.Declaration :=
    { base with
      construction := .derived { members := [] }
      layout := some ⟨{ members := [] }, [], []⟩
      commits := commitLines members }
  -- the proof of a commitment scheme is a type of the number of rows, so the protocol is emitted
  -- under no commitment scheme first, to read at which numbers of rows it opens each kind
  let mut commitments : Std.HashMap InstanceId Typing.KindCommitment := {}
  unless kinds.isEmpty do
    let ideal ← match ← packageOf scheme [scheme.protocol] with
      | .ok package => pure package
      | .error why => return .waiting s!"its protocol, which waits for {why}"
    let opened ← match unnamed.asks ideal.admitted with
      | .ok (some asked) => pure asked.requested
      | .ok none => throw (.defect s!"scheme `{scheme.name}`: a derived declaration asks nothing")
      | .error refusal => defectBy scheme code refusal
    for entry in kinds do
      let mut proofs : List (Nat × LinkedType) := []
      for (_, line, form) in opened do
        let .opening _ _ count _ := form | continue
        unless line.name == ⟨entry.kind⟩ && (proofs.lookup count).isNone do continue
        match ← commitMember members entry.module "opening" #[.natural count] place with
        | .error why => return .waiting why
        | .ok (found, next) =>
          members := next
          let some (.done opening) := (← get).results.body? found
            | throw (.defect "a member `opening` of a commitment scheme without its typed body")
          let #[proof] := opening.outputs
            | throw (.defect "a member `opening` of a commitment scheme with no one result")
          proofs := (count, ← coreType proof) :: proofs
      commitments := commitments.insert entry.kind ⟨entry.digest, entry.kept, proofs⟩
  let first ← match ← packageOf scheme [scheme.protocol] commitments with
    | .ok package => pure package
    | .error why => return .waiting s!"its protocol, which waits for {why}"
  if packageAborts first then return .waiting abortWaits
  -- what the scheme asks, on the package of the protocol alone
  let asked ← match unnamed.asks first.admitted with
    | .ok (some asked) => pure asked
    | .ok none => throw (.defect s!"scheme `{scheme.name}`: a derived declaration asks nothing")
    | .error refusal => defectBy scheme code refusal
  unless asked.prover == prover && asked.verifier == verifier do
    throw (.defect s!"scheme `{scheme.name}`: the core reads the prover and the verifier as the roles {asked.prover} and {asked.verifier}, and SC3 as {prover} and {verifier}")
  let some (units, unitTy, _, challengeTy) := decoders
    | return .waiting s!"its suite `{suiteText}`, which is bound to the vocabulary: the members of a suite of the catalogue are not written in source yet"
  do
    let vocabulary ← getVocabulary
    -- the members of the commitment schemes that the protocol's requests are at
    for (_, line, form) in asked.requested do
      let some entry := kinds.find? fun entry => line.name == ⟨entry.kind⟩
        | throw (.defect s!"scheme `{scheme.name}`: the core reads a request of a line that the scheme has not")
      let (slot, name, own) : Core.Key × String × Array StaticValue := match form with
        | .commit .. => (Core.CommitSlot.commit, "commit", #[])
        | .opening _ _ count _ => (Core.CommitSlot.opening, "opening", #[.natural count])
        | .check _ _ _ _ count _ => (Core.CommitSlot.check, "check", #[.natural count])
      match ← commitMember members entry.module name own place with
      | .error why => return .waiting why
      | .ok (found, next) =>
        members := next
        unless members.commits.any (fun (kind, named) =>
            kind == entry.kind && named.slot == slot && named.instance_ == found) do
          members := { members with commits := members.commits.push (entry.kind, ⟨slot, name, found⟩) }
    -- the suite's start and absorption
    for (slot, name) in [(Core.SuiteSlot.start, "start"), (Core.SuiteSlot.absorb, "absorb")] do
      match ← member members suite name #[] place with
      | .ok (found, next) =>
        members := { next with suite := next.suite.push ⟨slot, name, found⟩ }
      | .error why => return .waiting why
    -- the leaves of the suite's units, for what is absorbed
    for (site, type) in asked.statementLeaves ++ asked.messageLeaves do
      let some how := leafOf? vocabulary type
        | let what := match site with
            | some site => s!"the message {(describeSite code site).1}"
            | none => "the statement"
          return .waiting s!"{what}, which holds a value of the type {describeType (← get) type}: no layout has a leaf for this type yet"
      match ← leaf members units how place with
      | .error why => return .waiting why
      | .ok ((written, read), next) =>
        members := next
        for (slot, found) in [(Core.SuiteSlot.unitWrite, written), (Core.SuiteSlot.unitRead, read)] do
          unless members.suite.any (fun named => named.slot == slot && named.instance_ == found) do
            members := { members with suite := members.suite.push ⟨slot, "leaf", found⟩ }
    -- the leaves of the layout, for what the proof holds
    for (site, type) in asked.heldLeaves do
      let some how := leafOf? vocabulary type
        | let what := match site with
            | some site => (describeSite code site).1
            | none => "a value"
          return .waiting s!"{what}, which the proof holds, of the type {describeType (← get) type}: no layout has a leaf for this type yet"
      match ← leaf members layout how place with
      | .error why => return .waiting why
      | .ok ((written, read), next) =>
        members := next
        for (slot, found) in [(Core.LayoutSlot.write, written), (Core.LayoutSlot.read, read)] do
          unless members.layout.any (fun named => named.slot == slot && named.instance_ == found) do
            members := { members with layout := members.layout.push ⟨slot, "leaf", found⟩ }
    -- the decoders of the coins, and the `squeeze` at the reach of each coin
    let challengeUnits ← naturalMember suite "ChallengeUnits" place
    let positionUnits ← naturalMember suite "PositionUnits" place
    let challengeDraws ← naturalMember suite "ChallengeDraws" place
    let positionDraws ← naturalMember suite "PositionDraws" place
    let mut reaches : Array Nat := #[]
    for (site, _, type) in asked.derived do
      let plan := Core.DrawPlan.of (V := first.bindings.vocabulary) unitTy type
      -- the units that the decoder of a type reads: its count at each draw of its bound
      let mut reads : List (LinkedType × Nat) := []
      for decoded in plan.decoderTypes do
        let decoder : Option (InstanceId × Nat × Nat) ←
          if decoded == challengeTy then
            match ← member members suite "challenge" #[] place with
            | .ok (found, next) => members := next; pure (some (found, challengeUnits, challengeDraws))
            | .error why => return .waiting why
          else if nonzeroOf challengeTy == some decoded then
            match ← function members "zkc::construction" "nonzero_challenge" #[.«module» suite] place with
            | .ok (found, next) => members := next; pure (some (found, challengeUnits, challengeDraws))
            | .error why => return .waiting why
          else
            match decoded with
            | .fin bound =>
              match ← member members suite "position" #[.natural bound] place with
              | .ok (found, next) => members := next; pure (some (found, positionUnits, positionDraws))
              | .error why => return .waiting why
            | _ => pure none
        let some (found, count, bound) := decoder
          | throw (.defect s!"scheme `{scheme.name}`: the core asks a decoder at the type {describeType (← get) decoded} at {(describeSite code site).1}, which SC5 did not refuse")
        reads := (decoded, Core.reachWithin count bound) :: reads
        unless members.suite.any (fun named => named.slot == Core.SuiteSlot.decode && named.instance_ == found) do
          members := { members with
            suite := members.suite.push ⟨Core.SuiteSlot.decode, "decoder", found⟩,
            bounds := members.bounds.push (found, bound) }
      -- a coin asks for its units once
      let reach := plan.reachBy fun decoded _ => (reads.lookup decoded).getD 0
      unless reaches.contains reach do reaches := reaches.push reach
    for reach in reaches do
      match ← member members suite "squeeze" #[.natural reach] place with
      | .ok (found, next) =>
        members := if next.suite.any (fun named => named.slot == Core.SuiteSlot.squeeze && named.instance_ == found) then next
          else { next with suite := next.suite.push ⟨Core.SuiteSlot.squeeze, "squeeze", found⟩ }
      | .error why => return .waiting why
    -- the package of the protocol with the members, and the declaration over it
    let named := (members.suite ++ members.layout ++ members.commits.map (·.2)).map (·.instance_) ++
      kinds.map (·.answer)
    let roots := named.toList.eraseDups ++ [scheme.protocol]
    let package ← match ← packageOf scheme roots commitments with
      | .ok package => pure package
      | .error why => return .waiting why
    let reference (list : Array Named) : Core.ModuleRef :=
      { members := list.toList.map fun named => (named.slot, ⟨named.instance_⟩) }
    let declaration : Core.Declaration :=
      { base with
        construction := .derived (reference members.suite) none
          (members.bounds.toList.map fun (found, bound) => (⟨found⟩, bound)),
        layout := some ⟨reference members.layout, [], []⟩,
        commits := commitLines members }
    match resolved : declaration.resolve package.bindings.encoder package.admitted with
    | .ok (some resolvedLines) => return .deployed package declaration resolvedLines resolved
    | .ok none => throw (.defect s!"scheme `{scheme.name}`: a derived declaration has no lines")
    | .error refusal => defectBy scheme code refusal
where
  /-- The bound of an index that the suite's `position` decodes: one at least. -/
  positionBound? : LinkedType → Option Nat
    | .fin bound => if bound ≥ 1 then some bound else none
    | _ => none
  /-- The type of the elements of a field that are not zero, where the type is a field's. -/
  nonzeroOf : LinkedType → Option LinkedType
    | .nominal (.inl (.field field)) => some (.nominal (.inl (.nonzero field)))
    | _ => none

/-- **The report of a scheme**: what `deploy` answers, once the modules that the deployment
read are checked as the reads of an item are (a suite one of whose members is refused is no
suite of a deployed scheme); with an abandoned item as a refusal and a wait of something that
it read as a wait of the scheme. A scheme that waits already keeps its own reason, which names
the line. A defect of the frontend is logged as one. -/
def report (scheme : SchemeEntry) : CompileM SchemeReport := do
  let checked : CompileM SchemeOutcome := do
    let (outcome, reads) ← captureModuleReads (deploy scheme)
    recoverWith (waits := true) (do Typing.checkModuleReads reads; return outcome) fun
      | .waiting why => if outcome matches .waiting _ then pure outcome else throw (.waiting why)
      | interrupt => throw interrupt
  let outcome ← tryCatchThe Interrupt checked fun interrupt =>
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
