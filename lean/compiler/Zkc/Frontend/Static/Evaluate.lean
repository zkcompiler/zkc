module

public import Zkc.Frontend.Static.ModuleBindings
public import Zkc.Frontend.Static.ProtocolView
public import Zkc.Frontend.Static.ProtocolHead
public import Zkc.Frontend.Names.Basic
public import Zkc.Frontend.Names.Written
public import Zkc.Frontend.Static.ModuleReads

public section

set_option autoImplicit false

/-!
# Static values and instances

A static term is evaluated in a static environment, which gives a value to every parameter of
the chain of an instance (§5 of the reference's rules SP7, TY2, TY3): as a type, a natural or a
module, by the parameter it is bound to (GR5). A size is evaluated in the naturals, bottom up,
with the conditions of TY2. A type expression is evaluated to a closed type: an alias to its
definition, a record or a variant to the number of its instance, a type of the vocabulary to its
row and static arguments. A member of a static thing at an instance is read from the vocabulary
for a type of a sort (a sized collection of elements of a `Group` is a `Group`, TY11), and from
the member table of the module instance for a module.

An instantiation (SP7) interns the key of the declaration at its values. A request for a key in
progress is a declaration that reaches itself (NL1). A type or a module bound to the vocabulary or
to an asset is checked as NL9 states when it is instantiated, whichever module declares it. An instance checks the bounds of its
parameters, outermost scope first (SP3), evaluates every `where` in order (SP4), and evaluates the
types of its signature, fields or payloads (TY2). An implementing module also defines the
members of the interfaces it names, in the forms of SP8, and meets the `where` of each of them;
its member table is built from its definitions, or from the vocabulary's row when it is bound to
the vocabulary. Bodies are not looked at here.

Every term is read in its lowered form: the terms of a signature and of a scope from the lowered
declarations and scopes of the store of files, and a term that typing reads from the syntax is
lowered apart first (`evalWrittenType` and its neighbours). A local name in a term is a static
name or an index of the environment, by the name the source writes at its place.

Entry points for the typing of bodies: `instantiate`, `bindArguments`, `evalType`, `evalTerm`,
`evalSize`, `memberOfValue`, and their forms over the syntax.
-/

namespace Zkc.Frontend.Static

open Syntax
open Names (segmentsOf segmentArgs segmentName kindWord)

/-- What the steps of a path stand for so far. -/
inductive Thing where
  | value (value : StaticValue)
  /-- The declarations passed through, each with the static arguments written on its segment;
  the last names the target. `scopes` holds module member arguments and import-fixed arguments
  by parameter identity. -/
  | declarations (steps : Array (DeclarationId × Option (Array Lowered.StaticArgument)))
      (scopes : StaticEnvironment)
  /-- A local name: a run-time value. -/
  | runtime (name : String)
  /-- Something that is no static thing: a function, an alternative. -/
  | other (what : String)
  deriving Inhabited

/-- The environment of an instance: its values, and the values of its specification-only
parameters, which a specification item reads as static naturals (SP11). -/
def instanceEnv (program : Program) (declaration : Declaration) (values : Array StaticValue)
    (specification : Array Nat := #[]) : Env :=
  let parameters := deployedParameters program declaration
  let deployed := (parameters.zip values).foldl (init := {}) fun map ((reference, _), value) =>
    map.insert reference value
  { file := declaration.file
    values := ((specificationParameters program declaration).zip specification).foldl
      (init := deployed) fun map ((reference, _), value) => map.insert reference (.natural value) }

/-- The specification-only parameters that a static term names. -/
def specParametersOf (term : Lowered.Expr) : CompileM (Array ParameterRef) := do
  let state ← get
  let mut found := #[]
  for (.reference _ segments) in term.references do
    for (.segment step _ _) in segments do
      if let .parameter reference := step then
        let spec := ((state.program.scopes[reference.scope]?).bind
          (·.parameters[reference.index]?)).any (·.spec)
        if spec then found := found.push reference
  return found

/-- Whether a static term names a specification-only parameter. -/
def mentionsSpecParameter (term : Lowered.Expr) : CompileM Bool :=
  return !(← specParametersOf term).isEmpty

/-- A deployed member call has no proof arguments. A bound can mention one inside
an interface application even when its subject is a concrete receiver. -/
def hasProofBoundArgument : Lowered.Constraint → CompileM Bool
  | .bound _ _ sorts => sorts.anyM fun
    | .reference reference => mentionsSpecParameter (.reference reference)
    | _ => pure false
  | .compare .. => pure false

/-- The static evaluator needs the specification argument of a deployed declaration. -/
def unboundSpecificationParameter := "a specification-only parameter"

/-- The source text at a place of the file of an environment: what a message quotes, and the
name of a local name. -/
def sourceText (env : Env) (place : Span) : CompileM String := do
  let some record := (← getModules).records[env.file]? | return "?"
  let bytes := record.source.tree.source
  if place.stopByte.toNat ≤ bytes.size && place.startByte ≤ place.stopByte then
    return (String.fromUTF8? (bytes.extract place.startByte.toNat place.stopByte.toNat)).getD "?"
  return "?"

def constraintSpan : Lowered.Constraint → Span
  | .bound span .. | .compare span .. => span

def writtenConstraintSpan : Constraint → Span
  | .bound span .. | .compare span .. => span

def sortSpan : Lowered.SortTerm → Span
  | .nat span | .linear span | .reference (.reference span _) => span

def compareText : Operator → String
  | .equal => " == " | .notEqual => " != " | .less => " < " | .lessEqual => " <= "
  | .greater => " > " | .greaterEqual => " >= " | _ => " ? "

/-- What a local name stands for: a static name, the index of a loop typed per iteration, or a
run-time value. -/
def localThing (env : Env) (place : Span) : CompileM Thing := do
  let name ← sourceText env place
  if let some value := env.locals[name]? then return .value (.natural value)
  if env.indices.contains name then throw (.staticIndex name)
  return .runtime name

/-- A term read as a type (GR5): types, `[T; n]`, `[T]`, tuples, paths and local names. -/
partial def asType : Lowered.Expr → Option Lowered.TypeTerm
  | .reference reference => some (.reference reference)
  | .local span binder => some (.local span binder)
  | .type type => some type
  | .repetition span element count => do return .sequence span (← asType element) (some count)
  | .list span #[element] => do return .sequence span (← asType element) none
  | .tuple span components names => do return .tuple span (← components.mapM asType) names
  | .error span => some (.error span)
  | _ => none

/-! ## Lowering what is read from the syntax -/

/-- Lowers what a later phase reads from the syntax, from the tables of resolutions. -/
def lowerWritten {α : Type} (action : Names.Written.WrittenM α) : CompileM α := do
  let modules ← getModules
  return Names.Written.lowerApart modules.program modules.tables action

/-- The steps of a path as typing reads them, with their static arguments lowered. -/
def lowerSteps (env : Env) (steps : Array (DeclarationId × Option StaticArgs)) :
    CompileM (Array (DeclarationId × Option (Array Lowered.StaticArgument))) :=
  lowerWritten (steps.mapM fun (id, args) => do
    return (id, ← args.mapM (Names.Written.staticArguments env.file)))


/-- Whether a type is linear: a linear record, or a collection, a tuple or a variant with a
linear component (LN1). -/
partial def isLinear (state : Compile.State) : ClosedType → Bool
  | .record id => match state.table.content? id with
    | some (.record linear fields) => linear || fields.any (isLinear state ·.2)
    | _ => false
  | .variant id => match state.table.content? id with
    | some (.«variant» alternatives) => alternatives.any fun (_, payload) => payload.any (isLinear state)
    | _ => false
  | .seq element _ => isLinear state element
  | .tuple components _ => components.any (isLinear state)
  | _ => false

/-- A row of the vocabulary bound by a library under `zkc::` is in the vocabulary; a row of a
project is reported, and a module bound to an asset has an interface of naturals and of data
without parameters (NL9). -/
def checkBindings (declarationId : DeclarationId) : CompileM Unit := do
  let state ← get
  let program := state.program
  let declaration ← declaration declarationId
  let some file := program.files[declaration.file]? | return
  let library := (file.path[0]?) == some "zkc"
  let name := program.nameOf declarationId
  let unknownRow (row : StringLiteral) (what : String) : CompileM Unit := do
    if library then refuse "NL9" row.span s!"`{row.content}` is not a row of the vocabulary"
    else report s!"{file.name}: `{name}` is bound to `{row.content}`, which is not a {what} of the vocabulary: its signature is taken as written"
  match declaration.node with
  | .typeDecl (.type _ _ _ _ (.primitive primitive)) =>
    if ((← getVocabulary).type? primitive.row.content).isNone then unknownRow primitive.row "type"
  | .«module» (.«module» _ _ moduleName _ (some bound) _ body) =>
    match body with
    | .primitive primitive =>
      if ((← getVocabulary).module? primitive.row.content).isNone then unknownRow primitive.row "module"
    | .asset _ =>
      for (interface, _) in ← boundInterfaces { file := declaration.file } bound do
        let interfaceDeclaration ← Static.declaration interface
        let interfaceName := program.nameOf interface
        for member in (state.members[interfaceDeclaration.inner.getD 0]?).getD #[] do
          let memberDeclaration ← Static.declaration member
          let memberName := program.nameOf member
          let gives := "an asset gives naturals and data"
          match memberDeclaration.node with
          | .member (.typeMember ..) =>
            logError "NL9" moduleName.span
              (.ofText s!"`{name}` is bound to an asset, and its interface `{interfaceName}` has the type member `{memberName}`: {gives}") (origin := .instances)
          | .member (.defMember _ _ _ _ params _ _) =>
            unless params.isEmpty do
              logError "NL9" moduleName.span
                (.ofText s!"`{name}` is bound to an asset, and its interface `{interfaceName}` has the function `{memberName}` with a parameter: {gives}") (origin := .instances)
          | .member (.lawMember _) =>
            logError "NL9" moduleName.span
              (.ofText s!"`{name}` is bound to an asset, and its interface `{interfaceName}` has the law `{memberName}`: {gives}") (origin := .instances)
          | _ => pure ()
    | .suite _ => pure ()
  | _ => pure ()

/-- The least number of bytes that hold every natural below a bound: the least `k` with
`bound ≤ 256 ^ k`. -/
def bytesBelow (bound : Nat) : Nat := Id.run do
  let mut reach := 1
  let mut count := 0
  while reach < bound do
    reach := reach * 256
    count := count + 1
  return count

/-- The exponent of a power of two. -/
def powerOfTwo (value : Nat) : Option Nat := Id.run do
  if value == 0 then return none
  let mut current := value
  let mut exponent := 0
  while current % 2 == 0 do
    current := current / 2
    exponent := exponent + 1
  return if current == 1 then some exponent else none

/-- An inferred module argument is an optional candidate. Only a default root is
reported as such in the chains produced when its body is typed. -/
inductive InstanceDemand where
  | required | candidate (requiredInterfaces : Array AppliedInterface) | defaultRoot
  deriving BEq


/-! ## The opaque typing (SP12) -/

/-- The interfaces `interfaces` with those that their `where` requires of `Self`, and the
bounds that their `where` writes on a member of `Self`: each as the member names from `Self`
and the interface that the bound names. -/
partial def closeInterfaces (interfaces : Array DeclarationId) :
    CompileM (Array DeclarationId × Array (Array String × DeclarationId)) := do
  let program ← program
  let mut result : Array DeclarationId := #[]
  let mut written : Array (Array String × DeclarationId) := #[]
  let mut pending := interfaces
  while !pending.isEmpty do
    let id := pending.back!
    pending := pending.pop
    if result.contains id then continue
    result := result.push id
    let some found := program.declarations[id]? | continue
    let some whereClause := (found.ownScope.bind fun scope => program.scopes[scope]?).bind (·.whereClause)
      | continue
    for constraint in whereClause.constraints do
      if let .bound _ (.path _ subject) required := constraint then
        let steps ← recover (stepsOf { file := found.file } subject) (pure #[])
        match (steps.map (·.step)).toList with
        | [Step.self _] =>
          for (other, _) in ← boundInterfaces { file := found.file } required do
            pending := pending.push other
        | Step.self _ :: members =>
          -- a member of `Self`, bare or through `Self`, with no static arguments written
          let names := members.filterMap fun
            | .member name _ => some name
            | _ => none
          if names.length == members.length && steps.all (·.staticArgs.isNone) then
            for (other, _) in ← boundInterfaces { file := found.file } required do
              written := written.push (names.toArray, other)
        | _ => pure ()
  return (result, written)

/-- The interfaces that a bound names, with those that their `where` requires of `Self`. -/
def requiredInterfaces (env : Env) (bound : Bound) : CompileM (Array DeclarationId) := do
  return (← closeInterfaces ((← boundInterfaces env bound).map (·.1))).1

/-- The sorts of a bound, with those that a sort's `where` requires of `Self` (SP12 item 1). -/
def boundSorts (env : Env) (bound : Bound) : CompileM (Array String) := do
  let state ← get
  return (← requiredInterfaces env bound).filterMap (state.sortNames[·]?)

/-- The members that the interfaces `interfaces` declare. -/
def interfaceMembers (interfaces : Array DeclarationId) :
    CompileM (Array (DeclarationId × Declaration)) := do
  let state ← get
  let mut result := #[]
  for interface in interfaces do
    let some inner := (state.program.declarations[interface]?).bind (·.inner) | continue
    for member in (state.members[inner]?).getD #[] do
      if let some found := state.program.declarations[member]? then
        result := result.push (member, found)
  return result

mutual
  /-- An instance by name in a family, when a stand-in of the family occurs in it: the stand-in
  itself, or an instance made at one. -/
  partial def nameOfInstance (state : Compile.State) (family : Family) (form : NameForm)
      (inst : InstanceId) : Option FamilyName := do
    let key ← state.table.allocatedKey? inst
    match key.opaqueFor with
    | some standIn => if standIn.family == family then some (.own standIn.index standIn.path) else none
    | none =>
      let arguments := key.arguments.map (nameOfValue state family)
      if arguments.all (·.isValue) then none
      else some (.made form key.declaration arguments key.specification key.view)

  /-- A static value by name in a family (SP12): each stand-in of the family is its position. -/
  partial def nameOfValue (state : Compile.State) (family : Family) : StaticValue → FamilyName
    | .natural number => .value (.natural number)
    | .«module» inst => (nameOfInstance state family .«module» inst).getD (.value (.«module» inst))
    | .type type => nameOfType state family type

  partial def nameOfType (state : Compile.State) (family : Family) (type : ClosedType) : FamilyName :=
    let whole := FamilyName.value (.type type)
    match type with
    | .«opaque» «module» member arguments _ =>
      let moduleName := nameOfValue state family (.«module» «module»)
      let names := arguments.map (nameOfValue state family)
      if moduleName.isValue && names.all (·.isValue) then whole else .fresh moduleName member names
    | .nonzero field =>
      match nameOfType state family field with
      | .value _ => whole
      | name => .nonzero name
    | .seq element size =>
      match nameOfType state family element with
      | .value _ => whole
      | name => .seq name size
    | .tuple components names =>
      let components := components.map (nameOfType state family)
      if components.all (·.isValue) then whole else .tuple components names
    | .nominal row arguments =>
      let arguments := arguments.map (nameOfValue state family)
      if arguments.all (·.isValue) then whole else .nominal row arguments
    | .record inst => (nameOfInstance state family .record inst).getD whole
    | .«variant» inst => (nameOfInstance state family .«variant» inst).getD whole
    | .specification inst => (nameOfInstance state family .specification inst).getD whole
    | _ => whole
end

/-- What a conjunct says in a family (SP12), at a position of it: an interface application of
a stand-in, a sort of an application of a type member, or the type that an equation gives one. -/
inductive Finding where
  | application (index : Nat) (path : Array String) (interface : DeclarationId)
      (arguments : Array FamilyName)
  | sort (index : Nat) (path : Array String) (member : String) (arguments : Array FamilyName)
      (sort : DeclarationId)
  | opened (index : Nat) (path : Array String) (member : String) (arguments : Array FamilyName)
      (type : ClosedType)
  deriving Inhabited

def Finding.position : Finding → Nat × Array String
  | .application index path .. | .sort index path .. | .opened index path .. => (index, path)

/-- Whether an interface declares a member. A module has one application of such an interface
(SP8). -/
def interfaceHasMember (state : Compile.State) (interface : DeclarationId) : Bool :=
  ((state.program.declarations[interface]?).bind (·.inner)).any fun inner =>
    !((state.members[inner]?).getD #[]).isEmpty

/-- The applications of one interface without a member that the opaque typing keeps for one
module. An interface whose `where` asks for itself at other arguments gives applications
without end; past this number the item waits. -/
def applicationsOfOneInterface : Nat := 8

/-- What an equation of two names gives: the type of an application of a type member, when one
side is a fresh type of a stand-in of the family and the other a type in which no fresh type
and no stand-in occurs. -/
def equated (state : Compile.State) : FamilyName → FamilyName → Option Finding
  | .fresh (.own index path) member arguments, .value (.type type)
  | .value (.type type), .fresh (.own index path) member arguments =>
    let real : Bool := (realType state type).run' {}
    if real then some (.opened index path member arguments type) else none
  | _, _ => none

/-- Adds what a conjunct says to what is written; `known` is what was written before, which
is read and not changed. A second application of an interface that has a member is no second
application (SP8): it says that the arguments are equal, pair by pair, and each pair is read
as an equation is. The result says whether everything was read: a pair that no equation
reads, or one application too many of an interface without a member, is not. -/
def Written.add (state : Compile.State) (known written : Written) : Finding → Written × Bool
  | .sort index path member arguments sort =>
    let entry := (index, path, member, arguments, sort)
    if written.sorts.contains entry || known.sorts.contains entry then (written, true)
    else ({ written with sorts := written.sorts.push entry }, true)
  | .opened index path member arguments type => addOpened written index path member arguments type
  | .application index path interface arguments =>
    let existing := (known.applications ++ written.applications).filterMap fun (i, p, id, given) =>
      if i == index && p == path && id == interface then some given else none
    let pushed := { written with
      applications := written.applications.push (index, path, interface, arguments) }
    if existing.contains arguments then (written, true)
    else if existing.isEmpty then (pushed, true)
    else if interfaceHasMember state interface then
      let first := existing[0]!
      (first.zip arguments).foldl (init := (written, first.size == arguments.size))
        fun (written, read) (a, b) =>
          if a == b then (written, read)
          else match equated state a b with
            | some (.opened index path member arguments type) =>
              ((addOpened written index path member arguments type).1, read)
            | _ => (written, false)
    else if existing.size < applicationsOfOneInterface then (pushed, true)
    else (written, false)
where
  addOpened (written : Written) (index : Nat) (path : Array String) (member : String)
      (arguments : Array FamilyName) (type : ClosedType) : Written × Bool :=
    let same := fun (entry : Nat × Array String × String × Array FamilyName × ClosedType) =>
      entry.1 == index && entry.2.1 == path && entry.2.2.1 == member && entry.2.2.2.1 == arguments
    if written.opened.any same || known.opened.any same then (written, true)
    else ({ written with opened := written.opened.push (index, path, member, arguments, type) }, true)

/-- The member names that a term writes from `Self`: none for `Self` itself, and nothing when
the term is no path of members from `Self`. -/
def selfPath : Lowered.Expr → Option (Array String)
  | .reference (.reference _ segments) =>
    match segments.toList with
    | Lowered.Segment.segment (.self _) _ _ :: rest =>
      (rest.mapM fun
        | Lowered.Segment.segment (.member name _) _ _ => some name
        | _ => none).map List.toArray
    | _ => none
  | _ => none

/-- Whether a conjunct of the `where` of an interface speaks of the module that the member
names `members` reach from `Self`, by its text (SP12): a bound on that module, a bound on a
type member of it, or an equation one side of which is a type member of it. `typeMembers` are
the type members of that module. A conjunct on a parameter of the interface is a requirement
on the module that implements the interface (SP4) and speaks of no module here. -/
def speaksOf (members : Array String) (typeMembers : Array String) : Lowered.Constraint → Bool
  | .bound _ subject _ =>
    match selfPath subject with
    | some names => names == members || ofTypeMember names
    | none => false
  | .compare _ .equal left right =>
    ((selfPath left).any ofTypeMember) || ((selfPath right).any ofTypeMember)
  | .compare .. => false
where
  ofTypeMember (names : Array String) : Bool :=
    !names.isEmpty && names.pop == members && typeMembers.contains names.back!

/-- Whether a conjunct names a static parameter. -/
def mentionsParameter (constraint : Lowered.Constraint) : Bool :=
  let references := match constraint with
    | .bound _ subject sorts => subject.references ++ sorts.flatMap fun
      | Lowered.SortTerm.reference reference => (Lowered.Expr.reference reference).references
      | _ => #[]
    | .compare _ _ left right => left.references ++ right.references
  references.any fun (.reference _ segments) => segments.any fun (.segment step _ _) =>
    step matches .parameter _

/-- A member of a sort of a fresh type is not read in the opaque typing yet. -/
def memberOfFreshType :=
  "a type member of a type member of a module parameter, in the opaque typing (SP12)"

/-- A second application of an interface that has a member, at arguments that no equation
makes equal: the application that the text writes is not dropped, and the item waits. -/
def secondApplication :=
  "a second application of an interface that has a member, at static arguments that no equation makes equal, in the opaque typing (SP12)"

/-- Runs a reading on a copy of the state (SP12): of what it does only the allocation of keys
and the count of static steps stay, so a failure in it leaves no diagnostic, no request and no
instance. A defect, a static index and a budget that ran out go on. -/
def onCopy {α : Type} (action : CompileM α) : CompileM (Except Interrupt α) := do
  let saved ← get
  let (outcome, checked) := action.run (← read) saved
  match outcome with
  | .error (.exhausted exhaustion) =>
    let freeze ← restoreObservations saved checked (reports := false)
    modifyResults (·.modifySignatures (·.reserveNewKeys checked.table))
    throw (.exhausted (freeze exhaustion))
  | _ => pure ()
  modify fun state => { state with staticSteps := checked.staticSteps }
  modifyResults (·.modifySignatures (·.reserveNewKeys checked.table))
  match outcome with
  | .ok value => return .ok value
  | .error (.defect message) => throw (.defect message)
  | .error (.staticIndex name) => throw (.staticIndex name)
  | .error interrupt => return .error interrupt

/-- Runs a reading whose refusal or wait says nothing yet: what it logged is dropped. -/
def quietly {α : Type} (action : CompileM α) (fallback : α) : CompileM α := do
  let saved ← get
  recover (skipped := true) (waits := true) action do
    modify fun state =>
      { state with log := saved.log, stack := saved.stack, moduleReads := saved.moduleReads }
    return fallback

/-- The interfaces of a module instance, by declaration. -/
def knownInterfaces (inst : InstanceId) : CompileM (Array DeclarationId) := do
  match ((← get).table.content? inst).bind (·.moduleInterfaces?) with
  | some (.declared interfaces _) => return interfaces
  | some interfaces =>
    return interfaces.applications.foldl (init := #[]) fun ids (id, _) =>
      if ids.contains id then ids else ids.push id
  | none => throw (.waiting "a module whose members are not evaluated")

/-- Whether a conjunct of a `where`, in the scope that declares a stand-in's parameter or in a
scope inside it, bounds the stand-in's parameter by an interface that declares `name` and
mentions a specification-only parameter. Such a conjunct is a constraint of the specification items of its
scope and of no deployed item (SP11): a deployed item does not have the member through it. -/
def specificationConjunctDeclares (standIn : OpaqueFor) (name : String) : CompileM Bool := do
  let state ← get
  let modules ← getModules
  let some (parameter, _) := standIn.family.parameters[standIn.index]? | return false
  let under (scope : ScopeId) : Bool := Id.run do
    let mut current := some scope
    for _ in [0:state.program.scopes.size + 1] do
      match current with
      | none => return false
      | some id =>
        if id == parameter.scope then return true
        current := (state.program.scopes[id]?).bind (·.parent)
    return false
  let scopes := (Array.range state.program.scopes.size).filter under
  let ofStandIn : Lowered.Expr → Bool
    | .reference (.reference _ segments) =>
      match segments.toList with
      | Lowered.Segment.segment (.parameter reference) _ _ :: rest =>
        reference == parameter && rest.length == standIn.path.size &&
          (rest.zip standIn.path.toList).all fun
            | (Lowered.Segment.segment (.member member _) _ _, written) => member == written
            | _ => false
      | _ => false
    | _ => false
  for scope in scopes do
    let some lowered := modules.loweredScope? scope | continue
    for constraint in lowered.constraints do
      let .bound _ subject sorts := constraint | continue
      unless ofStandIn subject do continue
      for sort in sorts do
        let Lowered.SortTerm.reference reference := sort | continue
        let .reference _ segments := reference
        let head : Option DeclarationId := segments.findSomeRev? fun
          | Lowered.Segment.segment (.declaration id) _ _ => some id
          | _ => none
        let some interface := head | continue
        unless (declaredMember? state.program (.ordered #[(interface, #[])]) name).isSome do continue
        if (← mentionsSpecParameter subject) || (← mentionsSpecParameter (.reference reference)) then
          return true
  return false

/-- Refuses a member that no interface known for a stand-in declares (SP12): a stand-in has
what the opaque typing knows of the parameter and not what the module of the instance has. -/
def noMemberOfStandIn {α : Type} (inst : InstanceId) (name : String) (place : Span) : CompileM α := do
  let state ← get
  let some standIn := (state.table.allocatedKey? inst).bind (·.opaqueFor)
    | throw (.defect "a refusal for a stand-in that is none")
  let known := " + ".intercalate ((← knownInterfaces inst).toList.map state.program.nameOf)
  let hint := if ← specificationConjunctDeclares standIn name then
      s!"; a conjunct of a `where` that mentions a specification-only parameter declares `{name}` for specification items only"
    else ""
  refuse "SP12" place
    s!"`{standInText state.program standIn}` has no member `{name}` in the opaque typing, where it is known through `{known}`{hint}"

/-- The rounds in which a reading of `where`s is repeated until it finds what it started from
(SP12). Past this number the item waits. -/
def roundsOfAReading : Nat := 16

/-- Read assigned arguments in declaration order, reporting any unsolved slot (SP6). -/
def requiredArguments {α : Type} (id : DeclarationId) (assigned : Std.HashMap ParameterRef α)
    (place : Span) : CompileM (Array α) := do
  let program ← program
  let name := program.nameOf id
  (deployedParameters program (← declaration id)).mapM fun (ref, param) => do
    let some value := assigned[ref]?
      | refuse "SP6" place s!"cannot infer `{param.name.text}` of `{name}`; write `{name}<{param.name.text} = …>`"
    return value

mutual
  /-- What a reference stands for, step by step. -/
  partial def evalReference (env : Env) (reference : Lowered.Reference) : CompileM Thing := do
    let .reference place segments := reference
    if segments.isEmpty then throw .abandoned
    evalSegments env segments place

  /-- What the steps of a path stand for; `place` is the place of the path. A local name is a
  static natural when the environment has it as a static name. -/
  partial def evalSegments (env : Env) (segments : Array Lowered.Segment) (place : Span) :
      CompileM Thing := do
    let mut thing : Thing := .declarations #[] {}
    for segment in segments do
      let .segment step arguments fixedBy := segment
      match step with
      | .«local» => return ← localThing env place
      | .parameter reference =>
        match env.values[reference]? with
        | some value => thing := .value value
        | none =>
          let state ← get
          let spec := ((state.program.scopes[reference.scope]?).bind
            (·.parameters[reference.index]?)).any (·.spec)
          throw (.waiting (if spec then unboundSpecificationParameter
            else "a parameter outside the instance"))
      | .self _ =>
        match env.self? with
        | some value => thing := .value value
        | none => throw (.waiting "`Self` outside an instance")
      | .declaration id =>
        match thing with
        | .declarations previous scopes =>
          -- A specialization fixed by a use belongs to the import's scopes (SP2).
          -- A shared parameter at the use site cannot take its positional slot.
          if let (some importId, some args) := (fixedBy, arguments) then
            let program ← program
            let some origin := program.imports[importId]? | throw .abandoned
            let defining := {env with
              file := origin.file
              values := env.values.filter (fun ref _ => origin.scopes.contains ref.scope)}
            let assigned ← assignArguments defining (previous.push (id, some args)) scopes place
            thing := .declarations ((previous.map fun (decl, _) => (decl, none)).push (id, none)) assigned
          else thing := .declarations (previous.push (id, arguments)) scopes
        | _ => throw (.waiting "a declaration reached through a value")
      | .member name _ => thing ← memberOfThing env thing name arguments place
      | .generated name => thing ← generatedMember env thing name arguments place
      | .alternative .. => thing := .other "an alternative"
      | .fixed _ | .sizeOperator _ => thing := .other "a function"
      | .vocabularyModule _ | .entry .. | .role _ | .word _ | .label _ | .bareAlternative _ =>
        thing := .other "no static thing"
    return thing

  /-- A closed protocol's generated source types (§8). Run-tree multiplicities are
  checked against draws in the checked program, in source order. -/
  partial def generatedMember (env : Env) (prefix_ : Thing) (name : String)
      (args : Option (Array Lowered.StaticArgument)) (place : Span) : CompileM Thing := do
    let .declarations steps scopes := prefix_ | throw (.waiting s!"the generated member `{name}`")
    let some (id, _) := steps.back? | throw .abandoned
    unless (← declaration id).kind == .protocol && ["Run","Runs","Inputs","Coins","Received"].contains name do
      throw (.waiting s!"the generated member `{name}`")
    let arguments ← bindArguments env steps scopes place
    let inst ← instantiate id arguments ⟨"", place⟩
    let view ← match name with
      | "Run" =>
        if args.isSome then refuse "SX9" place "Run takes no static arguments"
        pure ProtocolView.run
      | "Runs" => pure ProtocolView.run
      | _ =>
        let some #[.term _ none (.reference (.reference _ #[.segment (.role role) none _]))] := args
          | refuse "SX9" place s!"`{name}` takes one role of this protocol"
        pure (if name == "Inputs" then .inputs role else if name == "Coins" then .coins role else .received role)
    if name != "Runs" then return .value (.type (.record (← protocolViewRecord inst view place)))
    let code ← checkedViewProtocol inst place
    let results ← getResults
    if let some blocked := code.nestedDraw then
      refuse "SX9" place s!"Runs is undefined for a draw in a choice, loop or application (line {blocked.startLine})"
    let leaf ← protocolViewRecord inst .run place
    let laws := code.flows.filterMap fun
      | .draw _ _ law _ => some law
      | _ => none
    let counts := args.getD #[]
    unless counts.size == laws.size do
      refuse "SX9" place s!"Runs takes one multiplicity for each of {laws.size} draws"
    let mut product := 1
    let mut single := none
    for (argument, law) in counts.zip laws do
      let .term span none count := argument | refuse "SX9" place "Runs takes positional multiplicities"
      let k ← evalSize env count
      let some row := results.rows[law]? | throw (.defect "missing draw law")
      let #[type] := row.outputs | throw (.defect "expected one draw result")
      unless k > 0 && (← viewLawCapacity type k) == k do
        refuse "SX6" span "run multiplicity is outside the draw domain"
      if let some one := single then
        unless one == (k == 1) do refuse "SX6" span "run multiplicities must all be one or all exceed one"
      single := some (k == 1)
      product ← staticProduct span (pure "the number of leaves in Runs") product k
    return .value (.type (.seq (.record leaf) (some product)))

  /-- A member of what a path stands for so far. -/
  partial def memberOfThing (env : Env) (thing : Thing) (name : String)
      (args : Option (Array Lowered.StaticArgument)) (place : Span) : CompileM Thing := do
    match thing with
    | .value value => memberOfValue env value name args place
    | .declarations steps _ =>
      if steps.isEmpty then throw .abandoned
      let value ← thingValue env thing none place (nameOf steps.back!.1)
      memberOfValue env value name args place
    | .runtime localName => refuse "TY2" place s!"`{localName}` is a run-time value; it has no member `{name}`"
    | .other what => refuse "GR5" place s!"`{name}` is reached through {what}"

  /-- The type that an application of a type member of a stand-in is (SP12): the type that an
  equation gives that application, or a fresh type with the sorts of its bounds. -/
  partial def opaqueApplication (inst : InstanceId) (name : String) (sorts : Array String)
      (opened : Array (Array FamilyName × ClosedType)) (sorted : Array (Array FamilyName × Array String))
      (values : Array StaticValue) : CompileM ClosedType := do
    let state ← get
    let some standIn := (state.table.allocatedKey? inst).bind (·.opaqueFor)
      | throw (.defect "a type member that is opaque outside a stand-in")
    let names := values.map (nameOfValue state standIn.family)
    if let some (_, type) := opened.find? (·.1 == names) then return type
    let mut sorts := sorts
    for (arguments, given) in sorted do
      if arguments == names then
        for sort in given do
          unless sorts.contains sort do sorts := sorts.push sort
    return .«opaque» inst name values sorts

  /-- A type member of a module instance at values. -/
  partial def typeMemberAt (inst : InstanceId) (name : String) (values : Array StaticValue)
      (place : Span) : CompileM ClosedType := do
    match ← lookupModuleMember inst name place with
    | some (.type type) => return type
    | some (.opaqueType sorts _ opened sorted) => opaqueApplication inst name sorts opened sorted values
    | some (.definition id) =>
      let some key := (← get).table.allocatedKey? inst | throw .abandoned
      let made ← formInstance id (key.arguments ++ values) { description := "", span := place }
      match ← valueOfInstance id made with
      | .type type => return type
      | _ => throw (.defect "a type member that is no type")
    | _ => throw (.waiting s!"the type member `{name}` of a module parameter, in the opaque typing (SP12)")

  /-- The value that a name names in a family (SP12): a position is the stand-in there, and an
  application of a type member is the member read from its stand-in, so one that the family
  opens is its type. -/
  partial def valueOfName (family : Family) (place : Span) : FamilyName → CompileM StaticValue
    | .value value => pure value
    | .own index path => .«module» <$> standInOf family index path place
    | .fresh «module» member arguments => do
      let .«module» inst ← valueOfName family place «module»
        | throw (.defect "a type member of a name that is no module")
      let values ← arguments.mapM (valueOfName family place)
      return .type (← typeMemberAt inst member values place)
    | .nonzero field => do return .type (.nonzero (← typeOfName family place field))
    | .seq element size => do return .type (.seq (← typeOfName family place element) size)
    | .tuple components names => do
      return .type (.tuple (← components.mapM (typeOfName family place)) names)
    | .nominal row arguments => do
      return .type (.nominal row (← arguments.mapM (valueOfName family place)))
    | .made form declaration arguments specification view => do
      let values ← arguments.mapM (valueOfName family place)
      let description ← describeInstance declaration values specification
      let made ← formInstance declaration values { description, span := place }
        (specification := specification)
      let inst ← match view with
        | some view => protocolViewRecord made view place
        | none => pure made
      return match form with
        | .record => .type (.record inst)
        | .«variant» => .type (.«variant» inst)
        | .specification => .type (.specification inst)
        | .«module» => .«module» inst

  partial def typeOfName (family : Family) (place : Span) (name : FamilyName) : CompileM ClosedType := do
    let .type type ← valueOfName family place name | throw (.defect "a name of a type that names no type")
    return type

  /-- The stand-in of a family at a position (SP12). -/
  partial def standInOf (family : Family) (index : Nat) (path : Array String) (place : Span) :
      CompileM InstanceId := do
    let some (_, real) := family.parameters[index]?
      | throw (.defect "a position outside its family")
    let mut inst ← makeStandIn family index #[] real none place
    for name in path do
      let some (.«module» below) ← resolveModuleMember inst name place
        | throw (.waiting s!"the module member `{name}` of a module parameter, in the opaque typing (SP12)")
      inst := below
    return inst

  /-- The environment in which the head and the `where` of an interface are read for a module
  that is known through it: `Self` is the module, and, where `bind` asks for them, the
  parameters of the interface are the arguments of the module's application. -/
  partial def interfaceEnvAt (inst : InstanceId) (interface : DeclarationId) (bind : Bool)
      (place : Span) : CompileM Env := do
    let found ← declaration interface
    let program ← program
    if !bind || (deployedParameters program found).isEmpty then
      return { instanceEnv program found #[] with self? := some (.«module» inst) }
    let some (_, arguments) := (← standInApplications inst place).find? (·.1 == interface)
      | throw (.defect "an interface of a module without its application")
    return { instanceEnv program found arguments with self? := some (.«module» inst) }

  /-- The interface applications of a module instance. Those of a stand-in are evaluated when
  they are first read (SP12): reading them while they are being evaluated is a cycle, and the
  item waits. -/
  partial def standInApplications (inst : InstanceId) (place : Span) :
      CompileM (Array AppliedInterface) := do
    let state ← get
    match state.table.content? inst with
    | some (.«module» (.declared ids known) members) =>
      if (← read).standInArguments.contains inst then
        throw (.waiting "the interfaces of module parameters that are known through each other's static arguments, in the opaque typing (SP12)")
      let some standIn := (state.table.allocatedKey? inst).bind (·.opaqueFor)
        | throw (.defect "interfaces by declaration outside a stand-in")
      let family := standIn.family
      let applications ← withReader
          (fun context => { context with standInArguments := inst :: context.standInArguments }) do
        let mut result : Array AppliedInterface := #[]
        for id in ids do
          let named := known.filter (·.1 == id)
          if !named.isEmpty then
            for (_, names) in named do
              result := result.push (id, ← names.mapM (valueOfName family place))
          else if (deployedParameters state.program (← declaration id)).isEmpty then
            result := result.push (id, #[])
          else if standIn.path.isEmpty then
            throw (.waiting "the bound of a module parameter that the opaque typing has not read (SP12)")
          else
            -- the bound that the interface above writes on the member
            let parent ← standInOf family standIn.index standIn.path.pop place
            let name := standIn.path.back!
            let mut written := false
            for above in ← knownInterfaces parent do
              for (_, member) in ← interfaceMembers #[above] do
                let .member (.moduleMember _ memberName bound) := member.node | continue
                unless memberName.text == name do continue
                for (boundId, boundPath) in ← boundInterfaces { file := member.file } bound do
                  unless boundId == id && !written do continue
                  let env ← interfaceEnvAt parent above true place
                  let (_, values) ← writtenInterface env boundPath
                  result := result.push (id, values)
                  written := true
            unless written do throw (.defect "an interface of a stand-in that nothing writes")
        return result
      modifyResults (·.modifySignatures
        (·.setState inst (.done (.data (.«module» (.ordered applications) members)))))
      return applications
    | some (.«module» interfaces _) | some (.checkingModule interfaces _) => return interfaces.applications
    | _ => throw (.waiting "a module whose members are not evaluated")

  /-- What a conjunct says in a family (SP12), read in an environment that holds stand-ins: a
  bound whose subject is a stand-in of the family gives an application; a bound whose subject
  is a fresh type of one gives a sort; an equation one side of which is such a fresh type and
  the other a type without fresh type or stand-in gives the type of that application. An
  equation between two fresh types gives nothing: they stay distinct. -/
  partial def readConjunct (family : Family) (env : Env) (constraint : Lowered.Constraint) :
      CompileM (Array Finding) := do
    match constraint with
    | .bound _ subject sorts =>
      let value ← evalAny env subject
      let name := nameOfValue (← get) family value
      let mut result := #[]
      match name with
      | .own index path =>
        for sort in sorts do
          let .reference reference := sort | continue
          let (interface, arguments) ← evalInterface env reference
          let state ← get
          result := result.push
            (.application index path interface (arguments.map (nameOfValue state family)))
      | .fresh (.own index path) member arguments =>
        for sort in sorts do
          let .reference reference := sort | continue
          let (interface, _) ← evalInterface env reference
          result := result.push (.sort index path member arguments interface)
      | _ => pure ()
      return result
    | .compare _ .equal left right =>
      let a ← evalAny env left
      let b ← evalAny env right
      let state ← get
      return ((equated state (nameOfValue state family a) (nameOfValue state family b)).map
        fun finding => #[finding]).getD #[]
    | .compare .. => return #[]

  /-- The content of a stand-in (SP12): the members that the interfaces known for it declare,
  and no other. A type member is a fresh type, or the type that an equation gives it; a module
  member is the stand-in below, made when it is read; a natural member is the instance's
  (SP7); a function member or a protocol member is what its interface declares. `found` is
  what the `where`s of its interfaces say of it, beside what the family writes. -/
  partial def standInContent (family : Family) (index : Nat) (path : Array String)
      (real inst : InstanceId) (declared : Array DeclarationId) (found : Written) :
      CompileM InstanceContent := do
    let state ← get
    let program := state.program
    let written := family.written.getD {}
    let here {α : Type} (entries : Array (Nat × Array String × α)) : Array α :=
      entries.filterMap fun (i, p, rest) => if i == index && p == path then some rest else none
    let applications := here written.applications ++ here found.applications
    let mut ids := declared
    for (id, _) in applications do
      unless ids.contains id do ids := ids.push id
    let sorts := here written.sorts ++ here found.sorts
    let opened := here written.opened ++ here found.opened
    let mut members : Array (String × MemberValue) := #[]
    for (member, memberDeclaration) in ← interfaceMembers ids do
      let name := program.nameOf member
      if members.any (·.1 == name) then continue
      match memberDeclaration.node with
      | .member (.typeMember _ _ _ bound) =>
        let declaredSorts ← match bound with
          | some bound => boundSorts { file := memberDeclaration.file } bound
          | none => pure #[]
        let given (arguments : Array FamilyName) : CompileM (Array String) := do
          let interfaces := sorts.filterMap fun (other, at_, sort) =>
            if other == name && at_ == arguments then some sort else none
          return (← closeInterfaces interfaces).1.filterMap (state.sortNames[·]?)
        let openedHere := opened.filterMap fun (other, at_, type) =>
          if other == name then some (at_, type) else none
        if (ownParameters program memberDeclaration).isEmpty then
          match openedHere.find? (·.1.isEmpty) with
          | some (_, type) => members := members.push (name, .type type)
          | none =>
            let mut all := declaredSorts
            for sort in ← given #[] do
              unless all.contains sort do all := all.push sort
            members := members.push (name, .type (.«opaque» inst name #[] all))
        else
          let mut sorted : Array (Array FamilyName × Array String) := #[]
          for (other, at_, _) in sorts do
            if other == name && !sorted.any (·.1 == at_) then
              sorted := sorted.push (at_, ← given at_)
          members := members.push (name, .opaqueType declaredSorts member openedHere sorted)
      | .member (.moduleMember ..) => members := members.push (name, .opaqueModule real)
      | .member (.natMember ..) => members := members.push (name, .fromReceiver real)
      | .member (.defMember ..) | .member (.protocolMember _) =>
        members := members.push (name, .declared)
      | _ => pure ()
    return .«module» (.declared ids applications) members

  /-- The stand-in of a family at a position (SP12): the module instance that a module
  parameter, or a module member reached from it by `path`, stands for in the opaque typing.
  Its key is that of the module of the instance at that place, `real`, with the position; what
  it holds is what is written about it: the interfaces of the bound in place (of the parameter,
  or of the member in the interface of the stand-in `above`), what the family writes at its
  position, and what the `where`s of the interfaces say of it, which is found by rounds, each
  on a copy of the state, and then read once more in the state itself. It is no root and has
  no package. -/
  partial def makeStandIn (family : Family) (index : Nat) (path : Array String)
      (real : InstanceId) (above : Option InstanceId) (place : Span) : CompileM InstanceId := do
    let state ← get
    let program := state.program
    let some realKey := state.table.allocatedKey? real | throw .abandoned
    let key : InstanceKey := { realKey with opaqueFor := some { family, index, path }, owner := none }
    if let some existing := state.table.find? key then
      match state.table.entryAt? existing with
      | some { state := .waiting reason, .. } => throw (.waiting reason)
      | some { state := .failed, .. } => throw .abandoned
      | _ => return existing
    -- the interfaces of the bound in place
    let mut declared : Array DeclarationId := #[]
    match above with
    | none =>
      let reference := ((family.parameters[index]?).map (·.1)).getD default
      let some scope := program.scopes[reference.scope]? | throw .abandoned
      let some parameter := scope.parameters[reference.index]? | throw .abandoned
      if let some bound := parameter.bound then
        declared := (← boundInterfaces { file := scope.file } bound).map (·.1)
    | some parent =>
      let name := path.back!
      for (_, member) in ← interfaceMembers (← knownInterfaces parent) do
        let .member (.moduleMember _ memberName bound) := member.node | continue
        if memberName.text == name then
          for (id, _) in ← boundInterfaces { file := member.file } bound do
            unless declared.contains id do declared := declared.push id
    -- the conjuncts of the interfaces of the stand-ins above that speak of this one
    let mut fromAbove : Array (InstanceId × DeclarationId × Lowered.Constraint × Array String) := #[]
    for depth in [0:path.size] do
      let ancestor ← standInOf family index (path.extract 0 depth) place
      let members := path.extract depth path.size
      for interface in ← knownInterfaces ancestor do
        for constraint in interfaceConstraints state interface do
          fromAbove := fromAbove.push (ancestor, interface, constraint, members)
    let intern : CompileM InstanceId := modifyGetResults fun results =>
      let table := results.signatures
      let results := { results with signatures := default }
      let (table, inst, _) := table.intern key { subject := .ofText "", span := place } none
      (inst, { results with signatures := table })
    let setContent (inst : InstanceId) (content : InstanceContent) : CompileM Unit :=
      modifyResults (·.modifySignatures (·.setState inst (.done (.data content))))
    -- the conjuncts that speak of this stand-in, given what it holds
    let conjuncts (inst : InstanceId) (content : InstanceContent) :
        CompileM (Array (InstanceId × DeclarationId × Lowered.Constraint)) := do
      let .«module» interfaces members := content | return #[]
      let typeMembers := members.filterMap fun
        | (name, .type _) | (name, .opaqueType ..) => some name
        | _ => none
      let ids : Array DeclarationId := match interfaces with
        | .declared ids _ => ids
        | other => other.applications.map (·.1)
      let mut result := fromAbove.filterMap fun (ancestor, interface, constraint, from_) =>
        if speaksOf from_ typeMembers constraint then some (ancestor, interface, constraint) else none
      for interface in ids do
        for constraint in interfaceConstraints (← get) interface do
          if speaksOf #[] typeMembers constraint then
            result := result.push (inst, interface, constraint)
      return result
    -- one reading: the content from what was found, then what the conjuncts say with it
    let reading (inst : InstanceId) (found : Written) (final : Bool) :
        CompileM (Written × Bool) := do
      let content ← standInContent family index path real inst declared found
      setContent inst content
      let known := family.written.getD {}
      let mut next : Written := { opened := found.opened }
      let mut complete := true
      for (owner, interface, constraint) in ← conjuncts inst content do
        let read : CompileM (Array Finding) := do
          let env ← interfaceEnvAt owner interface (mentionsParameter constraint) place
          readConjunct family env constraint
        let findings ← if final then
            try read catch
              | .waiting reason =>
                -- the one limit that stays: a member of a sort of a fresh type is not read yet
                if reason == memberOfFreshType then pure #[] else throw (.waiting reason)
              | other => throw other
          else quietly read #[]
        for finding in findings do
          unless finding.position == (index, path) do continue
          -- an application of an interface of the bound in place whose arguments are not
          -- known by name here is not compared
          if let .application _ _ interface arguments := finding then
            if declared.contains interface &&
                !(known.applications ++ next.applications).any
                  (fun (i, p, id, _) => i == index && p == path && id == interface) then
              -- an interface without parameters has one application, which is known already
              if arguments.isEmpty then continue
              if interfaceHasMember (← get) interface then
                complete := false
                continue
          let (added, read) := Written.add (← get) known next finding
          next := added
          complete := complete && read
      return (next, complete)
    let first ← standInContent family index path real default declared {}
    if (← conjuncts default first).isEmpty then
      let inst ← intern
      setContent inst (← standInContent family index path real inst declared {})
      return inst
    let mut found : Written := {}
    let mut rounds := 0
    let mut settled := false
    while !settled do
      if rounds ≥ roundsOfAReading then
        throw (.waiting "what the interfaces of a module parameter say of it does not settle, in the opaque typing (SP12)")
      rounds := rounds + 1
      match ← onCopy (do reading (← intern) found false) with
      | .ok (next, _) => if next == found then settled := true else found := next
      | .error interrupt => throw interrupt
    let inst ← intern
    -- the family that the rounds start from, and a round that finds what an item writes, say
    -- nothing yet
    let final := family.written.isSome && !(← read).opaqueTrial
    let outcome ← tryCatchThe Interrupt (do return Except.ok (← reading inst found final))
      fun interrupt => pure (.error interrupt)
    match outcome with
    | .ok (last, complete) =>
      if final then
        unless complete do
          modifyResults (·.modifySignatures (·.setState inst (.waiting secondApplication)))
          throw (.waiting secondApplication)
        unless last == found do
          throw (.defect "a stand-in whose last reading finds something else")
      return inst
    | .error (.waiting reason) =>
      modifyResults (·.modifySignatures (·.setState inst (.waiting reason)))
      throw (.waiting reason)
    | .error .abandoned =>
      modifyResults (·.modifySignatures (·.setState inst .failed))
      throw .abandoned
    | .error interrupt => throw interrupt

  /-- Read one implementation from a complete or provisional module, including through
  the opaque parameter view used to elaborate a generic body. -/
  partial def lookupModuleMember (inst : InstanceId) (name : String) (place : Span) :
      CompileM (Option MemberValue) := do
    let result ← resolveModuleMember inst name place
    if result.isSome then observeMember inst place (receiver := true)
    return result

  partial def resolveModuleMember (inst : InstanceId) (name : String) (place : Span) :
      CompileM (Option MemberValue) := do
    let state ← get
    let members : Array (String × MemberValue) ← match state.table.content? inst with
      | some (.«module» _ members) => pure members
      | some (.checkingModule interfaces bindings) => do
        let key := (inst, name)
        if (← read).checkingMembers.contains key then
          refuseRecursion s!"{renderInstance state inst}::{name}" place
        let keyOfModule := state.table.allocatedKey! inst
        let owner ← declaration keyOfModule.declaration
        let .«module» (.«module» _ _ moduleName _ _ _ body) := owner.node
          | throw (.defect "a provisional receiver is not a module")
        let defining := instanceEnv state.program owner keyOfModule.arguments keyOfModule.specification
        withReader (fun ctx => { ctx with checkingMembers := key :: ctx.checkingMembers }) <|
          moduleMemberValues owner moduleName body defining interfaces.applications bindings (some name)
      | _ => throw (.waiting "a member of a module whose members are being formed")
    let found : Option MemberValue := (members.find? (·.1 == name)).map (·.2)
    match found with
    | some (.fromReceiver receiver) => resolveModuleMember receiver name place
    | some (.opaqueModule real) =>
      -- a module member of a stand-in: the stand-in below, at the module that the member is
      -- at the instance (SP12)
      let some standIn := (state.table.allocatedKey? inst).bind (·.opaqueFor)
        | throw (.defect "a module member of a stand-in outside a stand-in")
      let some (.«module» below) ← resolveModuleMember real name place
        | throw (.waiting s!"the module member `{name}` of a module parameter, in the opaque typing (SP12)")
      return some (.«module»
        (← makeStandIn standIn.family standIn.index (standIn.path.push name) below (some inst) place))
    | member => return member

  /-- A member of a static thing at an instance: of a type, from the vocabulary and from TY11;
  of a module instance, from its member table. -/
  partial def memberOfValue (env : Env) (value : StaticValue) (name : String)
      (args : Option (Array Lowered.StaticArgument)) (place : Span) : CompileM Thing := do
    let state ← get
    match value with
    | .«module» inst =>
      let found ← lookupModuleMember inst name place
      let found ← match found with
        | some (.opaqueType sorts declared opened sorted) =>
          -- an application of a type member of a stand-in (SP12): its arguments are bound as
          -- those of any member are (SP5)
          let written ← ownArguments (evalTerm env) declared (args.getD #[]) place
          let values ← written.mapM fun (parameter, value?) => do
            let some value := value?
              | refuse "SP6" place
                  s!"cannot infer `{parameter.name.text}` of `{name}`; write `{name}<{parameter.name.text} = …>`"
            return value
          return .value (.type (← opaqueApplication inst name sorts opened sorted values))
        | other => pure other
      match found with
      | some (.type type) => return .value (.type type)
      | some (.natural number) => return .value (.natural number)
      | some (.«module» other) => return .value (.«module» other)
      | some (.definition id) =>
        let instanceKey := state.table.allocatedKey! inst
        let owner ← declaration instanceKey.declaration
        return .declarations #[(id, args)] (instanceEnv state.program owner instanceKey.arguments).values
      | some (.row _) => return .other "a function"
      | some (.fromReceiver _) => throw (.defect "an unresolved module member projection")
      | some .declared =>
        -- a function member of a stand-in is what its interface declares; the application of
        -- a protocol member of one waits (SP12)
        let interfaces := ((state.table.content? inst).bind (·.moduleInterfaces?)).getD (.ordered #[])
        if let some (_, _, member, _) := declaredMember? state.program interfaces name then
          if member.node matches .member (.protocolMember _) then
            throw (.waiting "a protocol member of a module parameter, in the opaque typing (SP12)")
        return .other "a function"
      | some (.opaqueType ..) => throw (.defect "an opened type member that is still opaque")
      | some (.opaqueModule _) => throw (.defect "a module member of a stand-in that was not made")
      | none =>
        -- a stand-in has the members that the interfaces known for it declare, and no other
        -- (a natural member that it has is the instance's, which may not give it: below)
        if ((state.table.allocatedKey? inst).bind (·.opaqueFor)).isSome then
          let declared := match state.table.content? inst with
            | some (.«module» _ members) => members.any (·.1 == name)
            | _ => false
          unless declared do noMemberOfStandIn inst name place
        -- a module bound to the vocabulary or to an asset has the members that its row or its
        -- asset gives: one that they do not give is not known here
        let instanceKey := state.table.allocatedKey! inst
        if let some owner := state.program.declarations[instanceKey.declaration]? then
          if Names.hasNoBody owner then
            throw (.waiting s!"the member `{name}` of a module bound to the vocabulary or to an asset")
        refuse "SP3" place s!"`{renderInstance state inst}` has no member `{name}`"
    | .type type =>
      match type with
      | .nominal row _ =>
        match (← getVocabulary).type? row with
        | some entry =>
          if let some (_, member) := entry.typeMembers.find? (·.1 == name) then
            return .value (.type member)
          if let some (_, number) := entry.naturalMembers.find? (·.1 == name) then
            return .value (.natural number)
          if ← isSortFunction entry.sorts name then return .other "a function"
          refuse "SP3" place
            s!"`{renderType state type}` has no member `{name}`; its sorts are {", ".intercalate entry.sorts.toList}"
        | none =>
          refuse "SP3" place s!"`{renderType state type}` has no member `{name}`; it has no sort"
      | .seq element (some size) =>
        if hasSort (← getVocabulary) element "Group" then
          if name == "Scalar" then return ← memberOfValue env (.type element) name args place
          if name == "Order" then
            match ← memberOfValue env (.type element) name args place with
            | .value (.natural order) =>
              -- the order of a collection of group elements is the element's order to the
              -- power of its size, within the budget of static evaluation
              return .value (.natural (← withStaticEvaluation
                (staticPower place (pure s!"{renderType state type}::Order") order size (written := false))))
            | other => return other
          if ← isSortFunction #["Group"] name then return .other "a function"
          refuse "SP3" place
            s!"`{renderType state type}` has no member `{name}`; its sorts are Group"
        refuse "SP3" place s!"`{renderType state type}` has no member `{name}`; it has no sort"
      | .«opaque» .. => throw (.waiting memberOfFreshType)
      | _ => refuse "SP3" place s!"`{renderType state type}` has no member `{name}`; it has no sort"
    | .natural number => refuse "SP3" place s!"`{number}` is a natural; it has no member `{name}`"

  /-- Whether a name is a function member of one of these sorts. -/
  partial def isSortFunction (sorts : Array String) (name : String) : CompileM Bool := do
    let state ← get
    for (id, sort) in state.sortNames.toList do
      unless sorts.contains sort do continue
      let some inner := (state.program.declarations[id]?).bind (·.inner) | continue
      if let some (.declaration member) := (state.program.namespaces[inner]?).bind (·.names[name]?) then
        if (state.program.declarations[member]?).any (·.kind == .functionMember) then return true
    return false

  /-- The value of what a path stands for, of the class expected when one is. `text` is what a
  message calls it. -/
  partial def thingValue (env : Env) (thing : Thing) (expected : Option Class) (place : Span)
      (text : CompileM String) (selected : Bool := true) : CompileM StaticValue := do
    match thing with
    | .value value => checkClass value expected place text
    | .runtime localName =>
      if expected == some .type then
        refuse "TY1" place s!"`{← text}` is a run-time value; a type contains no run-time value"
      else
        refuse "TY2" place
          s!"`{← text}` is not a size: `{localName}` is a run-time value; a size is built from static naturals"
    | .other what => refuse "GR5" place s!"`{← text}` is {what}; a static term is a type, a natural or a module"
    | .declarations steps scopes =>
      let some (id, _) := steps.back? | throw .abandoned
      let found ← declaration id
      match found.kind with
      | .alias | .vocabularyType | .specType | .record | .«variant» | .staticName | .«module» =>
        let values ← bindArguments env steps scopes place
        let inst ← formInstance id values { description := "", span := place }
        if selected then observeApplication inst place
        let value ← valueOfInstance id inst
        checkClass value expected place text
      | kind => refuse "GR5" place s!"`{← text}` is {kindWord kind}; a static term is a type, a natural or a module"

  partial def checkClass (value : StaticValue) (expected : Option Class) (place : Span)
      (text : CompileM String) : CompileM StaticValue := do
    match expected, value with
    | some .natural, .type _ => refuse "GR5" place s!"`{← text}` is a type; a natural is expected here"
    | some .natural, .«module» _ => refuse "GR5" place s!"`{← text}` is a module; a natural is expected here"
    | some .type, .natural _ => refuse "GR5" place s!"`{← text}` is a natural; a type is expected here"
    | some .type, .«module» _ => refuse "GR5" place s!"`{← text}` is a module; a type is expected here"
    | some .«module», .type _ => refuse "GR5" place s!"`{← text}` is a type; a module is expected here"
    | some .«module», .natural _ =>
      refuse "GR5" place s!"`{← text}` is a natural; a module is expected here"
    | _, _ => return value

  /-- The static value that an instance stands for. -/
  partial def valueOfInstance (id : DeclarationId) (inst : InstanceId) : CompileM StaticValue := do
    let found ← declaration id
    let content := (← get).table.content? inst
    match found.kind, content with
    | .alias, some (.alias type) => return .type type
    | .vocabularyType, some (.vocabularyType type) => return .type type
    | .record, _ => return .type (.record inst)
    | .«variant», _ => return .type (.«variant» inst)
    | .specType, _ => return .type (.specification inst)
    | .staticName, some (.staticName value) => return .natural value
    | .«module», _ => return .«module» inst
    | _, _ => throw (.waiting "an instance without a value")

  /-- The values that a reference gives the parameters of the declaration it names (SP2, SP5):
  the scopes that the place shares with it at the place's values, then the written arguments of
  each segment, positional then named, to the parameters of the scopes that segment covers. A
  parameter that nothing gives is refused (SP6): in a type or a static position nothing infers
  it. -/
  partial def bindArguments (env : Env)
      (steps : Array (DeclarationId × Option (Array Lowered.StaticArgument)))
      (scopes : StaticEnvironment) (place : Span) :
      CompileM (Array StaticValue) := do
    let some (id, _) := steps.back? | throw .abandoned
    requiredArguments id (← assignArguments env steps scopes place) place

  /-- The values that a reference gives the parameters of the declaration it names, without
  the ones it leaves to inference (SP6). -/
  partial def assignArguments (env : Env)
      (steps : Array (DeclarationId × Option (Array Lowered.StaticArgument)))
      (scopes : StaticEnvironment) (place : Span) :
      CompileM StaticEnvironment := do
    let state ← get
    let program := state.program
    let some (id, _) := steps.back? | throw .abandoned
    let found ← declaration id
    let parameters := deployedParameters program found
    let mut assigned := scopes
    for (reference, _) in parameters do
      if !assigned.contains reference then
        if let some value := env.values[reference]? then
          assigned := assigned.insert reference value
    for (stepId, args?) in steps do
      let some args := args? | continue
      let chain := ((program.declarations[stepId]?).map (·.scopes)).getD #[]
      let visible := parameters.filter fun (ref, _) => chain.contains ref.scope
      assigned ← assignWritten env stepId visible assigned args place
    return assigned

  /-- Bind a written argument list to the deployed parameters visible at this segment.
  A member exposes only its own parameters: its interface arguments are already fixed. -/
  partial def assignWritten (env : Env) (step : DeclarationId)
      (parameters : Array (ParameterRef × StaticParam)) (initial : StaticEnvironment)
      (args : Array Lowered.StaticArgument) (place : Span) : CompileM StaticEnvironment := do
    assignWrittenWith (evalTerm env) step parameters initial args place

  /-- The written arguments of an application of a member, by the member's own parameters in
  their order, and nothing for a parameter that the list leaves out (SP5). -/
  partial def ownArguments {α : Type} (evaluate : Lowered.Expr → Class → CompileM α)
      (member : DeclarationId) (args : Array Lowered.StaticArgument) (place : Span) :
      CompileM (Array (StaticParam × Option α)) := do
    let found ← declaration member
    let own := (deployedParameters (← program) found).filter fun (reference, _) =>
      some reference.scope == found.ownScope
    let assigned ← assignWrittenWith evaluate member own {} args place
    return own.map fun (reference, parameter) => (parameter, assigned[reference]?)

  /-- The same slot assignment for closed values and for classed terms of an open head. -/
  partial def assignWrittenWith {α : Type} (evaluate : Lowered.Expr → Class → CompileM α)
      (step : DeclarationId) (parameters : Array (ParameterRef × StaticParam))
      (initial : Std.HashMap ParameterRef α) (args : Array Lowered.StaticArgument) (place : Span) :
      CompileM (Std.HashMap ParameterRef α) := do
    let program ← program
    let found ← declaration step
    let name := program.nameOf step
    let candidates := parameters.filter fun (reference, _) => !initial.contains reference
    let mut assigned := initial
    let mut position := 0
    let mut numerals := #[]
    let mut used := #[]
    let mut byName := false
    for arg in args do
      let (span, label, term?) ← match arg with
        | .term span label term => pure (span, label, some term)
        | .inferred span label => pure (span, label, none)
        | .spec .. => continue
      if label.isSome then byName := true
      else if byName then
        refuse "SP5" span s!"a positional static argument of `{name}` follows a named one: positional arguments precede named ones"
      let (reference, parameter) ← match label with
        | none =>
          let some next := candidates[position]?
            | refuse "SP5" span s!"`{name}` takes {candidates.size} static arguments here"
          pure next
        | some label =>
          match parameters.find? (·.2.name.text == label) with
          | some next => pure next
          | none =>
            if (specificationParameters program found).any (·.2.name.text == label) then
              refuse "SP11" span s!"`{label}` is a specification-only parameter and cannot be supplied as a deployed argument"
            refuse "SP5" span s!"`{name}` has no static parameter `{label}`"
      if used.contains reference then
        refuse "SP5" span s!"the static argument `{parameter.name.text}` of `{name}` is given twice"
      used := used.push reference
      if label.isNone then position := position + 1
      if let some term := term? then
        let cls ← parameterClass reference
        if label.isNone && cls == .natural && (term matches .number ..) then
          numerals := numerals.push parameter.name.text
        assigned := assigned.insert reference (← evaluate term cls)
    if numerals.size >= 2 then
      let named := ", ".intercalate (numerals.toList.map (s!"{·} = …"))
      refuse "SP5" place
        s!"`{name}` takes the naturals {", ".intercalate (numerals.toList.map (s!"`{·}`"))}: write them by name, `{name}<{named}>`"
    return assigned

  /-- A size: a term over numerals and static naturals with `+ - * / ^`, `log2( )`, `bytes( )`
  and parentheses, evaluated in the naturals (TY2). -/
  partial def evalSize (env : Env) (expr : Lowered.Expr) : CompileM Nat := withStaticEvaluation do
    spendStatic expr.span (sourceText env expr.span)
    match expr with
    | .number _ value => return value
    | .operator _ .add #[left, right] => return (← evalSize env left) + (← evalSize env right)
    | .operator span .subtract #[left, right] =>
      let a ← evalSize env left
      let b ← evalSize env right
      if b <= a then return a - b
      refuse "TY2" span s!"the size `{← sourceText env span}` is {a} - {b} here: a size is a natural"
    | .operator span .multiply #[left, right] =>
      let a ← evalSize env left
      let b ← evalSize env right
      staticProduct span (sourceText env span) a b
    | .operator span .divide #[left, right] =>
      let a ← evalSize env left
      let b ← evalSize env right
      if 1 <= b && a % b == 0 then return a / b
      refuse "TY2" span s!"the size `{← sourceText env span}` is {a} / {b} here: division in a size is exact"
    | .operator span .power #[base, exponent] =>
      let a ← evalSize env base
      let b ← evalSize env exponent
      staticPower span (sourceText env span) a b
    | .call span (.reference _ segments) #[.positional _ argument] none =>
      if segments.isEmpty then throw .abandoned
      if let some operator := segments.findSome? fun (.segment step _ _) => step.sizeOperator? then
        let a ← evalSize env argument
        match operator with
        | .log2 =>
          match powerOfTwo a with
          | some exponent => return exponent
          | none => refuse "TY2" span s!"the size `{← sourceText env span}` is log2({a}) here: log2 takes a power of two"
        | .bytes => return bytesBelow a
      refuse "TY2" span
        s!"`{← sourceText env span}` is a call; a size is built from static naturals and the operators of sizes"
    | .call span (.reference _ segments) .. =>
      if segments.isEmpty then throw .abandoned
      refuse "TY2" span
        s!"`{← sourceText env span}` is a call; a size is built from static naturals and the operators of sizes"
    | .reference reference@(.reference span _) =>
      let thing ← evalReference env reference
      match ← thingValue env thing (some .natural) span (sourceText env span) with
      | .natural value => return value
      | _ => refuse "GR5" span s!"`{← sourceText env span}` is not a natural; a natural is expected here"
    | .local span _ =>
      match ← thingValue env (← localThing env span) (some .natural) span (sourceText env span) with
      | .natural value => return value
      | _ => refuse "GR5" span s!"`{← sourceText env span}` is not a natural; a natural is expected here"
    | .type type =>
      let span := Lowered.Expr.span (.type type)
      refuse "GR5" span s!"`{← sourceText env span}` is a type; a natural is expected here"
    | .repetition span .. =>
      refuse "GR5" span s!"`{← sourceText env span}` is a type; a natural is expected here"
    | .error _ => throw .abandoned
    | other =>
      refuse "TY2" other.span
        s!"`{← sourceText env other.span}` is not a size: a size is built from numerals and static naturals with `+`, `-`, `*`, `/`, `^`, `log2( )` and `bytes( )`"

  /-- A closed type (TY1, TY3). -/
  partial def evalType (env : Env) (type : Lowered.TypeTerm) : CompileM ClosedType :=
      withStaticEvaluation do
    let span := Lowered.Expr.span (.type type)
    spendStatic span (sourceText env span)
    match type with
    | .bool _ => return .bool
    | .nat _ => return .nat
    | .rational _ => return .rational
    | .index _ size => return .index (← evalSize env size)
    | .nonzero _ inner => return .nonzero (← evalType env inner)
    | .sequence _ element size =>
      let elementType ← evalType env element
      match size with
      | some size => return .seq elementType (some (← evalSize env size))
      | none => return .seq elementType none
    | .tuple _ fields names =>
      let mut components := #[]
      for field in fields do components := components.push (← evalType env field)
      return .tuple components names
    | .reference reference@(.reference span _) =>
      let thing ← evalReference env reference
      match ← thingValue env thing (some .type) span (sourceText env span) with
      | .type closed => return closed
      | _ => refuse "GR5" span s!"`{← sourceText env span}` is not a type; a type is expected here"
    | .local span _ =>
      match ← thingValue env (← localThing env span) (some .type) span (sourceText env span) with
      | .type closed => return closed
      | _ => refuse "GR5" span s!"`{← sourceText env span}` is not a type; a type is expected here"
    | .error _ => throw .abandoned

  /-- A static term of a class (GR5). -/
  partial def evalTerm (env : Env) (expr : Lowered.Expr) (cls : Class) : CompileM StaticValue := do
    match cls with
    | .natural => return .natural (← evalSize env expr)
    | .type =>
      match asType expr with
      | some type => return .type (← evalType env type)
      | none => refuse "GR5" expr.span s!"`{← sourceText env expr.span}` is a natural; a type is expected here"
    | .«module» =>
      match expr with
      | .reference reference@(.reference span _) =>
        thingValue env (← evalReference env reference) (some .«module») span (sourceText env span)
      | .local span _ => thingValue env (← localThing env span) (some .«module») span (sourceText env span)
      | .error _ => throw .abandoned
      | _ => refuse "GR5" expr.span s!"`{← sourceText env expr.span}` is not a module; a module is expected here"

  /-- A static term whose class its form gives: a side of a constraint, an argument of a row. -/
  partial def evalAny (env : Env) (expr : Lowered.Expr) : CompileM StaticValue := do
    match expr with
    | .reference reference@(.reference span _) =>
      thingValue env (← evalReference env reference) none span (sourceText env span)
    | .local span _ => thingValue env (← localThing env span) none span (sourceText env span)
    | .type _ | .repetition .. | .list .. | .tuple .. =>
      match asType expr with
      | some type => return .type (← evalType env type)
      | none => return .natural (← evalSize env expr)
    | _ => return .natural (← evalSize env expr)

  /-- An interface named by a bound, at the static arguments the bound writes. The walk of
  names refuses a sort that is not an interface where the bound stands and leaves it without
  steps, so the reference names an interface or is abandoned. -/
  partial def evalInterface (env : Env) (reference : Lowered.Reference) :
      CompileM (DeclarationId × Array StaticValue) := do
    let .reference place _ := reference
    match ← evalReference env reference with
    | .declarations steps scopes =>
      let some (id, _) := steps.back? | throw .abandoned
      let found ← declaration id
      unless found.kind == .interface do
        throw (.defect "a sort of a bound that names no interface")
      let args ← bindArguments env steps scopes place
      observeDeclarationApplication id args place
      return (id, args)
    | _ => throw (.defect "a sort of a bound that names no interface")

  /-- An interface named by a bound as the syntax writes it: lowered first. -/
  partial def writtenInterface (env : Env) (path : Path) : CompileM (DeclarationId × Array StaticValue) := do
    let some reference ← lowerWritten (Names.Written.pathReference env.file path) | throw .abandoned
    evalInterface env reference

  /-- Whether a module instance names an interface at these static arguments (SP3, SP8). -/
  partial def implements (inst : InstanceId) (interface : DeclarationId)
      (args : Array StaticValue) : CompileM Bool := do
    match (← get).table.content? inst with
    | some (.«module» (.declared ids _) _) =>
      -- a stand-in: its arguments are evaluated when they are read (SP12)
      unless ids.contains interface do return false
      -- an interface without parameters has one application
      if (deployedParameters (← program) (← declaration interface)).isEmpty then return args.isEmpty
      return (← standInApplications inst default).any fun (id, values) => id == interface && values == args
    | some (.«module» interfaces _) => return interfaces.applications.any fun (id, values) => id == interface && values == args
    | some (.checkingModule interfaces _) => return interfaces.applications.contains (interface, args)
    | _ =>
      -- a module whose members are being formed names what its declaration's bound names
      let instanceKey := (← get).table.allocatedKey! inst
      let found ← declaration instanceKey.declaration
      let some bound := Names.implementing? found | return false
      let moduleEnv := instanceEnv (← program) found instanceKey.arguments
      for (id, path) in ← boundInterfaces moduleEnv bound do
        if id == interface then
          let (_, values) ← writtenInterface moduleEnv path
          if values == args then return true
      return false

  /-- Whether a value meets one sort of a bound; the text of the failure when it does not. -/
  partial def meetsSort (env : Env) (value : StaticValue) (sort : Lowered.SortTerm) :
      CompileM (Option String) := do
    let state ← get
    match sort with
    | .nat _ => return match value with
      | .natural _ => none
      | _ => some "a natural is expected"
    | .linear _ => return match value with
      | .type _ => none
      | _ => some "a type is expected"
    | .reference reference@(.reference place segments) =>
      if segments.isEmpty then throw .abandoned
      let some (.segment (.declaration interface) _ _) := segments.back? | return none
      match state.sortNames[interface]? with
      | some sortName =>
        match value with
        | .type type =>
          if hasSort (← getVocabulary) type sortName then return none
          return some s!"`{renderType state type}` is not of sort `{sortName}`"
        | _ => return some s!"`{renderValue state value}` is not a type of sort `{sortName}`"
      | none =>
        let (_, args) ← evalInterface env reference
        match value with
        | .«module» inst =>
          if ← implements inst interface args then return none
          -- a stand-in has the interfaces that the opaque typing knows of the parameter, and
          -- not those of the module of the instance (SP12)
          if ((state.table.allocatedKey? inst).bind (·.opaqueFor)).isSome then
            let state ← get
            let known := (← standInApplications inst place).toList.map fun (id, values) =>
              let name := state.program.nameOf id
              if values.isEmpty then name
              else s!"{name}<{", ".intercalate (values.toList.map (renderValue state))}>"
            return some s!"`{renderInstance state inst}` is known through `{" + ".intercalate known}` only in the opaque typing, and not through `{← sourceText env place}`"
          return some s!"`{renderInstance state inst}` does not implement `{← sourceText env place}`"
        | _ => return some s!"`{renderValue state value}` is not a module"

  /-- The bounds of an instance, outermost scope first (SP3). A member call can check just
  the parameters introduced by the member. -/
  partial def checkBounds (env : Env) (found : Declaration) (name : String)
      (ownOnly : Bool := false) (skipMismatch : Bool := false) : CompileM Unit := do
    let state ← get
    let modules ← getModules
    for (reference, parameter) in deployedParameters state.program found do
      if ownOnly && some reference.scope != found.ownScope then continue
      let some value := env.values[reference]? | continue
      let some scope := modules.loweredScope? reference.scope
        | throw (.defect "a scope without its lowered form")
      let bound : Option Lowered.Bound := (scope.bounds[reference.index]?).getD none
      match bound with
      | none =>
        if let .type type := value then
          if isLinear (← get) type then
            if skipMismatch then throw .skipped
            refuse "SP3" parameter.name.span
              s!"`{renderType (← get) type}` is linear; `{parameter.name.text}` of `{name}` takes freely copied data: bound it `linear`"
      | some bound =>
        let scopeEnv := { env with file := (state.program.scopes[reference.scope]?).map (·.file) |>.getD env.file }
        for sort in bound.sorts do
          if let some failure ← meetsSort scopeEnv value sort then
            if skipMismatch then throw .skipped
            refuse "SP3" bound.span
              s!"{failure}, which `{parameter.name.text}` of `{name}` requires"

  /-- Whether a constraint holds at an instance; the text of the failure when it does not
  (SP4). Check specification conjuncts only when closing proof arguments (SP11). -/
  partial def checkConstraint (env : Env) (constraint : Lowered.Constraint) (owner : String)
      (specification : Bool := false) (deferProofArguments : Bool := false) : CompileM (Option String) := do
    let state ← get
    let constraintText ← sourceText env (constraintSpan constraint)
    let failed (here : String) : String :=
      s!"`{owner}` requires `{constraintText}`, which is `{here}` here and does not hold"
    match constraint with
    | .bound _ subject sorts =>
      if (← mentionsSpecParameter subject) != specification then return none
      let value ← evalAny env subject
      for sort in sorts do
        -- A deployed member has no proof arguments. Still check the interface application
        -- itself and every other sort in the bound before deciding applicability.
        let mismatch ← try meetsSort env value sort catch
          | .waiting why => do
            let .reference ref := sort | throw (.waiting why)
            unless deferProofArguments && why == unboundSpecificationParameter &&
                (← mentionsSpecParameter (.reference ref)) do throw (.waiting why)
            pure none
          | other => throw other
        if let some mismatch := mismatch then
          -- a stand-in has the interfaces that the opaque typing knows, which the mismatch names
          if let .«module» inst := value then
            if ((state.table.allocatedKey? inst).bind (·.opaqueFor)).isSome then
              return some s!"`{owner}` requires `{constraintText}`: {mismatch}"
          return some (failed s!"{renderValue state value}: {← sourceText env (sortSpan sort)}")
      return none
    | .compare span operator left right =>
      if ((← mentionsSpecParameter left) || (← mentionsSpecParameter right)) != specification then return none
      let a ← evalAny env left
      let b ← evalAny env right
      let holds : Option Bool := match a, b with
        | .natural x, .natural y => some (match operator with
          | .equal => x == y | .notEqual => x != y | .less => x < y | .lessEqual => x <= y
          | .greater => x > y | .greaterEqual => x >= y | _ => false)
        | .type x, .type y => match operator with
          | .equal => some (x == y) | .notEqual => some (x != y) | _ => none
        | .«module» x, .«module» y => match operator with
          | .equal => some (x == y) | .notEqual => some (x != y) | _ => none
        | _, _ => none
      match holds with
      | some true => return none
      | some false =>
        -- a type member of a module parameter is a type of its own in the opaque typing (SP12)
        let fresh := match a, b with
          | .type (.«opaque» ..), .type (.«opaque» ..) =>
            ": two type members of module parameters are distinct in the opaque typing"
          | .type (.«opaque» ..), _ | _, .type (.«opaque» ..) =>
            ": a type member of a module parameter is no other type in the opaque typing, unless an equation in scope gives it"
          | _, _ => ""
        return some (failed s!"{renderValue state a}{compareText operator}{renderValue state b}" ++ fresh)
      | none =>
        refuse "GR5" span
          s!"`{constraintText}` compares {renderValue state a} and {renderValue state b}: a constraint compares two sizes or two types"

  /-- The `where` constraints of the scopes of an instance, outermost first (SP4). At a default
  instance a constraint that does not hold skips the instance (SP7). -/
  partial def checkWheres (env : Env) (found : Declaration) (owner : String) (isDefault : Bool)
      (skip : Lowered.Constraint → CompileM Bool) (specification : Bool := false)
      (ownOnly : Bool := false) (deferProofArguments : Bool := false) : CompileM Unit := do
    let modules ← getModules
    let program ← program
    let scopes := if ownOnly then found.ownScope.toArray else found.scopes
    for scope in scopes do
      let some lowered := modules.loweredScope? scope | continue
      let scopeEnv := { env with file := (program.scopes[scope]?).map (·.file) |>.getD env.file }
      for constraint in lowered.constraints do
        if ← skip constraint then continue
        -- a constraint that cannot be evaluated here (it reads a member that a later layer
        -- gives) is not taken to hold: the instance waits for it (SP4)
        let outcome ← try checkConstraint scopeEnv constraint owner specification deferProofArguments
          catch failure => match failure with
            | .waiting reason => throw (.waiting s!"a constraint of its `where`: {reason}")
            | other => throw other
        if let some message := outcome then
          if isDefault then throw .skipped
          refuse "SP4" (constraintSpan constraint) message

  /-- The instance of a declaration at values, made once (SP7). -/
  partial def instantiate (id : DeclarationId) (values : Array StaticValue) (requested : Frame)
      (demand : InstanceDemand := .required) (specification : Array Nat := #[])
      (owner : Option InstanceId := none) : CompileM InstanceId := do
    let inst ← formInstance id values requested demand specification owner
    if demand == .required then observeApplication inst requested.span
    return inst

  /-- Form a signature without making the scheduler's enumeration an external member use. -/
  partial def formInstance (id : DeclarationId) (values : Array StaticValue) (requested : Frame)
      (demand : InstanceDemand := .required) (specification : Array Nat := #[])
      (owner : Option InstanceId := none) : CompileM InstanceId := do
    let isDefault := demand != .required
    let key : InstanceKey := { declaration := id, arguments := values, specification, owner }
    let description ← describeInstance id values specification owner
    let frame : ChainFrame :=
      { subject := .ofText (if demand == .defaultRoot then s!"default instance `{description}`" else description)
        span := requested.span }
    -- the request for the signature: entered in progress when it is new, and recorded with the
    -- request that makes it
    let requester ← currentRequest?
    let (inst, isNew) ← modifyGetResults fun results =>
      let table := results.signatures
      let results := { results with signatures := default }
      let (table, inst, isNew) := table.intern key frame requester
      let results := { results with signatures := table }
      let results := if isNew && demand == .defaultRoot then
        { results with defaultInstances := results.defaultInstances.insert inst } else results
      let results := match requester with
        | some requester => results.addRequest requester ⟨.signature, inst⟩
        | none => results
      ((inst, isNew), results)
    unless isNew do
      let found : Option (QueryState Typed.Signature) :=
        ((← getResults).signatures.entryAt? inst).map (·.state)
      let demand := modifyResults fun results =>
        { results.modifySignatures (·.reenter inst frame requester) with
          defaultInstances := results.defaultInstances.erase inst }
      match found with
      | some (.done (.data (.waits _ true))) => if isDefault then return inst else demand
      | some (.done _) => useQueryReads ⟨.signature, inst⟩; return inst
      | some .inProgress => refuseRecursion description requested.span
      | some (.exhausted exhaustion) => throw (.exhausted exhaustion)
      | some .skipped =>
        if isDefault then
          useQueryReads ⟨.signature, inst⟩
          throw .skipped
        demand
      | _ => throw .abandoned
    -- a request deeper than the budget of the chain is not computed: it is exhausted (SP10)
    if ← beyondDepth then
      let exhaustion ← logExhaustion .instantiationDepth frame
      modifyResults (·.modifySignatures (·.setState inst (.exhausted exhaustion)))
      throw (.exhausted exhaustion)
    try
      withRequest ⟨.signature, inst⟩ do
        let content ← instanceContent id inst values demand specification owner
        modifyResults (·.modifySignatures (·.setState inst (.done (.data content))))
        checkAppliedMember id inst values specification content
      return inst
    catch failure =>
      match failure with
      | .waiting reason =>
        modifyResults (·.modifySignatures (·.setState inst (.done (.data (.waits reason)))))
        return inst
      | .exhausted exhaustion =>
        modifyResults (·.modifySignatures (·.setState inst (.exhausted exhaustion)))
        throw (.exhausted exhaustion)
      | .skipped =>
        -- nothing is refused and nothing is logged, so the entry is not a failed one
        modifyResults (·.modifySignatures (·.setState inst .skipped))
        throw .skipped
      | other =>
        modifyResults (·.modifySignatures (·.setState inst .failed))
        throw other

  /-- What an instance holds: bounds and `where` first, then the types of its signature, read
  from its lowered declaration. -/
  partial def instanceContent (id : DeclarationId) (inst : InstanceId)
      (values : Array StaticValue) (demand : InstanceDemand) (specification : Array Nat := #[])
      (owner : Option InstanceId := none) : CompileM InstanceContent := do
    let program ← program
    let found ← declaration id
    let content := (((← getModules).lowered? id).map (·.content)).getD (.unlowered #[])
    let env := { instanceEnv program found values specification with
      self? := owner.map StaticValue.module }
    let name := program.nameOf id
    match found.node with
    | .typeDecl (.type _ _ _ _ (.primitive _)) | .«module» (.«module» _ _ _ _ _ _ (.primitive _))
    | .«module» (.«module» _ _ _ _ _ _ (.asset _)) => checkBindings id
    | _ => pure ()
    checkBounds env found name (skipMismatch := demand matches .candidate _)
    checkWheres env found name (demand != .required) (hostDefinition env found)
    let optional (type : Lowered.TypeTerm) : CompileM (Option ClosedType) := do
      try return some (← evalType env type)
      catch failure => match failure with
        | .waiting _ => return none
        | other => throw other
    let parameters (head : Lowered.FunctionHead) : CompileM (Array (String × Option ClosedType)) :=
      head.parameters.mapM fun parameter => do return (parameter.binder.name, ← optional parameter.type)
    match found.node, content with
    | .typeDecl (.type _ _ _ _ (.type _)), .alias type => return .alias (← evalType env type)
    | .typeDecl (.type _ _ _ _ (.primitive _)), .vocabularyType row arguments =>
      let mut args := #[]
      for arg in arguments do
        match arg with
        | .term _ _ term => args := args.push (← evalAny env term)
        | _ => pure ()
      return .vocabularyType (.nominal row args)
    | .typeDecl (.specType ..), _ => return .unevaluated
    | .struct node, .record _ fields =>
      let mut evaluated := #[]
      for (fieldName, type) in fields do evaluated := evaluated.push (fieldName.text, ← evalType env type)
      return .record node.linear evaluated
    | .enum _, .«variant» alternatives =>
      let mut evaluated := #[]
      for (alternativeName, types) in alternatives do
        let mut payload := #[]
        for type in types do payload := payload.push (← evalType env type)
        evaluated := evaluated.push (alternativeName.text, payload)
      return .«variant» evaluated
    | .«def» _, .function head _ =>
      -- the parameters first, then the result, in the order of the text
      let evaluated ← parameters head
      let result ← match head.result with
        | some type => optional type
        | none => pure (some ClosedType.unit)
      return .signature evaluated result
    | .oracleDef node, _ =>
      -- an oracle function is not lowered: its parameter types are lowered as written
      let types ← lowerWritten (node.params.mapM fun param => Names.Written.typeTerm env.file param.type)
      let parameters ← (node.params.zip types).mapM fun (param, type) => do
        return (param.name.text, ← optional type)
      return .signature parameters none
    | .relation _, .function head _ | .law _, .function head _ | .member (.lawMember _), .function head _ =>
      return .signature (← parameters head) (some .bool)
    | .protocol _, .protocol head _ _ =>
      let ports ← head.ports.mapM fun port => do return (port.binder.name, ← optional port.type)
      let results ← head.results.mapM fun result => do return (result.name.text, ← optional result.type)
      return .protocol ports results
    | .staticName _, .staticName value => return .staticName (← evalSize env value)
    | .«module» node, _ =>
      let content ← moduleContent inst found node env demand
      if let .«module» (.concrete apps bindings) members := content then
        checkFormedMembers inst found env apps bindings members
      return content
    | _, _ => return .unevaluated

  /-- Whether a constraint of a module without a body defines one of its members (`Member == T`,
  SP4); it is then no condition. -/
  partial def hostDefinition (_env : Env) (found : Declaration) (constraint : Lowered.Constraint) :
      CompileM Bool := do
    unless found.kind == .«module» && Names.hasNoBody found do return false
    let .compare _ .equal (.reference (.reference _ segments)) _ := constraint | return false
    match segments.toList.map fun (.segment step _ _) => step with
    | [.declaration _, .member _ _] => return true
    | _ => return false

  /-- Build the module's values and discharge the interface conditions that can read
  them through `Self`. An ineligible SP7 default skips before committing an SP8 owner. -/
  partial def moduleContent (inst : InstanceId) (found : Declaration)
      (node : Module) (env : Env) (demand : InstanceDemand) : CompileM InstanceContent := do
    let isDefault := demand != .required
    let state ← get
    let .«module» _ _ moduleName _ bound _ body := node
    let concrete : Bool := (realInstance state inst).run' {}
    let mut written : Array (AppliedInterface × Path) := #[]
    let mut seen : Std.HashSet AppliedInterface := {}
    if let some bound := bound then
      for sort in bound.sorts do
        if let .path path := sort then
          let app ← writtenInterface env path
          if state.sortNames.contains app.1 then
            refuse "SP3" path.span s!"`{moduleName.text}` names the sort `{state.program.nameOf app.1}`: only the vocabulary implements a sort"
          if concrete then
            if seen.contains app then continue
            seen := seen.insert app
          written := written.push (app, path)
    let applications := written.map Prod.fst
    let (bindings, conflict) ← bindModuleMembers written
    let conflict := if concrete then conflict else none
    let reject (c : MemberConflict) : CompileM Unit := do
      refuse "SP8" moduleName.span (c.message (← get) moduleName.text)
    let constrained := applications.any fun app => !(interfaceConstraints state app.1).isEmpty
    let interfaces := if concrete then ModuleInterfaces.concrete applications bindings else .ordered applications
    let complete := do
      let members ← moduleMemberValues found moduleName body env applications bindings
      return InstanceContent.«module» interfaces members
    let check (receiver : InstanceContent) (mode : InstanceDemand) := do
      modifyResults (·.modifySignatures (·.setState inst (.done (.data receiver))))
      moduleConditions inst moduleName.text applications mode
    if let .candidate required := demand then
      unless required.all applications.contains do
        -- Formation historically allocated the keys of members and interface conditions
        -- before testing the requested bound. Preserve those numbers for later packages.
        discard <| prepareModuleMembers do
          check (← complete) .required
          return none
        throw .skipped
    let decideEligibility := isDefault && (constrained || demand matches .candidate _)
    if let some c := conflict then
      unless decideEligibility do reject c
    if decideEligibility then
      try
        return ← withModuleConditions do
          -- A predicate can instantiate a member family at values that violate its
          -- contract. If the predicate excludes this default, only its truth is needed.
          let checkInTrial := constrained && bindings.entries.any fun binding =>
            let member := state.program.declarations[binding.declaration]!
            member.node matches .member (.typeMember _ _ (some _) (some _)) |
              .member (.protocolMember { staticParams := some _, .. })
          let prepared ← prepareModuleMembers do
            let content ← complete
            if checkInTrial then check content demand
            return some content
          if let some content := prepared then
            unless checkInTrial do check content demand
            if let some c := conflict then reject c
            return content
          -- A dependency computed with a provisional Self may have crossed this very
          -- instance. It cannot satisfy the actual formation or discharge its conditions.
          checkIsolatedConditions (reserveKeys := true) do
            check (.checkingModule interfaces bindings) demand
            if let some c := conflict then reject c
          let content ← complete
          check content demand
          return content
      catch
        | .waiting reason => return .waits reason true
        | failure => throw failure
    let content ← complete
    unless applications.isEmpty do
      if constrained then withModuleConditions (check content demand) else check content demand
    return content

  /-- The values defined by a suite or supplied by its binding. During default eligibility
  only the member requested through Self is read. Completed modules materialize every member. -/
  partial def moduleMemberValues (found : Declaration) (moduleName : Syntax.Name)
      (body : ModuleBody) (env : Env) (interfaces : Array AppliedInterface)
      (bindings : ModuleMemberBindings) (onlyMember : Option String := none) :
      CompileM (Array (String × MemberValue)) := do
    let state ← get
    let program := state.program
    let name := moduleName.text
    let mut members : Array (String × MemberValue) := #[]
    -- the members that its `where` defines, for a module without a body
    if Names.hasNoBody found then
      if let some lowered := found.ownScope.bind ((← getModules).loweredScope? ·) then
        for constraint in lowered.constraints do
          if let .compare _ .equal (.reference (.reference _ segments)) right := constraint then
            if ← hostDefinition env found constraint then
              let memberName := match segments.back? with
                | some (.segment (.member member _) _ _) => member
                | _ => ""
              if onlyMember.any (· != memberName) then continue
              match ← evalAny env right with
              | .type type => members := members.push (memberName, .type type)
              | .natural value => members := members.push (memberName, .natural value)
              | .«module» other => members := members.push (memberName, .«module» other)
    if onlyMember.any (fun sought => members.any (·.1 == sought)) then return members
    let selected := match onlyMember with
      | some sought => (bindings.find? sought).toList.toArray
      | none => bindings.entries
    match body with
    | .primitive primitive =>
      let row := primitive.row.content
      let catalogue := (← getVocabulary).module? row
      if let some entry := catalogue then
        if let some implemented := entry.implements then
          let named := interfaces.map fun (interface, _) => qualifiedName program interface
          unless named.contains implemented do
            refuse "SP8" moduleName.span
              s!"`{name}` is bound to the row `{row}`, which implements `{implemented}`, not `{", ".intercalate named.toList}`"
        for (memberName, type) in entry.typeMembers do
          if onlyMember.all (· == memberName) then members := members.push (memberName, .type type)
        for (memberName, value) in entry.naturalMembers do
          if onlyMember.all (· == memberName) then members := members.push (memberName, .natural value)
      for binding in selected do
        unless (← declaration binding.declaration).kind == .functionMember do continue
        let name := program.nameOf binding.declaration
        let primitive := match catalogue with
          | some entry => (entry.standardFunctions.lookup name).getD s!"{row}.{name}"
          | none => if bindings.functionCounts[binding.application]! == 1 then row else s!"{row}.{name}"
        members := members.push (name, .row primitive)
      return members
    | .asset _ => return members
    | .suite _ =>
      let inner := found.inner.getD found.namespace
      let names := ((program.namespaces[inner]?).map (·.names)).getD {}
      for binding in selected do
        let (interface, args) := interfaces[binding.application]!
        let memberDeclaration ← declaration binding.declaration
        if memberDeclaration.kind == .lawMember then continue
        let memberName := program.nameOf binding.declaration
        let interfaceDeclaration ← declaration interface
        let interfaceName := program.nameOf interface
        let some (Binding.declaration definition) := names[memberName]?
          | refuse "SP8" moduleName.span s!"`{name}` does not define `{memberName}` of `{interfaceName}`"
        let definitionDeclaration ← declaration definition
        let site := ((definitionDeclaration.name.map (·.span)).getD moduleName.span)
        let memberParameters := ((memberDeclaration.ownScope.bind fun scope =>
          program.scopes[scope]?).map (·.parameters.size)).getD 0
        let definitionParameters := ((definitionDeclaration.ownScope.bind fun scope =>
          program.scopes[scope]?).map (·.parameters.size)).getD 0
        let wrong (what : String) : CompileM Unit :=
          refuse "SP8" site s!"`{name}` defines `{memberName}` of `{interfaceName}`, {what}, as {kindWord definitionDeclaration.kind}"
        match memberDeclaration.kind with
        | .typeMember =>
          unless [DeclarationKind.alias, .vocabularyType, .record, .«variant», .specType].contains
              definitionDeclaration.kind do wrong "a type member"
          unless memberParameters == definitionParameters do
            refuse "SP8" site s!"`{name}::{memberName}` has {definitionParameters} static parameters; `{interfaceName}` declares {memberParameters}"
          if memberParameters == 0 then
            let value ← thingValue env (.declarations #[(definition, none)] {}) (some .type) site (pure memberName) (selected := false)
            match value with
            | .type type => members := members.push (memberName, .type type)
            | _ => pure ()
          else members := members.push (memberName, .definition definition)
        | .naturalMember =>
          unless definitionDeclaration.kind == .staticName do wrong "a natural member"
          match ← thingValue env (.declarations #[(definition, none)] {}) (some .natural) site (pure memberName) (selected := false) with
          | .natural value => members := members.push (memberName, .natural value)
          | _ => pure ()
        | .moduleMember =>
          let value ← match definitionDeclaration.node with
            | .moduleMember moduleNode =>
              let term ← lowerWritten (Names.Written.pathExpr env.file moduleNode.path.span moduleNode.path)
              evalTerm env term .«module»
            | .«module» _ => thingValue env (.declarations #[(definition, none)] {}) (some .«module») site (pure memberName) (selected := false)
            | _ => do wrong "a module member"; throw .abandoned
          if let .«module» other := value then
            if let .member (.moduleMember _ _ memberBound) := memberDeclaration.node then
              let memberEnv : Env := { file := memberDeclaration.file, values := (instanceEnv program interfaceDeclaration args).values }
              for (required, path) in ← boundInterfaces memberEnv memberBound do
                let (_, args) ← writtenInterface memberEnv path
                unless ← implements other required args do
                  refuse "SP8" site s!"`{name}::{memberName}` is `{renderInstance (← get) other}`, which does not implement `{program.nameOf required}`"
            members := members.push (memberName, .«module» other)
        | .functionMember =>
          match definitionDeclaration.node, memberDeclaration.node with
          | .memberDef definitionNode, .member (.defMember _ modifier _ _ params _ _) =>
            let memberSpec := match modifier with
              | some (.spec _) => true
              | _ => false
            if memberSpec && !definitionNode.spec then
              refuse "SP8" site s!"`{interfaceName}` declares `{memberName}` as a `spec def`: write `spec def {memberName}(…)`"
            if !memberSpec && definitionNode.spec then
              refuse "SP8" site s!"`{interfaceName}` declares `{memberName}` as a `def`: `{name}` defines it as deployed code, not as a `spec def`"
            unless definitionNode.params.size == params.size do
              refuse "SP8" site s!"`{name}::{memberName}` has {definitionNode.params.size} binders; `{interfaceName}` declares {params.size} parameters"
          | _, _ =>
            refuse "SP8" site s!"`{name}` defines the function `{memberName}` of `{interfaceName}` by its binders: `def {memberName}(x…)`"
          members := members.push (memberName, .definition definition)
        | .protocolMember =>
          unless definitionDeclaration.kind == .protocol do wrong "a protocol member"
          members := members.push (memberName, .definition definition)
        | _ => pure ()
      if onlyMember.isSome then return members
      for member in (state.members[inner]?).getD #[] do
        let memberDeclaration ← declaration member
        let memberName := program.nameOf member
        if (memberDeclaration.kind == .functionDefinition || memberDeclaration.kind == .moduleDefinition)
            && !((bindings.find? memberName).any fun b =>
              (program.declarations[b.declaration]?).any (·.kind != .lawMember)) then
          let interfaceNames := ", ".intercalate (interfaces.toList.map fun (i, _) => program.nameOf i)
          refuse "SP8" ((memberDeclaration.name.map (·.span)).getD moduleName.span)
            (if interfaces.isEmpty then s!"`{name}` defines `{memberName}` as a member, and implements no interface"
            else s!"`{name}` defines `{memberName}`, which `{interfaceNames}` does not have")
      return members

  /-- A realized type member owes each written bound. Sort identity comes from name
  resolution and the vocabulary, including the derived Group sort of sized collections. -/
  partial def checkMemberType (member : Declaration) (type : ClosedType)
      (site : Span) (label : String) : CompileM Unit := do
    let .member (.typeMember _ _ _ (some bound)) := member.node | return
    let state ← get
    for sort in bound.sorts do
      match sort with
      | .linear _ => pure ()
      | .nat _ => refuse "SP8" site s!"{label}: a type cannot satisfy the bound `nat`"
      | .path path =>
        let steps ← stepsOf { file := member.file } path
        let some { step := .declaration id, .. } := steps.back?
          | refuse "SP8" site s!"{label}: the bound of a type must name a sort"
        let some sortName := state.sortNames[id]?
          | refuse "SP8" site s!"{label}: `{state.program.nameOf id}` is not a type sort"
        -- The vocabulary sorts are parameterless declarations in zkc::algebra.
        if steps.any (·.staticArgs.isSome) then
          refuse "SP8" path.span s!"{label}: the sort `{sortName}` takes no static arguments"
        unless hasSort (← getVocabulary) type sortName do
          refuse "SP8" site s!"{label}: `{renderType state type}` is not of sort `{sortName}`"

  /-- Compare the two source heads in their respective scopes. In particular types
  of both inputs and outputs must be equal; widening belongs to an application. -/
  partial def checkProtocolHead (member definition : DeclarationId)
      (expectedEnv actualEnv : Env) (site : Span) (label : String) : CompileM Unit := ProtocolHead.check do
    let modules ← getModules
    let program := modules.program
    let require := ProtocolHead.requireEqual site label
    let head (id : DeclarationId) : CompileM Lowered.ProtocolHead := do
      let some (Lowered.Content.protocol head ..) := (modules.lowered? id).map (·.content)
        | throw (.defect "missing lowered protocol head")
      pure head
    let expected ← head member
    let actual ← head definition
    let wrong (part : String) : CompileM Unit := refuse "SP8" site s!"{label}: the {part} differs"
    unless expected.roster == actual.roster do wrong "role roster"
    unless expected.specification == actual.specification do wrong "specification modifier"
    let scope (id : DeclarationId) := program.declarations[id]!.ownScope
    let evaluation : ProtocolHead.Evaluation := {
      asType, interface := evalInterface, text := sourceText
      arguments := fun id args span => do
        let params := deployedParameters program (← declaration id)
        let assigned ← assignWrittenWith (fun e cls => pure (e, cls)) id params {} args span
        requiredArguments id assigned span
      value := fun env expr cls => match cls with
        | some cls => evalTerm env expr cls
        | none => evalAny env expr }
    let left : ProtocolHead.Side := ⟨expectedEnv, scope member⟩
    let right : ProtocolHead.Side := ⟨actualEnv, scope definition⟩
    let sameSorts := ProtocolHead.sameSorts evaluation left right
    let sameTerm := ProtocolHead.sameTerm evaluation left right
    let params (id : DeclarationId) :=
      ((scope id >>= (program.scopes[·]?)).map (·.parameters)).getD #[]
    let lowered (id : DeclarationId) := scope id >>= modules.loweredScope?
    let expectedParams := params member
    let actualParams := params definition
    unless expectedParams.size == actualParams.size do wrong "static parameter count"
    let bounds (id : DeclarationId) := ((lowered id).map (·.bounds)).getD #[]
    for i in [:expectedParams.size] do
      let a := expectedParams[i]!
      let b := actualParams[i]!
      unless a.name.text == b.name.text && a.spec == b.spec do wrong "static parameter"
      let sorts (id : DeclarationId) := (((bounds id)[i]?.join).map (·.sorts)).getD #[]
      require s!"bound of `{a.name.text}`" (sameSorts (sorts member) (sorts definition))
    let sameType (a b : Lowered.TypeTerm) :=
      sameTerm (.type a) (.type b) (some .type)
    unless expected.ports.size == actual.ports.size do wrong "port count"
    for (a, b) in expected.ports.zip actual.ports do
      unless a.binder.name == b.binder.name && a.specification == b.specification &&
          a.isPrivate == b.isPrivate && a.holders == b.holders && a.readers == b.readers do
        wrong s!"port `{a.binder.name}`"
      require s!"port `{a.binder.name}`" (sameType a.type b.type)
    unless expected.results.size == actual.results.size do wrong "result count"
    for (a, b) in expected.results.zip actual.results do
      unless a.name.text == b.name.text && a.holders == b.holders && a.readers == b.readers do
        wrong s!"result `{a.name.text}`"
      require s!"result `{a.name.text}`" (sameType a.type b.type)
    let constraints (id : DeclarationId) := ((lowered id).map (·.constraints)).getD #[]
    let expectedWhere := constraints member
    let actualWhere := constraints definition
    unless expectedWhere.size == actualWhere.size do wrong "where clause"
    for (a, b) in expectedWhere.zip actualWhere do
      match a, b with
      | .compare _ op x y, .compare _ op' x' y' =>
        unless op == op' do wrong "where clause"
        require "where clause" (sameTerm x x' none)
        require "where clause" (sameTerm y y' none)
      | .bound _ x sorts, .bound _ y sorts' =>
        require "where clause" (sameTerm x y none)
        require "where clause" (sameSorts sorts sorts')
      | _, _ => wrong "where clause"

  /-- The completed table supplies Self, including members declared after the protocol.
  Optional defaults get here only after passing their eligibility and ownership checks. -/
  partial def checkFormedMembers (inst : InstanceId) (owner : Declaration) (env : Env)
      (apps : Array AppliedInterface) (bindings : ModuleMemberBindings)
      (members : Array (String × MemberValue)) : CompileM Unit := do
    let program ← program
    let definitions := program.namespaces[owner.inner.getD owner.namespace]!.names
    for (name, value) in members do
      let some binding := bindings.find? name | continue
      let member ← declaration binding.declaration
      unless (member.node matches .member (.typeMember _ _ _ (some _)) | .member (.protocolMember _)) do
        continue
      let (interface, args) := apps[binding.application]!
      let label := s!"`{owner.name.get!.text}::{name}` for `{program.nameOf interface}::{name}`"
      let site := ((do
        let .declaration id ← definitions[name]? | none
        program.declarations[id]?.bind (·.name)) <|> owner.name).get!.span
      match member.node, value with
      | .member (.typeMember _ _ _ (some _)), .type type => checkMemberType member type site label
      | .member (.protocolMember _), .definition id =>
        let expected := instanceEnv program member args
        checkIsolatedConditions do
          checkProtocolHead binding.declaration id { expected with self? := some (.«module» inst) }
            { env with self? := some (.«module» inst) } site label
      | _, _ => pure ()

  /-- A parameterized associated type or protocol has no single closed value at module
  formation. Check each realized signature, including a path directly to its definition. -/
  partial def checkAppliedMember (id : DeclarationId) (inst : InstanceId)
      (values : Array StaticValue) (specification : Array Nat) (content : InstanceContent) :
      CompileM Unit := do
    let state ← get
    let program := state.program
    let found := program.declarations[id]!
    unless found.kind == .protocol ||
        [.alias, .vocabularyType, .record, .«variant», .specType].contains found.kind do return
    let some own := found.ownScope >>= (program.scopes[·]?) | return
    if own.parameters.isEmpty then return
    if content matches .waits .. then return
    let ns := program.namespaces[found.namespace]!
    let owner := program.declarations[ns.owner]!
    let some bound := Names.implementing? owner | return
    let name := program.nameOf id
    let env := instanceEnv program found values specification
    for (interface, _) in ← boundInterfaces { file := owner.file } bound do
      let inner := program.declarations[interface]!.inner.getD 0
      let some (.declaration memberId) := program.namespaces[inner]!.names[name]? | continue
      let member := program.declarations[memberId]!
      unless (member.node matches .member (.typeMember _ _ _ (some _)) | .member (.protocolMember _)) do
        continue
      let ownerArgs := values.extract 0 (deployedParameters program owner).size
      if let some receiver := state.table.find? { declaration := ns.owner, arguments := ownerArgs } then
        if state.table.content? receiver matches some (.checkingModule ..) then
          -- This signature is discarded with the isolated eligibility trial. A selected
          -- module evaluates the predicate again with the completed receiver.
          return
      let concrete : Bool := (realInstance state inst).run' {}
      unless concrete do return
      let label := s!"`{program.nameOf ns.owner}::{name}` for `{program.nameOf interface}::{name}`"
      let site := found.name.get!.span
      match member.node with
      | .member (.typeMember _ _ _ (some _)) =>
        if found.kind == .protocol then return -- formation diagnoses the member kind
        let .type type ← valueOfInstance id inst | throw (.defect "expected a realized type member")
        checkMemberType member type site label
      | .member (.protocolMember _) =>
        unless found.kind == .protocol do return
        checkIsolatedConditions do
          let receiver ← formInstance ns.owner ownerArgs ⟨"", site⟩
          if let some (.waits why _) := (← get).table.content? receiver then throw (.waiting why)
          let some (.«module» interfaces _) := (← get).table.content? receiver
            | throw (.waiting "the implementing module of a protocol member")
          let some (_, required, decl, args) := declaredMember? program interfaces name
            | throw (.defect "missing protocol member of a formed module")
          let mut expected := instanceEnv program decl args
          -- Only corresponding member binders travel between the two scopes. A
          -- specification parameter of the module has no positional slot in the interface.
          if let (some left, some right) := (decl.ownScope, found.ownScope) then
            for i in [:own.parameters.size] do
              if let some value := env.values[(⟨right, i⟩ : ParameterRef)]? then
                expected := { expected with values := expected.values.insert ⟨left, i⟩ value }
          checkProtocolHead required id { expected with self? := some (.«module» receiver) }
            { env with self? := some (.«module» receiver) } site label
          return
      | _ => pure ()

  /-- The conditions that the interfaces of a module instance put on it: the bounds of their
  parameters and their `where` (SP3, SP4). -/
  partial def moduleConditions (inst : InstanceId) (moduleName : String)
      (interfaces : Array AppliedInterface) (demand : InstanceDemand) : CompileM Unit := do
    let state ← get
    let program := state.program
    for (interface, args) in interfaces do
      let interfaceDeclaration ← declaration interface
      let interfaceEnv : Env :=
        { instanceEnv program interfaceDeclaration args with self? := some (.«module» inst) }
      checkBounds interfaceEnv interfaceDeclaration (program.nameOf interface)
        (skipMismatch := demand matches .candidate _)
      for constraint in interfaceConstraints state interface do
        -- a constraint of an interface that cannot be evaluated here is not taken to hold:
        -- the module instance waits for it (SP4)
        let outcome ← try checkConstraint interfaceEnv constraint moduleName
          catch failure => match failure with
            | .waiting reason => throw (.waiting s!"a constraint of `{program.nameOf interface}`: {reason}")
            | other => throw other
        if let some message := outcome then
          if demand != .required then throw .skipped
          refuse "SP4" (constraintSpan constraint) message
end

/-- The interface of a module instance that declares a member, the member with its
declaration, and the interface's static arguments; none when no interface of the instance
declares the name. The arguments of a stand-in are evaluated here when the interface has
parameters (SP12). -/
def memberDeclaration? (inst : InstanceId) (name : String) (place : Span) :
    CompileM (Option (DeclarationId × DeclarationId × Declaration × Array StaticValue)) := do
  let state ← get
  let some interfaces := (state.table.content? inst).bind InstanceContent.moduleInterfaces?
    | throw (.waiting "a module whose members are not evaluated")
  let some found := declaredMember? state.program interfaces name | return none
  let (interface, member, memberDeclaration, _) := found
  if let .declared .. := interfaces then
    unless (deployedParameters state.program (← declaration interface)).isEmpty do
      let some (_, arguments) := (← standInApplications inst place).find? (·.1 == interface)
        | throw (.defect "an interface of a stand-in without its application")
      return some (interface, member, memberDeclaration, arguments)
  return some found

/-! ## The terms that typing reads from the syntax

Each is lowered apart from its declaration, from the tables of resolutions, and evaluated in its
lowered form. -/

def evalWrittenSize (env : Env) (expr : Expr) : CompileM Nat := do
  evalSize env (← lowerWritten (Names.Written.expr env.file expr))

def evalWrittenType (env : Env) (type : TypeExpr) : CompileM ClosedType := do
  evalType env (← lowerWritten (Names.Written.typeTerm env.file type))

def evalWrittenAny (env : Env) (expr : Expr) : CompileM StaticValue := do
  evalAny env (← lowerWritten (Names.Written.expr env.file expr))

/-- What a written path stands for. -/
def evalWrittenPath (env : Env) (path : Path) : CompileM Thing := do
  let some reference ← lowerWritten (Names.Written.pathReference env.file path) | throw .abandoned
  evalReference env reference

/-- What the steps of a written path stand for, as the table records them; `text` is the path as
written, which a local name stands for. -/
def evalWrittenSteps (env : Env) (steps : Array ResolvedSegment) (place : Span) (_text : String) :
    CompileM Thing := do
  if steps.isEmpty then return .declarations #[] {}
  let .reference _ segments := Names.Written.reference place { segments := steps }
  evalSegments env segments place

def assignWrittenArguments (env : Env) (steps : Array (DeclarationId × Option StaticArgs))
    (scopes : StaticEnvironment) (place : Span) :
    CompileM StaticEnvironment := do
  assignArguments env (← lowerSteps env steps) scopes place

/-- Whether a constraint as written holds: lowered first. -/
def checkWrittenConstraint (env : Env) (constraint : Constraint) (owner : String) :
    CompileM (Option String) := do
  let lowered ← lowerWritten (Names.Written.constraint env.file constraint)
  checkConstraint env lowered owner

/-! ## A value of an opaque typing, read at the instance (SP12) -/

mutual
  /-- A static value read at the instance: each stand-in of a module parameter as the module it
  stands for, each fresh type as the type that the member is in that module, to any depth
  (SP12). An instance made in an opaque typing has such values in its static arguments, and its
  own opaque typing is that of the instance it stands for. -/
  partial def valueAtInstance (place : Span) (value : StaticValue) : CompileM StaticValue := do
    let real : Bool := (realValue (← get) value).run' {}
    if real then return value
    match value with
    | .type type => .type <$> typeAtInstance place type
    | .«module» inst => .«module» <$> instanceAtInstance place inst
    | .natural _ => return value

  partial def typeAtInstance (place : Span) : ClosedType → CompileM ClosedType
    | .nonzero field => .nonzero <$> typeAtInstance place field
    | .seq element size => (.seq · size) <$> typeAtInstance place element
    | .tuple components names => (.tuple · names) <$> components.mapM (typeAtInstance place)
    | .nominal row arguments => .nominal row <$> arguments.mapM (valueAtInstance place)
    | .record inst => .record <$> instanceAtInstance place inst
    | .«variant» inst => .«variant» <$> instanceAtInstance place inst
    | .specification inst => .specification <$> instanceAtInstance place inst
    | .«opaque» «module» member arguments _ => do
      let real ← instanceAtInstance place «module»
      let values ← arguments.mapM (valueAtInstance place)
      match ← lookupModuleMember real member place with
      | some (.type type) => return type
      | some (.definition id) =>
        let some key := (← get).table.allocatedKey? real | throw .abandoned
        let inst ← formInstance id (key.arguments ++ values) { description := "", span := place }
        match ← valueOfInstance id inst with
        | .type type => return type
        | _ => throw (.defect "a type member that is no type at the instance")
      | _ => throw (.waiting s!"the type member `{member}` at the instance of an opaque typing")
    | type => pure type

  partial def instanceAtInstance (place : Span) (inst : InstanceId) : CompileM InstanceId := do
    let state ← get
    let real : Bool := (realInstance state inst).run' {}
    if real then return inst
    let some key := state.table.allocatedKey? inst
      | throw (.defect "a value names an instance that the table does not hold")
    let arguments ← key.arguments.mapM (valueAtInstance place)
    let owner ← key.owner.mapM (instanceAtInstance place)
    let description ← describeInstance key.declaration arguments key.specification owner
    let real ← formInstance key.declaration arguments { description, span := place }
      (specification := key.specification) (owner := owner)
    match key.view with
    | some view => protocolViewRecord real view place
    | none => return real
end

end Zkc.Frontend.Static
