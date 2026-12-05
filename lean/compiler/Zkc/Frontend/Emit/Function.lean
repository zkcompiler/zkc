module

public import Zkc.Frontend.Basic.CompileM
import Zkc.Frontend.Elab.Function
import Zkc.Frontend.Elab.Linear
import Zkc.Frontend.Elab.Terms
import Zkc.Frontend.Emit.Dependencies
import Zkc.Frontend.Emit.Wording
import Zkc.Frontend.Semantics.Instantiate.Roots
import Zkc.Frontend.Typed.Number
import Zkc.Frontend.Typed.Printer

public section

set_option autoImplicit false

/-!
# The body of a function instance by the typed tree

The body of a function instance is elaborated to the typed tree, and the tree is emitted as the
local code of the function, with the frontend's facts deciding what a fact must justify. After
the emission come the checks that need to know whether the body can stop: FN3 for a function
named `at`, FN5 for a kernel.

A function bound to a row applies the row: `def f(…) = primitive("row", args)` is the row at the
written static arguments, or, when none are written, at the instance's values. A function bound
to the formal library is its header.
-/

namespace Zkc.Frontend.Emit

open Syntax
open Static
open Typing (FunctionCode BodyState)

/-- Whether a closed type mentions `rational`. -/
partial def mentionsRational : ClosedType → Bool
  | .rational => true
  | .nonzero inner => mentionsRational inner
  | .seq element _ => mentionsRational element
  | .tuple components _ => components.any mentionsRational
  | _ => false

/-- The header of a specification function bound to the formal library (NL9): its signature and
its external name. -/
def header (description : String) (parameters : Array ClosedType) (result : ClosedType)
    (external : String) : FunctionCode :=
  { name := description, inputs := parameters, outputs := #[result]
    canStop := false, specificationOnly := true, external := some external }

/-- The row that a `def` bound to the vocabulary applies, at an instance. -/
def primitiveRow (inst : InstanceId) (found : Declaration) (row : String)
    (arguments : Array Lowered.StaticArgument) (parameters : Array ClosedType) (result : ClosedType) :
    CompileM Typing.RowId := do
  let state ← get
  let instanceKey := state.table.allocatedKey! inst
  let env := instanceEnv state.program found instanceKey.arguments instanceKey.specification
  let written := arguments.filterMap fun
    | .term _ _ term => some term
    | _ => none
  let values ← if written.isEmpty then pure instanceKey.arguments
    else written.mapM (evalAny env ·)
  let request ← rowRequest row values
  let place := (found.name.map (·.span)).getD default
  let found ← checkedRow request parameters result place
  internRow found place

/-- What the session keeps of a function body that elaboration typed: whether it can stop and
what it waits for, read from the tree and from its callees, after the core has checked the
facts of the body. A refusal of facts is worded at its node and logged; a body with one is
refused. `refused` says that elaboration refused something of the body: a refusal of facts
before the first error node in the order of the tree is reported beside it. -/
def checkedFunction (inst : InstanceId) (description : String) (tree : Typed.FunctionBody) (result : ClosedType)
    (refused : Bool) : CompileM FunctionCode := do
  -- the numbers of the nodes are the tags by which the core names them
  let body := match (Typed.Body.function tree).numbered.1 with
    | .function numbered => numbered
    | _ => tree
  let state ← get
  let results := state.results
  let stops (callee : InstanceId) : Bool := match results.body? callee with
    | some (.done code) => code.canStop
    | _ => false
  let (found, unchecked) ← match checkFunction state inst body result with
    | .ok found => pure (found, none)
    | .error (.defect message) => throw (.defect message)
    | .error (.exhausted exhaustion) => throw (.exhausted exhaustion)
    -- a form of a later layer in the body: its facts are not checked here, and the function
    -- waits for the form, so that no package holds it unchecked
    | .error (.waiting reason) | .error (.noCoreForm reason) =>
      pure (([] : List Finding), some reason)
  -- with an error node in the body, only what comes before it is reported
  let firstError := body.firstError?
  let reported := found.filter fun finding =>
    match firstError, finding.node with
    | some error, some node => node < error
    | some _, none => false
    | none, _ => true
  for finding in reported do
    let worded ← word (finding.node.bind body.find?) finding.explained
    logError worded.rule worded.span (.ofText worded.message) (origin := .instances)
  if !reported.isEmpty || refused || firstError.isSome then throw .abandoned
  let waiting := unchecked.orElse fun _ => (calledIn body).findSome? fun callee =>
    match results.body? callee with
    | some (.done code) => code.waiting
    | _ => none
  return { name := description, inputs := body.parameters.map (·.type), outputs := #[result]
           canStop := body.canStop stops, waiting }

/-- The module instance whose member a member definition instance defines, and the interface
member it defines. -/
def memberOwner (found : Declaration) (values : Array StaticValue) :
    CompileM (Option (InstanceId × DeclarationId × Declaration)) := do
  let state ← get
  let some ns := state.program.namespaces[found.namespace]? | return none
  let some inst := state.table.find? { declaration := ns.owner, arguments := values } | return none
  let some interfaces := (state.table.content? inst).bind InstanceContent.moduleInterfaces? | return none
  let name := (found.name.map (·.text)).getD ""
  return (declaredMember? state.program interfaces name).map fun (_, member, decl, _) => (inst, member, decl)

/-- The interface that declares a member of a module instance, and its static arguments. -/
def memberInterface (inst : InstanceId) (name : String) :
    CompileM (DeclarationId × Declaration × Array StaticValue) := do
  let state ← get
  let some interfaces := (state.table.content? inst).bind InstanceContent.moduleInterfaces?
    | throw (.waiting "a module whose members are not evaluated")
  if let some (interface, _, member, args) := declaredMember? state.program interfaces name then
    return (interface, member, args)
  throw (.waiting s!"the member `{name}` of a module")

/-- The parameter types and the result type of a signature that is evaluated, or the wait for
the first of its types that is not. -/
def signatureTypes (inst : InstanceId) : CompileM (Array ClosedType × Option ClosedType) := do
  match (← get).table.content? inst with
  | some (.signature parameters result) =>
    if parameters.all (·.2.isSome) then
      return (parameters.map fun (_, type) => type.getD default, result)
    throw (.waiting (← Elab.signatureWait inst))
  | _ => throw (.waiting (← Elab.signatureWait inst))

/-- Whether a declaration's instances are generic over a module parameter (SP12). -/
def genericOverModule (found : Declaration) : CompileM Bool := do
  for (reference, _) in deployedParameters (← program) found do
    if (← parameterClass reference) == .«module» then return true
  return false

/-- A private tree must be displayed while its types and callees still have names. -/
def privateTreeRenderer (state : Compile.State) : Renderer :=
  { state.env.renderer with
    type := renderType state, value := renderValue state, «instance» := fun id => renderInstance state id }

/-- A body elaborated to the typed tree and emitted, at the types of its signature; for a
definition generic over a module parameter, with the places its opaque elaboration resolved to
members of the parameter's interface (SP12). The code, and those places. -/
def elaborateBody (inst : InstanceId) (description : String) (env : Env)
    (parameters : Array (Lowered.Binder × ClosedType)) (result : ClosedType) (body : Lowered.Expr)
    (specification : Bool) (locals : Nat) (typeBody : InstanceId → Span → CompileM Unit)
    (resolutions : Std.HashMap Typing.ResolvedPlace Typing.MemberModule := {}) («opaque» : Bool := false)
    (freshMembers : Bool := «opaque») :
    CompileM (FunctionCode × Array Typing.PlaceTyping × Typed.FunctionBody × Nat) := do
  -- every refusal of the body is reported: a statement that is refused is an error node, and
  -- the statements after it are elaborated
  let context : Elab.Context :=
    { env, «instance» := inst, name := description, typeBody, specification, resolutions, «opaque»,
      freshMembers }
  let errors := (← get).log.errors
  let (tree, state) ← Elab.runElab context locals (Elab.elabFunctionBody parameters result body)
  let compiled ← get
  trace "elab.tree" fun _ =>
    let renderer := if compiled.memberTyping == .validation then privateTreeRenderer compiled else .plain
    .ofText s!"{description}:\n{(Typed.Body.function tree).print renderer}"
  if (← get).log.errors > errors || tree.firstError?.isSome then throw .abandoned
  unless specification do
    if let .error (span, message) := Linear.check tree then refuse "LN2" span message
  let code ← checkedFunction inst description tree result false
  return (code, state.resolved, tree, state.nextLocal)

/-- A bound that a `where` in scope writes on a module parameter in the opaque typing: the
module members from the parameter, the application of a type member or none for the module, and
the interface named (SP12). -/
abbrev WrittenBound := Array String × Option (String × Array StaticValue) × DeclarationId

/-- The values of an instance in its opaque elaboration, given the applications of type members
that are opened and the bounds that a `where` in scope writes, one list a parameter each: each
module parameter stands for its module with every other application of a type member fresh
(SP12). -/
def opaqueValuesAt (found : Declaration) (values : Array StaticValue)
    (opened : Array (Array (Array String × String × Array StaticValue)))
    (bounds : Array (Array WrittenBound)) : CompileM (Array StaticValue) := do
  let parameters := deployedParameters (← program) found
  let mut result := values
  for index in [0:parameters.size] do
    let (reference, _) := parameters[index]!
    unless (← parameterClass reference) == .«module» do continue
    let some (.«module» real) := values[index]? | continue
    let inst ← Static.opaqueModule reference #[] (opened[index]?.getD #[]) (bounds[index]?.getD #[]) real
    result := result.set! index (.«module» inst)
  return result

/-- The stand-in that `inst` is in the opaque values `opaque`: the index of its parameter and
the module members from it, when `inst` is the module that the path reaches there. A module of
another typing, or one that an earlier round of this typing made, is none. -/
def standInAt (found : Declaration) («opaque» : Array StaticValue) (inst : InstanceId) :
    CompileM (Option (Nat × Array String)) := do
  let parameters := deployedParameters (← program) found
  let some standIn := ((← get).table.allocatedKey? inst).bind (·.opaqueFor) | return none
  let some index := parameters.findIdx? fun (reference, _) => reference == standIn.parameter
    | return none
  let some (.«module» top) := «opaque»[index]? | return none
  let mut reached := some top
  for name in standIn.path do
    let some current := reached | break
    reached := match ← Static.resolveModuleMember current name default with
      | some (.«module» below) => some below
      | _ => none
  unless reached == some inst do return none
  return some (index, standIn.path)

/-- Whether the static arguments of an application of a type member name the application apart
from the typing that reads it: no fresh type occurs in them and no stand-in of a module
parameter, at any depth. A stand-in is made again whenever what is opened or bounded grows, so
an application at one, or at a fresh type of one, would be a new application in every round
and the rounds would not end. The key of a stand-in holds these arguments, so until it names a
stand-in in them by its parameter and path, a bound on such an application is not read and an
equation on one makes the definition wait (`docs/status.md`). -/
def namedApart (state : Compile.State) (arguments : Array StaticValue) : Bool :=
  (arguments.allM (Static.realValue state)).run' {}

/-- The bounds that the `where`s in scope write at the opaque values `opaque`, each with the
index of its parameter: a conjunct whose subject is the stand-in of a parameter or of a module
member reached from it, or a fresh type of one, with each interface that its bound names
(SP12). A conjunct that mentions a specification-only parameter is a constraint of the
specification items of its scope and of no deployed item (SP11): it writes its bound when
`specificationItem` says that the item typed is one, where the instance has checked it at the
values given, and nothing in a deployed item, whose instance exists whether or not it holds. A
subject or an interface that does not evaluate here writes nothing and leaves no refusal: the
instance has checked the `where` (SP4). An application of a type member is read when its
static arguments name it apart from this typing (`namedApart`), as an equation opens one. -/
def boundedBy (found : Declaration) («opaque» : Array StaticValue) (specification : Array Nat)
    (specificationItem : Bool) : CompileM (Array (Nat × WrittenBound)) := do
  let program ← program
  let modules ← getModules
  let env := instanceEnv program found «opaque» specification
  let mut result := #[]
  for scope in found.scopes do
    let some lowered := modules.loweredScope? scope | continue
    let scopeEnv := { env with file := ((program.scopes[scope]?).map (·.file)).getD env.file }
    for constraint in lowered.constraints do
      let .bound _ subject sorts := constraint | continue
      if !specificationItem && (← Static.mentionsSpecParameter subject) then continue
      let saved ← get
      let quietly {α : Type} (action : CompileM α) : CompileM (Option α) :=
        recover (skipped := true) (waits := true) (do return some (← action)) do
          modify fun state =>
            { state with log := saved.log, stack := saved.stack, moduleReads := saved.moduleReads }
          return none
      let some value ← quietly (Static.evalAny scopeEnv subject) | continue
      let place : Option (Nat × Array String × Option (String × Array StaticValue)) ← match value with
        | .«module» inst =>
          pure ((← standInAt found «opaque» inst).map fun (index, path) => (index, path, none))
        | .type (.«opaque» inst member arguments _) =>
          if namedApart (← get) arguments then
            pure ((← standInAt found «opaque» inst).map fun (index, path) =>
              (index, path, some (member, arguments)))
          else pure none
        | _ => pure none
      let some (index, path, application) := place | continue
      for sort in sorts do
        let .reference reference := sort | continue
        if !specificationItem && (← Static.mentionsSpecParameter (.reference reference)) then continue
        let some (interface, _) ← quietly (Static.evalInterface scopeEnv reference) | continue
        result := result.push (index, path, application, interface)
  return result

/-- The applications of type members that the `where`s in scope open at the opaque values
`opaque`, each with the index of its parameter: an equation one side of which is a fresh type
of a parameter and the other a type in which no fresh type occurs (SP12). The sides are
evaluated in the opaque elaboration, so a name that stands for a fresh type is one, and a
member that another equation has opened is what it is at the instance. A side that does not
evaluate here opens nothing, and leaves no refusal: the instance has checked the `where`
(SP4). An application is opened when its static arguments name it apart from this typing
(`namedApart`); where they do not, the definition waits. An equation that mentions a specification-only
parameter opens nothing in a deployed item, as a bound that mentions one writes nothing there
(SP11). -/
def openedBy (found : Declaration) («opaque» : Array StaticValue) (specification : Array Nat)
    (specificationItem : Bool) :
    CompileM (Array (Nat × Array String × String × Array StaticValue)) := do
  let program ← program
  let modules ← getModules
  let env := instanceEnv program found «opaque» specification
  let mut result := #[]
  for scope in found.scopes do
    let some lowered := modules.loweredScope? scope | continue
    let scopeEnv := { env with file := ((program.scopes[scope]?).map (·.file)).getD env.file }
    for constraint in lowered.constraints do
      let .compare _ .equal left right := constraint | continue
      if !specificationItem &&
          ((← Static.mentionsSpecParameter left) || (← Static.mentionsSpecParameter right)) then
        continue
      let saved ← get
      let sides ← recover (skipped := true) (waits := true)
        (do return some (← Static.evalAny scopeEnv left, ← Static.evalAny scopeEnv right)) do
          modify fun state =>
            { state with log := saved.log, stack := saved.stack, moduleReads := saved.moduleReads }
          return none
      let some (.type a, .type b) := sides | continue
      for (fresh, other) in [(a, b), (b, a)] do
        let .«opaque» inst member arguments _ := fresh | continue
        -- a fresh type of this typing: of the stand-in of a parameter, or of a module member
        -- reached from it
        let some (index, path) ← standInAt found «opaque» inst | continue
        let state ← get
        unless ((Static.realType state other).run {}).1 do continue
        -- the equation asks for the carrier of this application; one that these arguments do
        -- not name apart cannot be opened yet, and to leave it fresh would refuse a valid
        -- definition, so the definition waits
        unless namedApart state arguments do
          throw (.waiting "an equation on an application of a type member at a module parameter or a fresh type, in the opaque typing (SP12)")
        result := result.push (index, path, member, arguments)
  return result

/-- The values of an instance in its opaque elaboration: each module parameter stands for its
module with fresh type members (SP12); and each parameter with its bound, as the chain line writes
it. A `where` in scope opens an application of a type member when it equates it with a type in
which no fresh type occurs; what one equation opens is no fresh type in the next, so the opened
applications are found by repeating until an equation opens no more. `specificationItem` says
that the item typed is a specification item, which reads the specification conjuncts of its
scope (SP11). -/
def opaqueValues (found : Declaration) (values : Array StaticValue)
    (specification : Array Nat) (specificationItem : Bool) :
    CompileM (Array StaticValue × Array String) := do
  let program ← program
  let parameters := deployedParameters program found
  -- the opaque typing of an instance made in an opaque typing is that of the instance it
  -- stands for: its arguments are read at the instance first
  let values ← values.mapM (Static.valueAtInstance ((found.name.map (·.span)).getD default))
  let mut opened : Array (Array (Array String × String × Array StaticValue)) :=
    parameters.map fun _ => #[]
  let mut bounds : Array (Array WrittenBound) := parameters.map fun _ => #[]
  let mut result ← opaqueValuesAt found values opened bounds
  let mut settled := false
  while !settled do
    settled := true
    -- a bound can give the member that a later conjunct bounds or opens, so both are found
    -- by repeating until a round adds nothing
    for (index, written) in ← boundedBy found result specification specificationItem do
      let list := bounds[index]?.getD #[]
      unless list.contains written do
        bounds := bounds.set! index (list.push written)
        settled := false
    unless settled do
      result ← opaqueValuesAt found values opened bounds
      continue
    for (index, path, member, arguments) in
        ← openedBy found result specification specificationItem do
      let list := opened[index]?.getD #[]
      unless list.contains (path, member, arguments) do
        opened := opened.set! index (list.push (path, member, arguments))
        settled := false
    unless settled do result ← opaqueValuesAt found values opened bounds
  let mut over : Array String := #[]
  for index in [0:parameters.size] do
    let (reference, parameter) := parameters[index]!
    unless (← parameterClass reference) == .«module» do continue
    let some (.«module» _) := values[index]? | continue
    let boundText := (parameter.bound.map fun bound => " + ".intercalate (bound.sorts.toList.map fun
      | .path path => exprText (.path path.span path)
      | .nat _ => "nat"
      | .linear _ => "linear")).getD ""
    over := over.push s!"`{parameter.name.text}: {boundText}`"
  return (result, over)

/-- What a typing of a place stands for at an instance: the module that its parameter, or the
module member reached from it, stands for; or no member. Two of them that stand for one module
read the same. -/
inductive PlaceReading where
  | «module» (inst : InstanceId)
  | parameter (owner : Typing.MemberModule)
  | noMember
  deriving BEq

/-- The resolutions of an opaque elaboration, by place (SP12). The elaboration at the instance
reads one resolution for a place, whichever typing of the place it is at. So where the opaque
elaboration typed a place more than once and its typings stand for different things at this
instance (members of two modules, or a member and no member), every typing but one would be
read wrongly, and the definition waits: it is a valid definition that this elaboration does not
handle. `values` are the instance's values, in the order of the deployed parameters. -/
def placeResolutions (name : String) (found : Declaration) (values : Array StaticValue)
    (typings : Array Typing.PlaceTyping) :
    CompileM (Std.HashMap Typing.ResolvedPlace Typing.MemberModule) := do
  let parameters := deployedParameters (← program) found
  let index (reference : ParameterRef) := parameters.findIdx? fun (other, _) => other == reference
  let reading (owner? : Option Typing.MemberModule) : CompileM PlaceReading := do
    let some owner := owner? | return .noMember
    let some (.«module» top) := (index owner.parameter).bind (values[·]?) | return .parameter owner
    let mut inst := top
    for member in owner.path do
      let some (.«module» below) ← Static.resolveModuleMember inst member default
        | return .parameter owner
      inst := below
    return .«module» inst
  let worded (typing : Typing.PlaceTyping) : String :=
    match typing.parameter with
    | none => "as no member of an interface"
    | some owner =>
      let parameter := ((index owner.parameter).bind (parameters[·]?)).map (·.2.name.text)
      let written := "::".intercalate (parameter.getD "?" :: owner.path.toList)
      s!"as the member `{typing.function}` of `{written}`"
  let mut first : Std.HashMap Typing.ResolvedPlace Typing.PlaceTyping := {}
  let mut resolutions : Std.HashMap Typing.ResolvedPlace Typing.MemberModule := {}
  for typing in typings do
    match first[typing.place]? with
    | none => first := first.insert typing.place typing
    | some earlier =>
      unless (← reading earlier.parameter) == (← reading typing.parameter) do
        waitFor (s!"`{typing.function}` at {typing.span.file}:{typing.span.startLine}:" ++
          s!"{typing.span.startColumn} is typed more than once in the opaque typing of `{name}`: " ++
          s!"{worded earlier} and {worded typing}, which are not the same at this instance. " ++
          "One place of the text keeps one resolution (SP12): write the iterations apart, or " ++
          "name the module of the member")
    if let some reference := typing.parameter then
      resolutions := resolutions.insert typing.place reference
  return resolutions

/-- The opaque elaboration of a definition generic over a module parameter (SP12): its body at
the instance's values, each module parameter standing for its module with fresh type members,
under the chain line that names it. It is emitted too, and its code not kept; it gives the places
it resolved to members of the parameters' interfaces. `signature` gives the environments of the
signature and of the body at the opaque values. -/
def opaqueResolutions (inst : InstanceId) (description name : String) (found : Declaration)
    (values : Array StaticValue) (binders : Array Lowered.Binder) (types : Array Lowered.TypeTerm)
    (result : Option Lowered.TypeTerm) (resultDefault : ClosedType) (body : Lowered.Expr)
    (specification : Bool) (locals : Nat) (typeBody : InstanceId → Span → CompileM Unit)
    (signature : Array StaticValue → CompileM (Env × Env)) :
    CompileM (Std.HashMap Typing.ResolvedPlace Typing.MemberModule × Typed.FunctionBody) := do
  let specificationValues := (((← get).table.allocatedKey? inst).map (·.specification)).getD #[]
  let (opaqueArguments, over) ← opaqueValues found values specificationValues specification
  let overText := ", ".intercalate over.toList
  let frame : ChainFrame :=
    { subject := .ofText s!"the opaque typing of `{name}` over {overText}"
      span := (found.name.map (·.span)).getD default }
  withChainFrame frame do
    let (signatureEnv, bodyEnv) ← signature opaqueArguments
    let parameterTypes ← types.mapM (evalType signatureEnv)
    let resultType ← match result with
      | some type => evalType signatureEnv type
      | none => pure resultDefault
    let (_, typings, tree, _) ← elaborateBody inst description bodyEnv (binders.zip parameterTypes)
      resultType body specification locals typeBody («opaque» := true)
    return (← placeResolutions name found values typings, tree)

/-- The opaque typing of a method's own module parameters has no public instances. Resolve
all names in its debug tree and diagnostics before discarding the private signature table. -/
def checkPrivateMember (check : CompileM
    (Std.HashMap Typing.ResolvedPlace Typing.MemberModule × Typed.FunctionBody)) :
    CompileM (Std.HashMap Typing.ResolvedPlace Typing.MemberModule × Typed.GenericBody) := do
  let saved ← get
  let (outcome, checked) := check.run (← read) { saved with memberTyping := .validation }
  let freeze ← restoreObservations saved checked (reports := false)
  match outcome with
  | .ok (resolutions, tree) =>
    let body := Typed.Body.function tree
    let renderer := privateTreeRenderer checked
    return (resolutions, .printed (body.print renderer) (body.print renderer true))
  | .error (.exhausted e) => throw (.exhausted (freeze e))
  | .error failure => throw failure

/-- Public keys already account for the receiver specialization and its callees. A method
with fresh parameters of its own can dispatch differently. Use the former traversal only to
reserve its keys: neither its intermediate typing nor its diagnostics decide this method. -/
def reserveReceiverKeys (check : CompileM Unit) : CompileM Unit := do
  let (outcome, checked) := check.run (← read) { ← get with memberTyping := .receiverKeys }
  if let .error (.defect message) := outcome then throw (.defect message)
  modifyResults (·.modifySignatures (·.reserveNewKeys checked.table))

/-- Keeps the typed tree of a body: the request for the tree of the instance is done with it.
The check of its facts and the emission of a package read it. -/
def recordTree (definition : Typed.Definition) (place : Span) : CompileM Unit := do
  -- the tree is kept with its nodes numbered; the generic definition has numbers of its own
  let (body, nodes) := definition.body.numbered
  let generic := definition.generic.map fun
    | .tree tree => .tree tree.numbered.1
    | .printed normal detailed => .printed normal detailed
  let definition := { definition with body, nodes, generic }
  let requested : ChainFrame := { subject := .ofPart (.instance definition.instance), span := place }
  modifyResults fun results => results.modifyTrees fun table =>
    (table.intern definition.instance requested none).1.setStateOf definition.instance (.done definition)

/-- The code of a function instance: its lowered body elaborated at the instance, and emitted.
`typeBody` asks for the body of a callee from the place of a call. -/
def functionBody (inst : InstanceId) (typeBody : InstanceId → Span → CompileM Unit) :
    CompileM BodyState := do
  let state ← get
  let some instanceKey := state.table.allocatedKey? inst | throw .abandoned
  let found ← declaration instanceKey.declaration
  let name := state.program.nameOf instanceKey.declaration
  let description ← describeInstance instanceKey.declaration instanceKey.arguments
    instanceKey.specification instanceKey.owner
  let some lowered := (← getModules).lowered? instanceKey.declaration
    | throw (.defect "a declaration without its lowered form")
  let place := (found.name.map (·.span)).getD default
  try
    match found.node, lowered.content with
    | .«def» node, .function head body =>
      let (parameters, result) ← signatureTypes inst
      let some result := result | throw (.waiting (← Elab.signatureWait inst))
      let specification := node.modifier matches some (.spec _)
      match body with
      | .primitive _ row arguments =>
        let id ← primitiveRow inst found row arguments parameters result
        recordTree { «instance» := inst, body := .row { name := row } } place
        return .row id
      | .external _ external =>
        recordTree { «instance» := inst, body := .external external } place
        return .done (header description parameters result external)
      | .absent => throw (.defect "a function without a body")
      | .body expr =>
        -- `rational` is a type of specifications only (TY1)
        unless specification do
          for (parameter, type) in head.parameters.zip parameters do
            if mentionsRational type then
              refuse "TY1" (Lowered.Expr.span (.type parameter.type)) "`rational` is a specification type"
          if mentionsRational result then
            if let some written := head.result then
              refuse "TY1" (Lowered.Expr.span (.type written)) "`rational` is a specification type"
        let env := instanceEnv state.program found instanceKey.arguments instanceKey.specification
        -- a definition generic over a module parameter is elaborated twice: the opaque
        -- elaboration first, whose resolutions the elaboration at the instance uses (SP12)
        let (resolutions, generic) ← if ← genericOverModule found then do
            let (resolutions, generic) ← opaqueResolutions inst description name found instanceKey.arguments
              (head.parameters.map (·.binder)) (head.parameters.map (·.type)) head.result .unit expr
              specification lowered.locals typeBody fun values =>
                let env := instanceEnv state.program found values instanceKey.specification
                pure (env, env)
            pure (resolutions, some (.tree (.function generic)))
          else pure ({}, none)
        let (code, _, tree, locals) ← elaborateBody inst description env
          ((head.parameters.map (·.binder)).zip parameters) result expr specification lowered.locals typeBody
          resolutions
        recordTree { «instance» := inst, body := .function tree, generic, locals
                     waiting := code.waiting, specificationOnly := specification } place
        -- the instance keeps the resolutions of its generic definition
        let code := { code with specificationOnly := specification, resolved := resolutions.toArray }
        if name == "at" && code.canStop then
          refuse "FN3" node.name.span "`at` can stop; the function that indexing applies cannot stop"
        if let some kernel := node.kernel then
          if code.canStop then
            refuse "FN5" kernel.span s!"`{name}` can stop; a kernel is attached to a `def` whose body cannot stop"
        return .done code
    | .memberDef node, .memberDefinition binders body =>
      -- the module's values, then the values of the member's own static parameters (SP8)
      let moduleCount := (deployedParameters state.program found).size
      let moduleValues := instanceKey.arguments.extract 0 moduleCount
      let ownValues := instanceKey.arguments.extract moduleCount
      let some (moduleInst, memberId, member) ← memberOwner found moduleValues
        | throw (.waiting "a member definition whose module is not evaluated")
      let .member (.defMember _ modifier _ _ _ _ _) := member.node
        | throw (.waiting "a member definition of another kind")
      let some memberLowered := (← getModules).lowered? memberId
        | throw (.defect "a member without its lowered form")
      let .function memberHead _ := memberLowered.content
        | throw (.waiting "a member definition of another kind")
      let (interface, _, interfaceArgs) ← memberInterface moduleInst name
      let signatureEnv (receiver : InstanceId) (interfaceArgs ownArgs : Array StaticValue) : Env :=
        { instanceEnv state.program member (interfaceArgs ++ ownArgs) with
          self? := some (.«module» receiver) }
      let env := signatureEnv moduleInst interfaceArgs ownValues
      let types ← memberHead.parameters.mapM fun parameter => evalType env parameter.type
      let resultType ← match memberHead.result with
        | some type => evalType env type
        | none => pure ClosedType.unit
      match body with
      | .primitive _ row arguments =>
        let id ← primitiveRow inst found row arguments types resultType
        recordTree { «instance» := inst, body := .row { name := row } } place
        return .row id
      | .external _ external =>
        recordTree { «instance» := inst, body := .external external } place
        return .done (header description types resultType external)
      | .absent => throw (.defect "a member definition without a body")
      | .body expr =>
        -- Use the same scopes as name resolution, including the member's own equations.
        let bodyDeclaration := { found with scopes := found.scopes ++ member.ownScope.toArray }
        let bodyEnv (values : Array StaticValue) :=
          instanceEnv state.program bodyDeclaration values instanceKey.specification
        let receiverAt (args : Array StaticValue) : CompileM InstanceId := do
          if args == moduleValues then return moduleInst
          let some ns := state.program.namespaces[found.namespace]? | throw .abandoned
          instantiate ns.owner args { description := "", span := place }
        let checkOpaque (scope : Declaration) (abstractArgs fixedArgs : Array StaticValue) := do
          -- the member's own values are read at the instance, as those of the scope are
          let fixedArgs ← fixedArgs.mapM (Static.valueAtInstance place)
          opaqueResolutions inst description name scope abstractArgs binders (memberHead.parameters.map (·.type))
            memberHead.result .unit expr node.spec lowered.locals typeBody fun fresh => do
              let values := fresh ++ fixedArgs
              let receiver ← receiverAt (values.extract 0 moduleCount)
              let (_, _, applied) ← memberInterface receiver name
              pure (signatureEnv receiver applied (values.extract moduleCount), bodyEnv values)
        let checkReceiver := checkOpaque found moduleValues ownValues
        let checkAll := checkOpaque bodyDeclaration instanceKey.arguments #[]
        let ownModule := ownValues.any (· matches .«module» _)
        let (resolutions, generic) ← if ownModule && state.memberTyping == .program then do
            let checked ← checkPrivateMember checkAll
            if ← genericOverModule found then
              -- Receiver formation and its default members are existing program requests.
              let (outer, _) ← opaqueValues found moduleValues instanceKey.specification node.spec
              discard <| receiverAt outer
              reserveReceiverKeys (discard checkReceiver)
            pure (checked.1, some checked.2)
          else do
            let receiverOnly := state.memberTyping == .receiverKeys
            let scope := if receiverOnly then found else bodyDeclaration
            if !(← genericOverModule scope) then pure ({}, none)
            else
              let (resolved, tree) ← if receiverOnly then checkReceiver else checkAll
              pure (resolved, some (.tree (.function tree)))
        let (code, _, tree, locals) ← elaborateBody inst description (bodyEnv instanceKey.arguments)
          (binders.zip types) resultType expr node.spec lowered.locals typeBody resolutions
        recordTree { «instance» := inst, body := .function tree, generic, locals
                     waiting := code.waiting, specificationOnly := node.spec } place
        let code := { code with specificationOnly := node.spec, resolved := resolutions.toArray }
        if code.canStop && !(modifier matches some (.«partial» _)) then
          let moduleName := state.program.nameOf ((state.table.allocatedKey! moduleInst).declaration)
          refuse "SP9" node.name.span
            s!"`{moduleName}::{name}` can stop; `{state.program.nameOf interface}` declares `{name}` without `partial`"
        if let some kernel := node.kernel then
          if code.canStop then
            refuse "FN5" kernel.span s!"`{name}` can stop; a kernel is attached to a `def` whose body cannot stop"
        return .done code
    | .relation node, .function head body =>
      let (parameters, _) ← signatureTypes inst
      match body with
      | .external _ external =>
        recordTree { «instance» := inst, body := .external external } place
        return .done (header description parameters .bool external)
      | .body expr =>
        let env := instanceEnv state.program found instanceKey.arguments instanceKey.specification
        let (resolutions, generic) ← if ← genericOverModule found then do
            let (resolutions, generic) ← opaqueResolutions inst description name found instanceKey.arguments
              (head.parameters.map (·.binder)) (head.parameters.map (·.type)) none .bool expr true
              lowered.locals typeBody fun values =>
                let env := instanceEnv state.program found values instanceKey.specification
                pure (env, env)
            pure (resolutions, some (.tree (.function generic)))
          else pure ({}, none)
        let (code, _, tree, locals) ← elaborateBody inst description env
          ((head.parameters.map (·.binder)).zip parameters) .bool expr true lowered.locals typeBody resolutions
        recordTree { «instance» := inst, body := .function tree, generic, locals
                     waiting := code.waiting, specificationOnly := true } place
        -- the formula of a relation cannot stop (FN3, SX3)
        if code.canStop then
          refuse "FN3" node.name.span
            s!"the formula of `{name}` can stop; a relation needs an expression that cannot stop"
        return .done { code with specificationOnly := true }
      | _ => throw (.defect "a relation without a body")
    | .law node, .function head (.body expr) | .member (.lawMember node), .function head (.body expr) =>
      let (parameters, _) ← signatureTypes inst
      let env := { instanceEnv state.program found instanceKey.arguments instanceKey.specification with
        self? := instanceKey.owner.map StaticValue.module }
      -- a law has no opaque typing yet: a fresh type has the members of its interface in it
      let (code, _, tree, locals) ← elaborateBody inst description env
        ((head.parameters.map (·.binder)).zip parameters) .bool expr true lowered.locals typeBody
        (freshMembers := true)
      recordTree { «instance» := inst, body := .function tree, locals, waiting := code.waiting
                   specificationOnly := true } place
      -- a law is a `bool` specification expression that cannot stop (SP10, FN3)
      if code.canStop then
        refuse "SP10" node.name.span s!"the law `{name}` can stop; a law is an expression that cannot stop"
      -- the obligation it leaves: of the module instance it is typed at, or of its module
      let «module» := match instanceKey.owner with
        | some owner => renderInstance state owner
        | none =>
          let owner := (state.program.namespaces[found.namespace]?).map (·.owner)
          (owner.map state.program.nameOf).getD "?"
      let law ← describeInstance instanceKey.declaration instanceKey.arguments instanceKey.specification
      let some identity := state.results.obligationIdentity? inst
        | throw (.defect "a law refers to an unknown instance")
      modifyResults (·.addObligation { identity, «module», law, place := node.name.span })
      return .done { code with specificationOnly := true }
    | _, _ => throw (.defect s!"the typing of bodies does not expect the body of {Names.kindWord found.kind}")
  catch failure =>
    match failure with
    | .staticIndex index => return .waiting s!"the index `{index}` in a static position"
    | other => throw other

end Zkc.Frontend.Emit
