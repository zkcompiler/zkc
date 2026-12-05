module

public import Zkc.Frontend.Static.Evaluate

public section

set_option autoImplicit false

/-!
# What a definition writes about its module parameters

The opaque typing of a definition generic over a module parameter knows of the parameter what
the definition writes about it, and nothing of the module of the instance (SP12). What is
written is in four places: the bound in place of a parameter, the `where`s in scope, the bound
in place of a module member in an interface that the parameter is known through, and the
`where` of such an interface. This file reads them.

The reading is by rounds. A round is made from a family: the stand-ins of the module
parameters as some earlier round found them written. It reads all four places with those
stand-ins and finds what is written again, with what the stand-ins now make readable: a member
that a newly known interface declares, a type that an equation opened. The rounds start from
the family whose stand-ins have the members of the interfaces of the bounds in place, and end
with the round that finds what its family was made from.

Within a round, an application that is found has its interface read at once: the bounds of
the module members that the interface declares, which are applications of the position below,
and the conjuncts of its `where` on `Self`. So a round follows the interfaces to any depth and
goes down to every module member. An equation between two fresh types opens nothing by itself;
the round keeps its two sides as one class, and an opening of one opens the class.

Everything that is found enters what is written through `Round.add`, wherever it was written.
-/

namespace Zkc.Frontend.Static

open Syntax

/-- What a conjunct or a bound says in a family (SP12): an interface application of a
stand-in, a sort of an application of a type member, the type that an equation gives one, or
an equation between two of them that are fresh. -/
inductive Finding where
  | application (index : Nat) (path : Array String) (interface : DeclarationId)
      (arguments : Array FamilyName)
  | sort (index : Nat) (path : Array String) (member : String) (arguments : Array FamilyName)
      (sort : DeclarationId)
  | opened (index : Nat) (path : Array String) (member : String) (arguments : Array FamilyName)
      (type : ClosedType)
  | equal (left right : FamilyName)
  deriving Inhabited

/-- The size of a finding: the names that it is made of. -/
def Finding.size : Finding → Nat
  | .application _ _ _ arguments | .sort _ _ _ arguments _ | .opened _ _ _ arguments _ =>
    arguments.foldl (· + ·.size) 1
  | .equal left right => left.size + right.size

/-- Whether an interface declares a member. A module has one application of such an interface
(SP8). -/
def interfaceHasMember (state : Compile.State) (interface : DeclarationId) : Bool :=
  ((state.program.declarations[interface]?).bind (·.inner)).any fun inner =>
    !((state.members[inner]?).getD #[]).isEmpty

/-- Whether a name is a fresh type of a stand-in of the family. -/
def isFreshName : FamilyName → Bool
  | .fresh (.own ..) .. => true
  | _ => false

/-- What an equation of two names gives: the type of an application of a type member, when one
side is a fresh type of a stand-in of the family and the other a type in which no fresh type
and no stand-in occurs; the equation itself, when both sides are such fresh types. -/
def equated (state : Compile.State) : FamilyName → FamilyName → Option Finding
  | .fresh (.own index path) member arguments, .value (.type type)
  | .value (.type type), .fresh (.own index path) member arguments =>
    let real : Bool := (realType state type).run' {}
    if real then some (.opened index path member arguments type) else none
  | left, right =>
    if isFreshName left && isFreshName right && left != right then some (.equal left right) else none

/-- An application of a type member: position, member, arguments. -/
abbrev TypeMemberAt := Nat × Array String × String × Array FamilyName

/-- An interface application whose interface a round has yet to read. `direct` says that the
item itself writes it, in a bound in place or in a `where` in scope, and not the `where` of an
interface or the bound of a module member. -/
structure Reached where
  index : Nat
  path : Array String
  interface : DeclarationId
  arguments : Array FamilyName
  direct : Bool
  deriving Inhabited

/-- What a round has read so far. -/
structure Round where
  /-- What is written, as this round finds it. The opened types start as those of the family
  of the round: an equation that opened a type no longer has a fresh type on that side. -/
  written : Written := {}
  /-- The equations between two fresh types: each pair is of one class. -/
  classes : Array (FamilyName × FamilyName) := #[]
  /-- The applications whose interfaces are read next. -/
  reached : Array Reached := #[]
  /-- Whether every second application of an interface that has a member was read as
  equations of its arguments with those of the first. -/
  complete : Bool := true
  /-- The conjuncts and bounds that the round could not read: it is no round to end with. -/
  unread : Nat := 0
  /-- What the reading has read, in this round and in the rounds before it: every finding and
  every application whose interface was read, each by its size, and every round. The budget
  of the reading counts it. -/
  spent : Nat := 0
  /-- The applications, the sorts and the opened types of `written`, to find one by. -/
  applications : Std.HashSet (Nat × Array String × DeclarationId × Array FamilyName) := {}
  sorts : Std.HashSet (TypeMemberAt × DeclarationId) := {}
  opened : Std.HashMap TypeMemberAt ClosedType := {}
  /-- The first application of an interface at a position. -/
  first : Std.HashMap (Nat × Array String × DeclarationId) (Array FamilyName) := {}
  deriving Inhabited

namespace Round

/-- Opens an application of a type member, and with it its class. -/
partial def opens (round : Round) (name : FamilyName) (type : ClosedType) : Round :=
  match name with
  | .fresh (.own index path) member arguments =>
    if round.opened.contains (index, path, member, arguments) then round
    else
      let round := { round with
        written.opened := round.written.opened.push (index, path, member, arguments, type)
        opened := round.opened.insert (index, path, member, arguments) type }
      round.classes.foldl (init := round) fun round (left, right) =>
        if left == name then round.opens right type
        else if right == name then round.opens left type
        else round
  | _ => round

/-- The type that the round has for a fresh type, when it opened it. -/
def openedType? (round : Round) : FamilyName → Option ClosedType
  | .fresh (.own index path) member arguments => round.opened[(index, path, member, arguments)]?
  | _ => none

/-- Adds what was found to what is written. A second application of an interface that has a
member is no second application (SP8): its arguments are those of the first, pair by pair,
and each pair is read as an equation is. `direct` says that the item itself writes what was
found. -/
partial def add (state : Compile.State) (round : Round) (direct : Bool) (finding : Finding) : Round :=
  let round := { round with spent := round.spent + finding.size }
  match finding with
  | .sort index path member arguments sort =>
    if round.sorts.contains ((index, path, member, arguments), sort) then round
    else { round with
      written.sorts := round.written.sorts.push (index, path, member, arguments, sort)
      sorts := round.sorts.insert ((index, path, member, arguments), sort) }
  | .opened index path member arguments type =>
    round.opens (.fresh (.own index path) member arguments) type
  | .equal left right =>
    match round.openedType? left, round.openedType? right with
    | some type, none => round.opens right type
    | none, some type => round.opens left type
    | some _, some _ => round
    | none, none =>
      if round.classes.any fun (a, b) => (a == left && b == right) || (a == right && b == left)
      then round
      else { round with classes := round.classes.push (left, right) }
  | .application index path interface arguments =>
    if round.applications.contains (index, path, interface, arguments) then round
    else match
        if interfaceHasMember state interface then round.first[(index, path, interface)]? else none with
    | none =>
      { round with
        written.applications := round.written.applications.push (index, path, interface, arguments)
        applications := round.applications.insert (index, path, interface, arguments)
        first := round.first.insertIfNew (index, path, interface) arguments
        reached := round.reached.push { index, path, interface, arguments, direct } }
    | some first =>
      (first.zip arguments).foldl (init := { round with
          complete := round.complete && first.size == arguments.size })
        fun round (a, b) =>
          if a == b then round
          else match equated state a b with
            | some (.opened index path member arguments type) =>
              round.add state direct (.opened index path member arguments type)
            | some finding => { round.add state direct finding with complete := false }
            | none => { round with complete := false }

end Round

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

/-- Whether a conjunct of the `where` of an interface speaks of the module that is known
through the interface, by its text (SP12): a bound whose subject is `Self` or a member from
it, or an equation one side of which is a member from `Self`. A conjunct on a parameter of the
interface is a requirement on whoever applies the interface (SP4, `requiresOfParameters`) and
says nothing here. -/
def speaksOfSelf : Lowered.Constraint → Bool
  | .bound _ subject _ => (selfPath subject).isSome
  | .compare _ .equal left right => (selfPath left).isSome || (selfPath right).isSome
  | .compare .. => false

/-- Whether a term names `Self`. -/
def namesSelf (term : Lowered.Expr) : Bool :=
  term.references.any fun (.reference _ segments) => segments.any fun (.segment step _ _) =>
    step matches .self _

/-- Whether a conjunct of the `where` of an interface requires something of the parameters of
the interface (SP4), by its text: a bound whose subject does not name `Self`, whatever its
sorts name, or a comparison that names `Self` on neither side. Every other conjunct is a
condition on the module that implements the interface: the module is checked against it, and
the reading has of it what `speaksOfSelf` reads. -/
def requiresOfParameters : Lowered.Constraint → Bool
  | .bound _ subject _ => !namesSelf subject
  | .compare _ _ left right => !namesSelf left && !namesSelf right

/-- The value of an operand of a comparison, and none where the operand waits for the value of
a specification-only parameter. Each operand is read by itself, so that an operand that names a
member which the opaque typing does not have is refused whichever side it is written on. -/
def operandValue (env : Env) (term : Lowered.Expr) : CompileM (Option StaticValue) := do
  let (log, stack) := ((← get).log, (← get).stack)
  tryCatchThe Interrupt (some <$> evalAny env term) fun
    | .waiting reason =>
      if reason == unboundSpecificationParameter then do
        modify fun state => { state with log, stack }
        pure none
      else throw (.waiting reason)
    | interrupt => throw interrupt

/-- What a conjunct says in a family (SP12), read in an environment that holds stand-ins: a
bound whose subject is a stand-in of the family gives an application; a bound whose subject
is a fresh type of one gives a sort; an equation gives what `equated` says. A comparison that
is no equation says nothing where `operands` is false; where it is true its operands are read,
so that a member that the opaque typing does not have is refused there as in an equation. An
operand without the value of a specification-only parameter is not waited for where the
comparison writes nothing whatever the value is: in a comparison that is no equation, and in an
equation whose other side is a natural. It is checked where the value is given (SP11). -/
def readConjunct (family : FamilyId) (env : Env) (constraint : Lowered.Constraint)
    (operands : Bool := false) : CompileM (Array Finding) := do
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
    match ← operandValue env left, ← operandValue env right with
    | some a, some b =>
      let state ← get
      return ((equated state (nameOfValue state family a) (nameOfValue state family b)).map
        fun finding => #[finding]).getD #[]
    -- an equation of naturals writes nothing about a module parameter at any value
    | some (.natural _), none | none, some (.natural _) => return #[]
    | _, _ => waitFor unboundSpecificationParameter
  | .compare _ _ left right =>
    if operands then
      discard <| operandValue env left
      discard <| operandValue env right
    return #[]

/-- How a part of a round ended. -/
inductive Attempt (α : Type) where
  | read (value : α)
  /-- The one conjunct that the opaque typing does not read yet: in the `where` of an
  interface, one that names a member of a sort of a fresh type. -/
  | passedOver
  /-- A round that is not `loud` could not read it yet. -/
  | unread

/-- Runs a part of a round. In a round that is `loud` a refusal or a wait is the item's. In
another round the part says nothing yet: what it logged is dropped, and the round counts it.
The one conjunct that is passed over is passed over in both. -/
def attempt {α : Type} (loud passOver : Bool) (read : CompileM α) : CompileM (Attempt α) := do
  -- the two parts of the state that a dropped part is taken back from, and not the state: a
  -- state that is held is copied where the part changes it
  let (log, stack) := ((← get).log, (← get).stack)
  tryCatchThe Interrupt (.read <$> read) fun interrupt => do
    let drop : CompileM Unit := modify fun state => { state with log, stack }
    match interrupt with
    | .waiting reason =>
      if passOver && reason == memberOfFreshType then
        drop
        return .passedOver
      else if loud then throw interrupt
      else
        drop
        return .unread
    | .abandoned | .skipped =>
      if loud then throw interrupt
      else
        drop
        return .unread
    | other => throw other

/-- One round of the reading (SP12), in the family `family`: what the item `found` writes
about its module parameters, read with the stand-ins of the family. `positions` gives each
deployed parameter its index in the family; `env` forms the environment of the item at the
stand-ins, and `plain` is the environment of the declaration alone, for a round whose
stand-ins do not yet let `env` be formed. A conjunct that mentions a specification-only
parameter is a constraint of the specification items of its scope and of no deployed item
(SP11): `specificationItem` says that the item typed is one. `requested` names the item where
the budget of the reading runs out, and `spent` is what the rounds before this one read. -/
def readRound (found : Declaration) (family : FamilyId) (env plain : CompileM Env)
    (positions : Array (Option Nat)) (specificationItem loud : Bool) (requested : ChainFrame)
    (spent : Nat) : CompileM Round := do
  let program ← program
  let modules ← getModules
  let parameters := deployedParameters program found
  let place := (found.name.map (·.span)).getD default
  let limit := (← read).options.budgets.limit .opaqueReading
  let opened := ((← familyAt family).written.map (·.opened)).getD #[]
  let mut round : Round :=
    { written := { opened }, spent
      opened := opened.foldl (init := {}) fun known (index, path, member, arguments, type) =>
        known.insert (index, path, member, arguments) type }
  let env ← match ← attempt loud false env with
    | .read env => pure env
    | _ =>
      round := { round with unread := round.unread + 1 }
      plain
  -- the bounds in place of the parameters
  for index in [0:parameters.size] do
    let some (some position) := positions[index]? | continue
    let (reference, _) := parameters[index]!
    let some lowered := modules.loweredScope? reference.scope | continue
    let some bound := (lowered.bounds[reference.index]?).getD none | continue
    let scopeEnv := { env with file := ((program.scopes[reference.scope]?).map (·.file)).getD env.file }
    for sort in bound.sorts do
      let .reference sortReference := sort | continue
      -- a bound in place is read as the same bound in a `where` is: one that names a
      -- specification-only parameter is read by the specification items alone (SP11)
      if !specificationItem && (← mentionsSpecParameter (.reference sortReference)) then continue
      let outcome ← attempt loud false do
        let (interface, arguments) ← evalInterface scopeEnv sortReference
        let state ← get
        return Finding.application position #[] interface (arguments.map (nameOfValue state family))
      match outcome with
      | .read finding => round := round.add (← get) true finding
      | _ => round := { round with unread := round.unread + 1 }
  -- the `where`s in scope
  for scope in found.scopes do
    let some lowered := modules.loweredScope? scope | continue
    let scopeEnv := { env with file := ((program.scopes[scope]?).map (·.file)).getD env.file }
    for constraint in lowered.constraints do
      let constraint? : Option Lowered.Constraint ← match constraint with
        | .bound span subject sorts =>
          if !specificationItem && (← mentionsSpecParameter subject) then pure none
          else
            let sorts ← sorts.filterM fun
              | .reference reference =>
                return specificationItem || !(← mentionsSpecParameter (.reference reference))
              | _ => pure true
            pure (some (.bound span subject sorts))
        | .compare _ _ left right =>
          if !specificationItem &&
              ((← mentionsSpecParameter left) || (← mentionsSpecParameter right)) then
            pure none
          else pure (some constraint)
      let some constraint := constraint? | continue
      match ← attempt loud false (readConjunct family scopeEnv constraint (operands := true)) with
      | .read findings =>
        for finding in findings do
          round := round.add (← get) true finding
      | _ => round := { round with unread := round.unread + 1 }
  -- the interfaces of the applications found, each once, to any depth
  let mut next := 0
  while next < round.reached.size do
    let reached := round.reached[next]!
    next := next + 1
    round := { round with spent := reached.arguments.foldl (· + ·.size) (round.spent + 1) }
    if round.spent > limit then
      throw (.exhausted (← logExhaustion .opaqueReading requested))
    let interface ← declaration reached.interface
    let written := interfaceConstraints (← get) reached.interface
    let conjuncts := written.filter speaksOfSelf
    -- what the interface requires of its own parameters (SP3, SP4), where the definition
    -- itself writes the application: it is met by what is written. The requirements are the
    -- bounds in place of the parameters and the conjuncts on the parameters
    let direct := reached.direct
    let requirements := if direct then written.filter requiresOfParameters else #[]
    let memberBounds := (← interfaceMembers #[reached.interface]).filterMap fun (_, member) =>
      match member.node with
      | .member (.moduleMember _ name bound) => some (name.text, member.file, bound)
      | _ => none
    if conjuncts.isEmpty && memberBounds.isEmpty && requirements.isEmpty &&
        !(direct && !reached.arguments.isEmpty) then continue
    -- the environment of the interface at this application: `Self` is the stand-in of the
    -- position, and the parameters of the interface are the arguments
    let formed ← attempt loud false do
      let self ← standInOf family reached.index reached.path place
      let arguments ← reached.arguments.mapM (valueOfName family place)
      return { instanceEnv program interface arguments with self? := some (.«module» self) }
    let .read interfaceEnv := formed
      | round := { round with unread := round.unread + 1 }
    if direct then
      let outcome ← attempt loud false do
        checkBounds interfaceEnv interface (program.nameOf reached.interface)
      unless outcome matches .read _ do
        round := { round with unread := round.unread + 1 }
    for constraint in requirements do
      let outcome ← attempt loud false do
        let owner := program.nameOf reached.interface
        if let some message ← checkConstraint interfaceEnv constraint owner then
          refuse "SP12" place
            s!"{message}: the opaque typing knows of a module parameter what the definition writes, and the definition applies `{owner}` without it"
      unless outcome matches .read _ do
        round := { round with unread := round.unread + 1 }
    -- the bounds in place of the module members: the applications of the position below
    for (name, file, bound) in memberBounds do
      let outcome ← attempt loud false do
        let mut findings : Array Finding := #[]
        for (_, boundPath) in ← boundInterfaces { file } bound do
          let (id, values) ← writtenInterface { interfaceEnv with file } boundPath
          let state ← get
          findings := findings.push
            (.application reached.index (reached.path.push name) id (values.map (nameOfValue state family)))
        return findings
      match outcome with
      | .read findings =>
        for finding in findings do
          round := round.add (← get) false finding
      | _ => round := { round with unread := round.unread + 1 }
    -- the conjuncts of the `where` on `Self`
    for constraint in conjuncts do
      match ← attempt loud true (readConjunct family interfaceEnv constraint) with
      | .read findings =>
        for finding in findings do
          round := round.add (← get) false finding
      | .passedOver => pure ()
      | .unread => round := { round with unread := round.unread + 1 }
  -- what the round read last is counted as what it read first is
  if round.spent > limit then
    throw (.exhausted (← logExhaustion .opaqueReading requested))
  return round

/-- Runs a round on a copy of the state (SP12). Of what it does only the allocation of keys
with the families that they name and the count of static steps stay, so a part of it that fails leaves no
diagnostic, no request and no instance; unless `keep` says that the round is the one that the
reading ends with, and then the copy is the state: the round did what a reading in the state
itself would have done. A defect, a static index and a budget that ran out go on. -/
def onCopy {α : Type} (action : CompileM α) (keep : α → Bool) : CompileM (Except Interrupt α) := do
  let saved ← get
  let (outcome, checked) := action.run (← read) saved
  match outcome with
  | .ok value =>
    if keep value then
      set checked
      return .ok value
  | .error (.exhausted exhaustion) =>
    let freeze ← restoreObservations saved checked (reports := false)
    modifyResults (·.reserveNewKeys checked.results)
    throw (.exhausted (freeze exhaustion))
  | _ => pure ()
  modify fun state => { state with staticSteps := checked.staticSteps }
  modifyResults (·.reserveNewKeys checked.results)
  match outcome with
  | .ok value => return .ok value
  | .error (.defect message) => throw (.defect message)
  | .error (.staticIndex name) => throw (.staticIndex name)
  | .error interrupt => return .error interrupt

/-- The family of an item (SP12): its module parameters `parameters`, each with the module of
the instance, and what the item writes about them, found by rounds. Each round makes the
family of what is written so far and reads in it, starting from the family that writes
nothing, until a round finds what its family was made from. A round runs on a copy of the
state. The round that ends the reading, when it read everything, is kept: its copy is the
state. When it could not read a conjunct, the family is read once more in the state itself,
where the refusal or the wait is the item's. `env` and `plain` give the environments of the
item at the stand-ins of a family. -/
def readWritten (found : Declaration) (parameters : Array (ParameterRef × InstanceId))
    (positions : Array (Option Nat)) (specificationItem : Bool)
    (env plain : FamilyId → CompileM Env) (requested : ChainFrame) : CompileM FamilyId := do
  let limit := (← read).options.budgets.limit .opaqueReading
  let mut written : Option Written := none
  let mut earlier : Array (Option Written) := #[]
  let mut spent := 0
  repeat
    spent := spent + 1
    if spent > limit then
      throw (.exhausted (← logExhaustion .opaqueReading requested))
    let family ← internFamily { parameters, written }
    let start := written
    let outcome ← onCopy
      (readRound found family (env family) (plain family) positions specificationItem false requested spent)
      (fun round => some round.written == start && round.unread == 0)
    let round ← match outcome with
      | .ok round => pure round
      | .error interrupt => throw interrupt
    if some round.written == written then
      let last ← if round.unread == 0 then pure round
        else readRound found family (env family) (plain family) positions specificationItem true requested spent
      unless some last.written == written do
        throw (.defect "the opaque typing reads something else in the family that its rounds ended with")
      unless last.complete do waitFor secondApplication
      return family
    if earlier.contains (some round.written) then
      throw (.defect "the rounds of the opaque typing return to a family that they left")
    earlier := earlier.push written
    written := some round.written
    spent := round.spent
  throw (.defect "the rounds of the opaque typing end without a family")

end Zkc.Frontend.Static
