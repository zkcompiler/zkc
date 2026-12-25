module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Meta.WHNF
public meta import Lean.Util.CollectAxioms

/-!
Commands for the test of what the libraries rest on. They ask the environment after a build
and read no source: the kernel's own account of every theorem and every definition of the
modules of a library, which modules publish an equation that Lean derived for them, and
which names two modules declare.
-/

open Lean Elab Command

/-- Computes the axioms of every theorem and every definition of the modules under the given
roots that the module of the command sees, whatever its namespace and whatever its name: a
part that Lean generated for a declaration is asked as the rest. It is refused where one of
them rests on an axiom that is not one of the three of the library and is not the mark of a
hole (an axiom that a module declares rests on itself, and is refused so), and where it finds
none. It reports the ones that rest on a hole, in the order of their names: the holes, the
theorems over them, and the definitions that compute through them. A generated part is not
in the report: the declaration that it is a part of is. A private declaration of another
module is not seen by a module that imports it; every declaration over it is, with its
axioms among theirs. -/
elab "#rests_on_holes " roots:ident+ : command => do
  let environment ← getEnv
  let roots := roots.map (·.getId)
  let mut found := false
  let mut onHoles : Array Name := #[]
  for (name, info) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    unless roots.any (·.isPrefixOf environment.header.moduleNames[index.toNat]!) do continue
    -- A theorem of another module, and a definition whose body is not exposed, are in a
    -- module's environment with no body, as an axiom is; their axioms are the ones that
    -- were computed where they were checked.
    unless info matches .thmInfo _ | .axiomInfo _ | .defnInfo _ | .opaqueInfo _ do continue
    found := true
    let axioms ← collectAxioms name
    for used in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains used do
        throwError "{name} rests on the axiom {used}"
    if axioms.contains ``sorryAx && !name.isInternalDetail then onHoles := onHoles.push name
  unless found do throwError "no declaration in a module under these roots"
  logInfo m!"{onHoles.qsort Name.lt}"

/-- The libraries whose declarations a statement is stated over. A declaration of another
package is read by its name alone. -/
private meta def libraries : Array Name := #[`Quod, `Demonstrandum, `QuodLibrary, `QuodSchemes]

/-- What a declaration says, as the environment of the command holds it: its type, the body of a
definition where it is exposed, and the constructors of an inductive type. A theorem, and a
definition whose body is not exposed, say their type alone. -/
private meta def said : ConstantInfo → List Expr × List Name
  | .defnInfo value => ([value.type, value.value], [])
  | .inductInfo value => ([value.type], value.ctors)
  | other => ([other.type], [])

/-- The declarations of the given libraries that a statement names, and those that they name in
turn, each with a hash of what it says. -/
private meta def statedOver (environment : Environment) (libraries : Array Name)
    (statement : Expr) : Array (Name × UInt64) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut pending := statement.getUsedConstants.toList
  let mut found : Array (Name × UInt64) := #[]
  repeat
    match pending with
    | [] => break
    | name :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some index := environment.getModuleIdxFor? name | continue
      unless libraries.any (·.isPrefixOf environment.header.moduleNames[index.toNat]!) do continue
      let some info := environment.find? name | continue
      let (parts, more) := said info
      found := found.push (name, parts.foldl (fun sum part => mixHash sum part.hash) 7)
      pending := more ++
        parts.foldl (fun names part => part.getUsedConstants.toList ++ names) pending
  return found

/-- A hash of a statement together with declarations that it is stated over. -/
private meta def hashOver (statement : Expr) (over : Array (Name × UInt64)) : UInt64 :=
  (over.qsort fun one other => Name.lt one.1 other.1).foldl
    (fun sum (part, parts) => mixHash sum (mixHash (hash part) parts)) statement.hash

/-- Reports, for each of the given holes, a hash of its statement and a hash of the statement
together with every declaration of the libraries that it is stated over, as the module of the
command sees them. The first changes where the hole is restated. The second changes also where
a definition that the statement names, or one below it, changes: the hole then says something
else in the same words. A name that rests on no hole is refused, so a hole that is filled
leaves the command. The hashes are of terms, and say nothing of how a statement reads. -/
elab "#hole_statements " holes:ident+ : command => do
  let environment ← getEnv
  let mut lines : Array (Name × MessageData) := #[]
  for hole in holes do
    let name := hole.getId
    let some info := environment.find? name | throwError "no declaration {name}"
    unless (← collectAxioms name).contains ``sorryAx do throwError "{name} rests on no hole"
    let over := statedOver environment libraries info.type
    let whole := hashOver info.type over
    lines := lines.push (name, m!"{name}: {info.type.hash.toNat}, stated over {over.size} \
      declarations: {whole.toNat}")
  let ordered := lines.qsort (fun one other => Name.lt one.1 other.1)
  logInfo (MessageData.joinSep (ordered.map (·.2)).toList "\n")

/-- The libraries of units, whose declarations the hash of a unit's meaning covers. It stops at
the language and the semantics, which the number of the language names
(`Quod.Datum.languageVersion`). -/
private meta def unitLibraries : Array Name :=
  #[`QuodLibrary, `QuodSchemes, `DemonstrandumTests, `QuodLibraryTests, `QuodSchemesTests]

/-- Refuses a catalogue (`Demonstrandum.Catalogue`) where the hash that the record of a unit has
(`Quod.Datum.UnitRecord.meaning`) is not the hash of the unit's meaning with every declaration of
the libraries of units that it is stated over, and says the hash that belongs there. The kernel
does not tie the two: the hash is of terms, has 64 bits, and shows a change and no more. A
declaration that is no theorem and shows no body here is refused, and so is a meaning that names a
declaration of the module of the command: a change of it would not be seen. -/
elab "#meanings_recorded " catalogue:ident : command => do
  let environment ← getEnv
  let wrong ← liftTermElabM do
    let mut wrong : Array MessageData := #[]
    let mut rest ← Meta.whnfD (← Term.elabTerm catalogue none)
    let mut found := false
    while rest.isAppOfArity ``List.cons 3 do
      found := true
      let unit := rest.appFn!.appArg!
      let whole ← Meta.whnfD unit
      unless whole.getAppNumArgs == 3 do throwError "no unit of a catalogue: {unit}"
      let meaning := whole.getArg! 1
      let record ← Meta.whnfD (whole.getArg! 0)
      let some recorded ← (Meta.evalNat (← Meta.whnfD record.appArg!)).run
        | throwError "the record of {unit} has no numeral as the hash of its meaning"
      if let some name := meaning.getUsedConstants.find?
          (environment.getModuleIdxFor? · |>.isNone) then
        throwError "{unit}: {name} is of this module, and a meaning is read from another"
      let over := statedOver environment unitLibraries meaning
      for (name, _) in over do
        if let some (.axiomInfo value) := environment.find? name then
          unless ← Meta.isProp value.type do throwError "{unit}: the body of {name} is not seen"
      let computed := hashOver meaning over
      unless recorded == computed.toNat do
        wrong := wrong.push m!"{unit}: recorded {recorded}, and its meaning has {computed.toNat}"
      rest ← Meta.whnfD rest.appArg!
    unless found && rest.isAppOf ``List.nil do throwError "no list of units"
    return wrong
  unless wrong.isEmpty do throwError MessageData.joinSep wrong.toList "\n"

/-- Lists the modules, other than the one that declares it, whose published part holds a
declaration below the name of one of the given functions: an equation of the function that
Lean derived in that module, or a part of one. A proof that unfolds a recursive function makes
Lean derive the equations of the whole recursion there. -/
elab "#derives_equations_of " functions:ident+ : command => do
  let environment ← getEnv
  let functions := functions.map (·.getId)
  for function in functions do
    unless environment.contains function do throwError "no declaration {function}"
  let mut modules : Array Name := #[]
  for (name, _) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    let bare := (privateToUserName? name).getD name
    for function in functions do
      if function.isPrefixOf bare && function != bare
          && environment.getModuleIdxFor? function != some index then
        let module := environment.header.moduleNames[index.toNat]!
        unless modules.contains module do modules := modules.push module
  logInfo m!"{modules.qsort Name.lt}"

/-- Whether a name is one that Lean derives for a declaration where a proof first needs it: an
equation of a function, the rule of its recursion, a congruence. -/
private meta def onDemand : Name → Bool
  | .str _ last => last.startsWith "eq_" || ["congr_simp", "congr", "hcongr", "induct",
      "induct_unfolding", "fun_cases", "fun_cases_unfolding", "mutual_induct"].contains last
  | _ => false

/-- Lists the names that two modules under the given roots declare. Lean takes a theorem that
two modules declare with one statement and says nothing, and the module that is loaded first
gives the proof; with two statements, the first module that imports both fails. A part that
Lean generated for a declaration, and an equation that it derives on demand, is made again
wherever it is needed, and is not listed. -/
elab "#declared_twice " roots:ident+ : command => do
  let environment ← getEnv
  let roots := roots.map (·.getId)
  let mut declaredIn : Std.HashMap Name Name := {}
  let mut twice : Array Name := #[]
  for module in environment.header.moduleNames, data in environment.header.moduleData do
    unless roots.any (·.isPrefixOf module) do continue
    for name in data.constNames do
      if name.isInternalDetail || onDemand name then continue
      match declaredIn[name]? with
      | some other => if other != module && !twice.contains name then twice := twice.push name
      | none => declaredIn := declaredIn.insert name module
  logInfo m!"{twice.qsort Name.lt}"
