module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Meta.WHNF
public meta import Lean.Util.CollectAxioms
public meta import DemonstrandumTests.Support.TermDigest
import Quod.Datum.Binders
import Quod.Datum.Resolved

/-!
Commands for the test of what the libraries rest on. They ask the environment after a build
and read no source: the kernel's own account of every theorem and every definition of the
modules of a library, what a statement is stated over, which modules publish an equation that
Lean derived for them, and which names two modules declare.
-/

open Lean Elab Command
open Quod.Datum (DigestNumber)
open DemonstrandumTests.Support.TermDigest (Declared Says digestOver)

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

/-! ## Digests of what a declaration says -/

/-- The libraries of the toolchain and of other packages that a digest covers by name alone, which
the toolchain file and the manifest fix. A declaration of a library that is neither here nor of this
package, such as `Lean`, is refused. -/
public meta def DemonstrandumTests.Support.packages : Array Name :=
  #[`Init, `Std, `Batteries, `Mathlib, `Cslib, `PolyFun, `ToMathlib, `VCVio]

/-- The libraries of this package, whose declarations a statement is stated over. -/
private meta def libraries : Array Name :=
  #[`Quod, `Demonstrandum, `QuodLibrary, `QuodSchemes,
    `QuodTests, `DemonstrandumTests, `QuodLibraryTests, `QuodSchemesTests]

open DemonstrandumTests.Support (packages)

/-- What a declaration says, as the environment of the command holds it. A theorem of another
module, and a definition whose body that module does not publish, are in it as an axiom is, with
their type alone: the first is a proof by its type, and the second is a declaration whose body is
not seen. -/
private meta def says (info : ConstantInfo) : MetaM Says := do
  match info with
  | .defnInfo value => return .definition value.type value.value
  | .inductInfo value => return .inductiveType value.type value.numParams value.ctors
  | .ctorInfo value => return .constructor value.type
  | .recInfo value => return .recursor value.type
  | .thmInfo value => return .proof value.type
  | .axiomInfo _ | .opaqueInfo _ | .quotInfo _ =>
    return if ← Meta.isProp info.type then .proof info.type else .unseen info.type

/-- What is under some declarations: those of them that are of the given libraries or of the module
of the command, and those that they name there in turn, in the order of their names. What they name
of the libraries in `named` is left out. The rest is refused, since a change of it would show in no
digest:

- a declaration of any other library;
- a declaration that is no proof and whose body the module of the command does not see, so that what
  it says is not known here, nor what the body names. -/
private meta def under (what : MessageData) (libraries named : Array Name) (names : Array Name) :
    MetaM (Array Declared) := do
  let environment ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut pending := names.toList
  let mut over : Array Declared := #[]
  repeat
    match pending with
    | [] => break
    | name :: rest =>
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      if let some index := environment.getModuleIdxFor? name then
        let module := environment.header.moduleNames[index.toNat]!
        if named.any (·.isPrefixOf module) then continue
        unless libraries.any (·.isPrefixOf module) do
          throwError "{what}: {name} is of {module}, which the digest does not cover"
      let info ← getConstInfo name
      let declaration : Declared := ⟨name, info.levelParams, ← says info⟩
      over := over.push declaration
      pending := declaration.names ++ pending
  let unseen := over.filterMap fun declaration =>
    if declaration.says matches .unseen _ then some declaration.name else none
  unless unseen.isEmpty do
    throwError "{what}: no body is seen here of {unseen.qsort Name.lt}. \
      A module sees the bodies of another that it opens with `import all`, and no module that of \
      an opaque definition."
  return over.qsort fun one other => Name.lt one.name other.name

/-- What `#hole_statements` reports of a declaration. -/
private meta structure Statement where
  /-- The digest of the statement alone. -/
  alone : DigestNumber
  /-- The declarations of the libraries that the statement is stated over. -/
  over : Array Declared
  /-- The digest of the statement with those declarations. -/
  whole : DigestNumber

/-- The declarations of the libraries that a statement is stated over. -/
private meta def statedOver (info : ConstantInfo) : MetaM (Array Declared) :=
  under m!"{privateToUserName info.name}" libraries packages info.type.getUsedConstants

private meta def statement (info : ConstantInfo) : MetaM Statement := do
  let over ← statedOver info
  let digest (over : List Declared) : MetaM DigestNumber :=
    match digestOver info.levelParams info.type over with
    | .ok digest => return digest
    | .error reason => throwError "{info.name}: {reason}"
  return ⟨← digest [], over, ← digest over.toList⟩

/-- Reports, for each of the given holes, a digest of its statement and a digest of the statement
together with every declaration of this package that it is stated over
(`DemonstrandumTests.Support.TermDigest`). The first changes where the hole is restated. The second
changes also where a declaration that the statement names, or one below it, changes: the hole then
says something else in the same words. A statement over a definition whose body is not seen here is
refused. The module of the command opens the module of the definition (`import all`), and is then
built again where the body changes; the body of an opaque definition is seen nowhere. A name that
rests on no hole is refused, so a hole that is filled leaves the command. The digests are of terms,
and say nothing of how a statement reads. -/
elab "#hole_statements " holes:ident+ : command => do
  let mut lines : Array (Name × MessageData) := #[]
  for hole in holes do
    let name := hole.getId
    let some info := (← getEnv).find? name | throwError "no declaration {name}"
    unless (← collectAxioms name).contains ``sorryAx do throwError "{name} rests on no hole"
    let stated ← liftTermElabM <| statement info
    lines := lines.push (name, m!"{name}: 0x{stated.alone.hex}, stated over {stated.over.size} \
      declarations: 0x{stated.whole.hex}")
  let ordered := lines.qsort (fun one other => Name.lt one.1 other.1)
  logInfo (MessageData.joinSep (ordered.map (·.2)).toList "\n")

/-- Refuses two declarations of which `#hole_statements` would report one digest, of the statement
alone or with what it is stated over. It asks for no hole, so a test of that command needs none. -/
elab "#stated_apart " one:ident other:ident : command => do
  let reported (declaration : Ident) : CommandElabM Statement := do
    let name ← liftCoreM <| resolveGlobalConstNoOverload declaration
    liftTermElabM <| do statement (← getConstInfo name)
  let first ← reported one
  let second ← reported other
  if first.alone == second.alone || first.whole == second.whole then
    throwError "one digest is reported of {one.getId} and {other.getId}"

/-- Reports the libraries that have a declaration in the digest of a statement with what it is
stated over, in the order of their names. What the statement names of a library that is not in the
report is in the digest by name alone. It asks for no hole, so a test of `#hole_statements` needs
none. -/
elab "#stated_over " stated:ident : command => do
  let environment ← getEnv
  let name ← liftCoreM <| resolveGlobalConstNoOverload stated
  let mut roots : Array Name := #[]
  for declaration in ← liftTermElabM (do statedOver (← getConstInfo name)) do
    let module := match environment.getModuleIdxFor? declaration.name with
      | some index => environment.header.moduleNames[index.toNat]!
      | none => environment.mainModule
    unless roots.contains module.getRoot do roots := roots.push module.getRoot
  logInfo m!"{roots.qsort Name.lt}"

/-! ## The programs under a statement -/

/-- The types of code: a statement of the language, what is made of statements in a definition, a
package and code in hand, and code over variables. -/
private meta def typesOfCode : Array Name :=
  #[``Quod.Datum.Statement, ``Quod.Datum.Body, ``Quod.Datum.Def, ``Quod.Datum.Package,
    ``Quod.Datum.Resolved, ``Quod.Datum.ResolvedPackage, ``Quod.Datum.Binders.Code,
    ``Quod.Datum.Binders.Round]

/-- The fields of a type that are no proofs, each with what is named in the type of what it gives at
its parameters. A field goes by its name under the type, or under the constructor where the type has
more than one. -/
private meta def fieldsOf (type : InductiveVal) : MetaM (Array (Name × Array Name)) := do
  let mut fields : Array (Name × Array Name) := #[]
  for constructor in type.ctors do
    let owner := privateToUserName (if type.ctors.length = 1 then type.name else constructor)
    fields := fields ++ (← Meta.forallTelescope (← getConstInfo constructor).type fun given _ =>
      (given.extract type.numParams given.size).filterMapM fun field => do
        let typed ← Meta.inferType field
        if ← Meta.isProp typed then return none
        let gives ← Meta.forallTelescope typed fun _ result => return result.getUsedConstants
        return some (owner ++ (← field.fvarId!.getUserName), gives))
  return fields

/-- The types of code with the types that are one by a definition among the given declarations. With
`held` they are also the types that hold code: those of the declarations with a field that is code,
or gives it, or holds it in turn. -/
private meta def typesWithCode (names : Array Name) (held : Bool) :
    MetaM (Std.HashSet Name) := do
  let mut types : Array (Name × Array Name) := #[]
  for name in names do
    match ← getConstInfo name with
    | .inductInfo type => if held then types := types.push (name, (← fieldsOf type).flatMap (·.2))
    | .defnInfo info =>
      if ← Meta.forallTelescopeReducing info.type fun _ result => return result.isSort then
        types := types.push (name, ← Meta.lambdaTelescope info.value fun _ body =>
          Meta.forallTelescope body fun _ result => return result.getUsedConstants)
    | _ => pure ()
  let mut found : Std.HashSet Name := .ofArray typesOfCode
  repeat
    let more := types.filter fun (name, gives) => !found.contains name && gives.any found.contains
    if more.isEmpty then break
    found := found.insertMany (more.map (·.1))
  return found

/-- **The programs that some statements share with what a declaration is made of**: of what stands
under both, the definitions that are code or hold it, or give one of these at their parameters. They
come in the order of the names. What a declaration is made of is what its type and its body name of
the libraries, and what that names in turn. The parts that Lean makes of a definition or of a type
are left out, since what they are parts of is there.

A program is seen here wherever it stands, also where something names it and makes nothing of it. It
is seen by its name: a copy of it under another name is another program. -/
public meta def DemonstrandumTests.Support.sharedPrograms (maker : Name) (stated : Array Name) :
    MetaM (Array Name) := do
  let environment ← getEnv
  let made := Std.HashSet.ofArray ((← under m!"{maker}" libraries packages #[maker]).map (·.name))
  let mut both : Std.HashSet Name := {}
  for name in stated do
    for declaration in ← statedOver (← getConstInfo name) do
      if made.contains declaration.name then both := both.insert declaration.name
  let code ← typesWithCode made.toArray true
  let programs ← both.toArray.filterMapM fun name => do
    let .defnInfo info ← getConstInfo name | return none
    let written := privateToUserName name
    if written.isInternalDetail || isAuxRecursor environment name.getPrefix then return none
    let gives ← Meta.forallTelescopeReducing info.type fun _ result =>
      return result.getUsedConstants
    return if gives.any code.contains then some written else none
  return programs.qsort Name.lt

/-- Reports the programs that some statements share with what a declaration is made of
(`DemonstrandumTests.Support.sharedPrograms`). -/
elab "#shared_programs " "with " maker:ident " in " stated:ident+ : command => liftTermElabM do
  let maker ← realizeGlobalConstNoOverloadWithInfo maker
  let names ← stated.mapM (realizeGlobalConstNoOverloadWithInfo ·)
  logInfo m!"{← DemonstrandumTests.Support.sharedPrograms maker names}"

/-- **The places of code under some statements**: of each type that the statements are stated over,
and that is no type of code itself, the fields that are code or give it at their parameters. They
come in the order of the names, each under its type, or under the constructor where the type has
more than one.

A program under a statement is a program of something by the place that it has there. So a type that
gets a place for another program is seen, whatever the names of the programs are, and a type of code
that is not known here is seen by its own fields. A field of bytes is not seen as a place. -/
public meta def DemonstrandumTests.Support.placesOfCode (stated : Array Name) :
    MetaM (Array Name) := do
  let mut over : Std.HashSet Name := {}
  for name in stated do
    over := over.insertMany ((← statedOver (← getConstInfo name)).map (·.name))
  let code ← typesWithCode over.toArray false
  let mut places : Array Name := #[]
  for name in over do
    let .inductInfo type ← getConstInfo name | continue
    if code.contains name then continue
    places := places ++ (← fieldsOf type).filterMap fun (field, gives) =>
      if gives.any code.contains then some field else none
  return places.qsort Name.lt

/-- Reports the places of code under some statements (`DemonstrandumTests.Support.placesOfCode`). -/
elab "#places_of_code " stated:ident+ : command => liftTermElabM do
  let names ← stated.mapM (realizeGlobalConstNoOverloadWithInfo ·)
  logInfo m!"{← DemonstrandumTests.Support.placesOfCode names}"

/-- `#variants_apart stated … end … end` takes two variants of a module, each given by what it
declares, in which `stated` has the same words and something under it is another. It refuses them
where `#hole_statements` would report two digests of the statement alone, or one digest of the
statement with what it is stated over. The declarations of a variant are elaborated after the module
of the command and taken back, so both variants declare the same names. -/
syntax "#variants_apart " ident (ppLine !"end" command)* "end" (ppLine !"end" command)* "end" :
  command

elab_rules : command
  | `(#variants_apart $stated $[$one]* end $[$other]* end) => do
    let reported (declarations : Array (TSyntax `command)) : CommandElabM Statement :=
      withoutModifyingEnv do
        for declaration in declarations do elabCommand declaration
        let name ← liftCoreM <| resolveGlobalConstNoOverload stated
        liftTermElabM <| do statement (← getConstInfo name)
    let first ← reported one
    let second ← reported other
    unless first.alone == second.alone do
      throwError "{stated.getId} is stated in other words in the two variants"
    if first.whole == second.whole then
      throwError "one digest is reported of {stated.getId} in the two variants"

/-- The libraries of the language, of the semantics and of the published statements. -/
private meta def languageLibraries : Array Name := #[`Quod, `Demonstrandum]

/-- The libraries of units, whose declarations the digest of a unit's meaning covers. -/
private meta def unitLibraries : Array Name :=
  #[`QuodLibrary, `QuodSchemes, `DemonstrandumTests, `QuodLibraryTests, `QuodSchemesTests]

/-- The libraries of which a meaning may name a declaration that its digest covers by name alone:
the language and the semantics, of which `#language_recorded` reports a digest beside the number of
the language, and the packages. -/
private meta def namedLibraries : Array Name := languageLibraries ++ packages

/-- The 64 digits of a number of 32 bytes. -/
private meta def digits (number : Nat) : String :=
  let short := String.ofList (Nat.toDigits 16 number)
  "".pushn '0' (64 - short.length) ++ short

/-- Refuses a catalogue (`Demonstrandum.Catalogue`) where the number that the record of a unit has
(`Quod.Datum.UnitRecord.meaning`) is not the digest of the unit's meaning with every declaration of
the libraries of units that it is stated over (`DemonstrandumTests.Support.TermDigest`), and says
the digest that belongs there. The kernel does not tie the two: no theorem says that a record has
the digest of its meaning, and this command does.

What the digest would not cover is refused: a declaration that is no theorem and shows no body here,
a declaration of a module of another library than those of units and those that are covered by name,
a declaration of the module of the command, and a meaning at a universe level that is not
determined. -/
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
      unless whole.isAppOf `Demonstrandum.CatalogueUnit.mk do
        throwError "no unit of a catalogue: {unit}"
      let meaning := whole.getArg! 1
      let record ← Meta.whnfD (whole.getArg! 0)
      let some recorded ← (Meta.evalNat (← Meta.whnfD
          (← Meta.mkAppM ``Fin.val #[record.appArg!]))).run
        | throwError "the record of {unit} has no numeral as the digest of its meaning"
      if let some name := meaning.getUsedConstants.find?
          (environment.getModuleIdxFor? · |>.isNone) then
        throwError "{unit}: {name} is of this module, and a meaning is read from another"
      let over ← under m!"{unit}" unitLibraries namedLibraries meaning.getUsedConstants
      match digestOver [] meaning over.toList with
      | .error reason => throwError "{unit}: {reason}"
      | .ok computed =>
        unless recorded == computed.val do
          wrong := wrong.push
            m!"{unit}: recorded 0x{digits recorded}, and its meaning has 0x{computed.hex}"
      rest ← Meta.whnfD rest.appArg!
    unless found && rest.isAppOf ``List.nil do throwError "no list of units"
    return wrong
  unless wrong.isEmpty do throwError MessageData.joinSep wrong.toList "\n"

/-- Reports the number of the language (`Quod.Datum.languageVersion`) with a digest of what it
stands for: every declaration of `Quod` and of `Demonstrandum` that is under the given ones, through
the libraries of units too. Where the digest changes, a program or a statement about one may mean
something else, or a hash may have another answer, and then the number takes the next value. Where
the change says the same in other words, the digest alone moves. So it does before a release is
given out where every published statement says of its instance at least what it said. No command
tells the cases apart. A declaration under the given ones whose body is not seen here is refused. -/
elab "#language_recorded " declarations:ident+ : command => do
  let environment ← getEnv
  let roots ← declarations.mapM fun declaration =>
    liftCoreM <| resolveGlobalConstNoOverload declaration
  let (version, over) ← liftTermElabM do
    let some version ← (Meta.evalNat (← Meta.whnfD (.const `Quod.Datum.languageVersion []))).run
      | throwError "the number of the language is no numeral"
    return (version, ← under m!"the language" libraries packages roots)
  let language := over.filter fun declaration =>
    match environment.getModuleIdxFor? declaration.name with
    | some index =>
      languageLibraries.any (·.isPrefixOf environment.header.moduleNames[index.toNat]!)
    | none => false
  match digestOver [] (mkRawNatLit version) language.toList with
  | .error reason => throwError reason
  | .ok digest =>
    logInfo m!"language {version}: 0x{digest.hex}, over {language.size} declarations"

/-! ## Equations and names -/

/-- Lists the modules, other than the one that declares it, that hold a declaration below the name
of one of the given functions: an equation of the function that Lean derived in that module, or a
part of one. Of a module it reads what the module of the command sees: the published part, and the
whole of a module that is opened (`import all`). A proof that unfolds a recursive function makes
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
equation of a function or of a `match`, the rule of its recursion, a congruence. The forms are the
toolchain's own, with a number where it counts them, so a theorem that a source names `eq_of_same`
is not one of them. -/
private meta def onDemand : Name → Bool
  | .str _ last =>
    ["eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "mutual_induct",
      "mutual_induct_unfolding", "fun_cases", "fun_cases_unfolding"].contains last ||
    ["eq_", "congr_eq_", "hcongr_"].any fun counted =>
      last.startsWith counted && (last.drop counted.length).isNat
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
