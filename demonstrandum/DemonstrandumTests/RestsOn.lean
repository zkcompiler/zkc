module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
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
