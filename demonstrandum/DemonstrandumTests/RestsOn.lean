module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
A command for the test of what the libraries rest on: it asks the kernel's own account of
every theorem and every definition of the modules of a library, and reads no source.
-/

open Lean Elab Command

/-- Computes the axioms of every theorem and every definition of the modules under the given
roots, whatever its namespace. It is refused where one of them rests on an axiom that is not
one of the three of the library and is not the mark of a hole (an axiom that a module
declares rests on itself, and is refused so), and where it finds none. It reports the ones
that rest on a hole, in the order of their names: the holes, the theorems over them, and the
definitions that compute through them. -/
elab "#rests_on_holes " roots:ident+ : command => do
  let environment ← getEnv
  let roots := roots.map (·.getId)
  let mut found := false
  let mut onHoles : Array Name := #[]
  for (name, info) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    unless roots.any (·.isPrefixOf environment.header.moduleNames[index.toNat]!) do continue
    if name.isInternalDetail then continue
    -- A theorem of another module, and a definition whose body is not exposed, are in a
    -- module's environment with no body, as an axiom is; their axioms are the ones that
    -- were computed where they were checked.
    unless info matches .thmInfo _ | .axiomInfo _ | .defnInfo _ | .opaqueInfo _ do continue
    found := true
    let axioms ← collectAxioms name
    for used in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains used do
        throwError "{name} rests on the axiom {used}"
    if axioms.contains ``sorryAx then onHoles := onHoles.push name
  unless found do throwError "no declaration in a module under these roots"
  logInfo m!"{onHoles.qsort Name.lt}"
