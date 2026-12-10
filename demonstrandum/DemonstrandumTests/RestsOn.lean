module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
A command for the test of what the libraries rest on: it asks the kernel's own account of
every theorem under the given namespaces, and of every definition whose body is not exposed,
and reads no source.
-/

open Lean Elab Command

/-- Computes the axioms of every theorem under the given namespaces, and of every definition
there whose body another module does not see. It is refused where one of them rests on an
axiom that is not one of the three of the library and is not the mark of
a hole (an axiom that is declared under the namespaces rests on itself, and is refused so),
and where it finds none. It reports the ones that rest on a hole, in the order of their
names. -/
elab "#theorems_on_holes " roots:ident+ : command => do
  let environment ← getEnv
  let roots := roots.map (·.getId)
  let mut found := false
  let mut onHoles : Array Name := #[]
  for (name, info) in environment.constants.toList do
    -- A theorem of another module, and a definition whose body is not exposed, are in a
    -- module's environment with no body, as an axiom is; their axioms are the ones that
    -- were computed where they were checked.
    unless info matches .thmInfo _ | .axiomInfo _ do continue
    unless roots.any (·.isPrefixOf name) do continue
    if name.isInternalDetail then continue
    found := true
    let axioms ← collectAxioms name
    for used in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains used do
        throwError "{name} rests on the axiom {used}"
    if axioms.contains ``sorryAx then onHoles := onHoles.push name
  unless found do throwError "no theorem under these namespaces"
  logInfo m!"{onHoles.qsort Name.lt}"
