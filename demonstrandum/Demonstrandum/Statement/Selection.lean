module

public import Demonstrandum.Statement.Ideal.RandomOracle
public import Demonstrandum.Statement.GoalStatement
public import Demonstrandum.Statement.Ownership

/-!
# An approved assembly and the coverage of a goal

The author of a statement fixes an assembly in the trusted definition of
the goal. A request lists names and cannot supply a resolver, function,
problem, sampler or handler. Resolution checks the complete list, including
unused branches of the interface. It installs only the approved entries.

Coverage is what a model owes a goal before the goal's statement is read at it: the entries
that the game runs are checked and their operations answered, the error has a value, and the
game exists with a player. The statement of a goal at an assembly is the statement over the
registry of its one model (`Demonstrandum.Statement.Registry`), which asks successful
resolution and coverage. An invalid request therefore cannot give a vacuous proof. Generic
arguments about a game may still be proved once for an arbitrary model.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {v : Vocabulary}

/-- The implementation choices of a particular endpoint. -/
structure Assembly (v : Vocabulary) where
  library : Library v
  sampling : Sampling library.interpretation
  services : List (Ideal.Recipe library.interpretation)

namespace Assembly

variable (a : Assembly v)

def model : Model v where
  interpretation := a.library.interpretation
  sampling := a.sampling
  ideals := a.services.map Ideal.Recipe.install
  problems := a.library.units.flatMap (·.problems)

def names : ModelRequest where
  units := a.library.declarations.map (·.name)
  services := a.model.ideals.map (·.service)
  problems := a.model.problems.map (·.1)

/-- Validate the assembly even when its names match the request exactly. -/
def valid : Bool :=
  Ownership.valid v a.library.declarations &&
    Ownership.routes a.library.declarations a.names.services &&
    decide a.names.problems.Nodup

def resolve (request : ModelRequest) : Option (Model v) :=
  if request = a.names ∧ a.valid = true then some a.model else none

end Assembly

namespace Model

variable (m : Model v)

/-- Admission uses the actual code interface, including kind operations. -/
def coversEntry (statement : Bool) (ns : List Nat) (r : Resolved) : Bool :=
  r.checked v statement && ns.length == r.signature.naturals &&
    Execution.covers v m.serviceKeys r

/-- The error must have a value using only the scheme's naturals and
the game's own counters. No solver is available for an advantage term. -/
def coversError (naturals : List Nat) (classes : List Key) : Error → Bool
  | .ratio top bottom => (ratioTerms naturals top bottom).isSome
  | .count charge => classes.contains charge
  | .advantage _ => false
  | .add left right | .mul left right =>
    coversError naturals classes left && coversError naturals classes right

/-- Reuse the game's input check. The verifier needs no prover for
soundness, and completeness checks both entries. -/
def coversPlayers (scheme : Scheme Resolved) (g : Goal Resolved) : Bool :=
  (g.property == Property.soundness && (soundnessInputs scheme g).isSome) ||
  (g.property == Property.completeness && (completenessInputs scheme g).isSome &&
    m.coversEntry false scheme.naturals scheme.prove)

/-- The supported games have no construction or reduction, and their input check refuses a
setup. Naming a problem alone does not implement a solver. Soundness runs the
verifier and relation. Completeness also runs the prover. -/
def coversGoal (scheme : Scheme Resolved) (position : Fin scheme.goals.length) : Bool :=
  let g := scheme.goals[position]
  g.construction.isNone &&
    g.reductions.isEmpty && m.problems.isEmpty &&
    m.coversEntry false scheme.naturals scheme.verify &&
    m.coversEntry true scheme.naturals g.relation &&
    g.relation.signature.interface.keys.isEmpty &&
    coversError scheme.naturals (m.classes.map (·.1)) g.error &&
    m.coversPlayers scheme g

end Model

namespace Assembly

variable (a : Assembly v)

/-- The model that the assembly installs at a request of names, where it covers the goal at a
position: what the statement at the assembly asks of its one model besides the goal's
statement, computed. -/
def select (request : ModelRequest) (scheme : Scheme Resolved)
    (position : Fin scheme.goals.length) : Option (Model v) := do
  let selected ← a.resolve request
  if selected.coversGoal scheme position then some selected else none

end Assembly

end

end Demonstrandum
