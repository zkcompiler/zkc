module

public import Demonstrandum.Statement.Ideal.RandomOracle
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Deployment

/-!
# An approved assembly

The author of a statement fixes an assembly in the trusted definition of the goal: a library of
units, the draws and the installed services. A request lists names and cannot supply a
resolver, function, problem, sampler or handler. Resolution checks the complete list,
including unused branches of the interface. It installs only the approved entries.

An approved assembly is a registry of one model (`Assembly.registry`, in
`Demonstrandum.Statement.Registry`): the statement of a goal at an assembly is the statement
over that registry, which asks admission of the scheme, the request's check and the model's
coverage of the goal. An invalid request therefore cannot give a vacuous proof.

The registry of deployments of an assembly is read off its library (`Assembly.deployments`):
the statement layer's readers first, which are always there, and then the readers that its units
supply, unit by unit. A request of names therefore fixes the registry as it fixes the model: the
units that it names supply both.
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

/-- The registry of deployments of the assembly: the statement layer's readers, and then those
that its units supply. -/
def deployments : Deployments :=
  .ofReaders a.library.deploymentReaders a.library.interpretation.ranks.sizes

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

end

end Demonstrandum
