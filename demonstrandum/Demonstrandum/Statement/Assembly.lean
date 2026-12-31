module

public import Demonstrandum.Statement.Ideal.RandomOracle
public import Demonstrandum.Statement.Ownership

/-!
# An approved assembly

The author of a statement fixes an assembly in the trusted definition of the goal: a library of
units, the draws and the installed services. It gives one model (`Assembly.model`).

Whether an assembly is valid is decided (`Assembly.valid`), and the statement of a goal at an
assembly asks for it (`Assembly.Statement`, in `Demonstrandum.Statement.Assembly.Goal`). An assembly
says nothing of a deployment, so that statement takes one beside it.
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

/-- The names of its units, its services and its problems, in the order that it has them. -/
def names : ModelRequest where
  units := a.library.declarations.map (·.name)
  services := a.model.ideals.map (·.service)
  problems := a.model.problems.map (·.1)

/-- Whether an assembly is valid: its units own its vocabulary (`Ownership.valid`), no two of its
services answer one operation, have one state or charge one class (`Ownership.routes`), and no two
of its problems have one name. -/
def valid : Bool :=
  Ownership.valid v a.library.declarations &&
    Ownership.routes a.library.declarations a.names.services &&
    decide a.names.problems.Nodup

end Assembly

end

end Demonstrandum
