module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# What the printer relies on

A checked definition has every position in scope, every binder's type equal as data to the
type that its statement gives at the types of its arguments, and every key declared in its own
vocabulary. Nothing here is about security: the rules that a route's premise needs hold by the
type of the readable definition on the formal side.

SKELETON: the signatures are real. HOLE(datum.check): the bodies.
-/

namespace Quod.Datum

public section

/-- Why a datum is refused. -/
inductive CheckError where
  | scope (what : String)
  | type (what : String)
  | undeclared (key : Key)
  | order (what : String)

set_option warn.sorry false in
/-- Whether a definition is one that the printer prints. -/
def Def.check (definition : Def) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a package is one that the printer prints. -/
def Package.check (package : Package) : Except CheckError Unit := sorry

end

end Quod.Datum
