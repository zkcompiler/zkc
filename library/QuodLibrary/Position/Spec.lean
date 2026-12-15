module

public import QuodLibrary.Position.Datum
public import Demonstrandum.Statement.Ownership

/-!
# The meaning of the sum of positions

Of two positions below a bound, the sum at the bound: the remainder of the sum of their naturals
at the bound, which is the sum of two values of `Fin` at the bound.
-/

namespace QuodLibrary.Position

open Quod.Datum Demonstrandum

@[expose] public section

/-- The meaning of the unit's function over any carriers. -/
def entry (carrier : Carriers) : UnitSpec carrier where
  declarations := declarations
  functions :=
    ((.total fun _ (first, second, ()) => Fin.add first second :
        FunctionMeaning carrier add), ())

end

end QuodLibrary.Position
