module

public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibrary.Transport.Spec

/-!
# The unit of the line with the reader of commitments

The record of the line's unit that supplies, after the reader of the line, the reader of
deployments that give the kinds of oracle message a commitment (`commitmentReader`), at the units
of commitments served. A library that holds this record reads both forms of deployment over its
line. The units that own the hashes of the commitments are records of their own.
-/

namespace QuodLibrary.Transport

open Demonstrandum

@[expose] public section

/-- The record of the line's unit with the reader of the line and the reader of the line with
commitments at the units served. -/
def entryCommitted (carrier : Carriers) (width capacity : Nat) (served : List ServedUnit) :
    UnitSpec carrier :=
  { entry carrier width capacity with
    deploymentReaders := [lineReader width capacity, commitmentReader width capacity served] }

end

end QuodLibrary.Transport
