module

public import QuodLibrary.Arithmetic.Datum
public import QuodLibrary.Arithmetic.Version2.Datum
public import QuodLibrary.Clear.Datum
public import QuodLibrary.Flat.Datum
public import QuodLibrary.HashTree.Datum
public import QuodLibrary.PrimeGroup.Datum
public import QuodLibrary.Transport.Datum

/-!
# The records of the units of the library

The records of the versions of units that the catalogue of the library holds, as data. A tool that
reads a text or closes a deployment needs these and no meaning. The catalogue has a meaning for each
(`QuodLibrary.Catalogue`).
-/

namespace QuodLibrary

@[expose] public section

/-- **The records of the units of the library.** -/
def records : List Quod.Datum.UnitRecord :=
  [Transport.record, Arithmetic.record, Arithmetic.Version2.record, PrimeGroup.record,
    HashTree.record, Flat.record, Clear.record]

end

end QuodLibrary
