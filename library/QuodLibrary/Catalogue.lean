module

public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Transport.Unit

/-!
# The catalogue of the library

The versions of units that a published statement may speak of, each with its record and its
meaning. It holds the transport of the line. Its records are the list that is data
(`QuodLibrary.records`).
-/

namespace QuodLibrary

@[expose] public section

/-- **The catalogue.** -/
def catalogue : Demonstrandum.Catalogue := [Transport.unit]

/-- The records of the catalogue are the records of the library. -/
theorem catalogue_records : catalogue.records = records := rfl

end

end QuodLibrary
