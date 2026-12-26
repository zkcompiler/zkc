module

public import QuodLibrary.Arithmetic.Unit
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Transport.Unit

/-!
# The catalogue of the library

The versions of units that a published statement may speak of, each with its record and its
meaning. It holds the transport of the line and the arithmetic of a field. Its records are the list
that is data (`QuodLibrary.records`), and no two have one name.
-/

namespace QuodLibrary

@[expose] public section

/-- **The catalogue.** -/
def catalogue : Demonstrandum.Catalogue := [Transport.unit, Arithmetic.unit]

/-- The records of the catalogue are the records of the library. -/
theorem catalogue_records : catalogue.records = records := rfl

/-- A name is that of one unit of the catalogue. -/
theorem catalogue_names : (catalogue.records.map (·.name)).Nodup := by decide +kernel

end

end QuodLibrary
