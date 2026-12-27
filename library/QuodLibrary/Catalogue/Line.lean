module

public import QuodLibrary.Catalogue

/-!
# The line in the catalogue of the library

The catalogue holds the transport of the line under its name. What the library proves of a scheme
over the line at any catalogue that does (`QuodSchemes.OverLine.sound_of_record`) holds at the
library's own by this.
-/

namespace QuodLibrary

public section

/-- **The catalogue of the library holds the transport of the line under its name.** -/
theorem catalogue_line :
    catalogue.find? (·.record.name = Transport.record.name) = some Transport.unit := rfl

end

end QuodLibrary
