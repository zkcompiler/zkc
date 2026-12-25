module

public import QuodLibrary.Transport.Unit

/-!
# The catalogue of the library

The versions of units that a published statement may speak of, each with its record and its
meaning. It holds the transport of the line.
-/

namespace QuodLibrary

@[expose] public section

/-- **The catalogue.** -/
def catalogue : Demonstrandum.Catalogue := [Transport.unit]

end

end QuodLibrary
