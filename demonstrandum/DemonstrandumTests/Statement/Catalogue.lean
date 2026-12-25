module

import DemonstrandumTests.Support.RestsOn
import DemonstrandumTests.Support.Catalogue

/-!
# The hash of a unit's meaning, compared with its record

`#meanings_recorded` takes a catalogue whose record has the hash of the meaning beside it, and
refuses the same record with another meaning beside it. The two meanings declare the same, so the
kernel takes both units, and the command alone sees the difference.
-/

open DemonstrandumTests.Support.Catalogue

#meanings_recorded right

/--
error: changed: recorded 15933690546360860835, and its meaning has 4078238568255818215
-/
#guard_msgs in
#meanings_recorded wrong
