module

import DemonstrandumTests.Support.RestsOn
import DemonstrandumTests.Support.Catalogue
meta import DemonstrandumTests.Support.TermDigest

/-!
# The digest of a unit's meaning, compared with its record

`#meanings_recorded` takes a catalogue whose record has the digest of the meaning beside it, and
refuses the same record with another meaning beside it. The two meanings declare the same, so the
kernel takes both units, and the command alone sees the difference. It sees a numeral and a key in
full, and refuses a meaning that its digest would not cover.

The digest is that of `DemonstrandumTests.Support.TermDigest`, which `#hole_statements` reports too.
Its controls are here: at the terms (`digestOver`), and at the statements of declarations
(`#stated_apart`).
-/

namespace DemonstrandumTests.Statement.Catalogue

open Demonstrandum Quod.Datum DemonstrandumTests.Support.Catalogue
open DemonstrandumTests.Support.TermDigest (digestOver)
open Lean (mkApp2 mkConst mkRawNatLit mkStrLit)

#meanings_recorded right

/--
error: changed: recorded 0xcfef4b8f3cdfdff6e33c6aaf005208aa51c94c05e26e062bfdea285868f930f6,
and its meaning has 0xd34528052a71788b261a5d2d280afc95dab9f26e1666a467122f77a78db38d4a
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded wrong

/-! Two numerals that differ by `2 ^ 64`, and two keys that differ before their last eight bytes, are
told apart where nothing else differs. -/

#meanings_recorded firsts

/-- error: far: recorded 0x12c0db7b3e1aaa94 -/
#guard_msgs (substring := true) in
#meanings_recorded justFar

/-- error: zone: recorded 0x81a426b6cfa5dc77 -/
#guard_msgs (substring := true) in
#meanings_recorded justZone

/-! A meaning is refused where a declaration under it shows no body here, is of a library that the
digest does not cover, or is of the module of the command. -/

/-- error: overUnseen: the body of DemonstrandumTests.Support.Catalogue.single is not seen -/
#guard_msgs in
#meanings_recorded unseen

/--
error: overTests: QuodTests.Deployment.byteVocabulary is of QuodTests.Support.Deployment,
which the digest does not cover
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded uncovered

/-- Whether a capacity is one. -/
public def one (capacity : Nat) : Bool := capacity == 1

def overHere : CatalogueUnit := guarded 0 fun _ capacity => one capacity
def ofHere : Demonstrandum.Catalogue := [overHere]

/--
error: overHere: DemonstrandumTests.Statement.Catalogue.one is of this module,
and a meaning is read from another
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded ofHere

/-! ## The digest of terms -/

-- The bytes of the numeral 5 with no declaration are the text of the domain with its length, a
-- record of the kind 18 that holds 5, and the last record, of the kind 21, that says the place of
-- the first and an empty list. Their SHA-256, computed by another program.
#guard (digestOver (mkRawNatLit 5) []).hex ==
  "371a3b8667ea5965111c49ff3498f5dc8588f28f6ef7e142988293d074b8a76c"

-- A numeral, a string and a name are seen in full, in the term and in what a declaration says.
#guard digestOver (mkRawNatLit 5) [] != digestOver (mkRawNatLit (5 + 2 ^ 64)) []
#guard digestOver (mkStrLit "a") [] != digestOver (mkStrLit "b") []
#guard digestOver (mkConst `a.b) [] != digestOver (mkConst `c.b) []
#guard digestOver (mkConst `a) [(`a, [mkRawNatLit 5])] !=
  digestOver (mkConst `a) [(`a, [mkRawNatLit (5 + 2 ^ 64)])]

-- The order of two arguments is seen, and so is under which name a declaration says a term.
#guard digestOver (mkApp2 (mkConst `f) (mkRawNatLit 1) (mkRawNatLit 2)) [] !=
  digestOver (mkApp2 (mkConst `f) (mkRawNatLit 2) (mkRawNatLit 1)) []
#guard digestOver (mkConst `a) [(`a, [mkRawNatLit 5]), (`b, [])] !=
  digestOver (mkConst `a) [(`a, []), (`b, [mkRawNatLit 5])]

-- The name of a bound variable, how an argument is given, and a note in a term are not written.
#guard digestOver (.lam `x (mkConst `Nat) (.bvar 0) .default) [] ==
  digestOver (.lam `y (mkConst `Nat) (.mdata {} (.bvar 0)) .implicit) []

/-! Two statements that differ by `2 ^ 64` in a numeral, or in a key before its last eight bytes, are
told apart by what `#hole_statements` reports. -/

theorem near : (5 : Nat) = 5 := rfl
theorem far : (18446744073709551621 : Nat) = 18446744073709551621 := rfl
theorem line : key% "line.bytes" = key% "line.bytes" := rfl
theorem zone : key% "zone.bytes" = key% "zone.bytes" := rfl

#stated_apart near far
#stated_apart line zone

theorem nearAgain : (5 : Nat) = 5 := by decide

/-- error: one digest is reported of near and nearAgain -/
#guard_msgs in
#stated_apart near nearAgain

end DemonstrandumTests.Statement.Catalogue
