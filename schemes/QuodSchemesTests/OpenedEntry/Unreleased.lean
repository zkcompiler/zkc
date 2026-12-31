module

public import QuodSchemesTests.OpenedEntry.Abbreviated
public meta import DemonstrandumTests.Support.Published

/-!
# What a release does not take

Each theorem here is true, and speaks of the instance of `QuodSchemes.OpenedEntry.Published` in
one of the two published forms. None is one that a reader can take as it stands, and the list of the
published theorems refuses every one, each for its own reason (`QuodSchemesTests.Support.Releases`),
and with them a definition that takes such a statement. The digest of the instance is that of the
published theorem (`digest_of%`).
-/

namespace QuodSchemesTests.OpenedEntry.Unreleased

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry
open QuodSchemes.OpenedEntry.Published (sound_opening complete_opening prover_number)
open QuodSchemesTests.OpenedEntry.Published (Zeros vectorOf bound)

@[expose] public section

/-! ## In the form, and not to be taken -/

/-- The library's catalogue under another name. -/
def renamed : Catalogue := QuodLibrary.catalogue

/-- A statement at another name for the catalogue. -/
theorem elsewhere : Sound renamed (digest_of% sound_opening)
    plainCarriers .bool vectorOf Zeros bound :=
  sound_opening

/-- A statement that does not show the digest of its prover. -/
theorem unshown : Complete QuodLibrary.catalogue (digest_of% complete_opening)
    proverCode.digestNumber plainCarriers .bool vectorOf Zeros fun _ => 0 :=
  prover_number ▸ complete_opening

/-- A statement whose digest has a digit too many: its value is the last 64 digits. -/
theorem overlong : Sound QuodLibrary.catalogue
    (digest_of% sound_opening + 0x10000000000000000000000000000000000000000000000000000000000000000)
    plainCarriers .bool vectorOf Zeros bound :=
  (by decide +kernel : (digest_of% sound_opening +
    0x10000000000000000000000000000000000000000000000000000000000000000 : DigestNumber) =
      digest_of% sound_opening) ▸ sound_opening

/-- A statement whose name has a character outside ASCII. -/
theorem rejects₁ : Sound QuodLibrary.catalogue (digest_of% sound_opening)
    plainCarriers .bool vectorOf Zeros bound :=
  sound_opening

/-! ## With a form in it, and of neither -/

/-- A statement under a premise. -/
theorem supposing (_ : languageVersion = 1) : Sound QuodLibrary.catalogue
    (digest_of% sound_opening) plainCarriers .bool vectorOf Zeros bound :=
  sound_opening

/-- What takes a statement, and is no theorem. -/
def given (_ : Abbreviated.Rejects) : Nat := 0

/-- A statement by a definition, which is of another module. -/
theorem rejects : Abbreviated.Rejects := sound_opening

/-- One by a structure. -/
theorem checked : Abbreviated.Checked := ⟨sound_opening⟩

/-- One by a definition whose body is not seen here. Whether it says a form is not known here. -/
theorem kept : Abbreviated.Kept := Abbreviated.kept

/-- Two statements in one. -/
theorem twice : Sound QuodLibrary.catalogue (digest_of% sound_opening)
      plainCarriers .bool vectorOf Zeros bound ∧
    Complete QuodLibrary.catalogue (digest_of% complete_opening) proverCode.digestNumber
      plainCarriers .bool vectorOf Zeros (fun _ => 0) :=
  ⟨sound_opening, unshown⟩

end

end QuodSchemesTests.OpenedEntry.Unreleased
