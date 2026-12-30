module

public import QuodSchemesTests.RepeatedRound.Abbreviated
public meta import DemonstrandumTests.Support.Published

/-!
# What a release does not take

Each theorem here is true, and speaks of the instance of `QuodSchemes.RepeatedRound.Published` in
one of the two published forms. None is one that a reader can take as it stands, and the list of the
published theorems refuses every one, each for its own reason (`QuodSchemesTests.Support.Releases`),
and with them a definition that takes such a statement. The digest of the instance is that of the
published theorem (`digest_of%`).
-/

namespace QuodSchemesTests.RepeatedRound.Unreleased

open Demonstrandum Quod.Datum QuodSchemes.RepeatedRound
open QuodSchemes.RepeatedRound.Published (sound_bytes complete_bytes prover_number)

@[expose] public section

/-! ## In the form, and not to be taken -/

/-- The library's catalogue under another name. -/
def renamed : Catalogue := QuodLibrary.catalogue

/-- A statement at another name for the catalogue. -/
theorem elsewhere : Sound renamed (digest_of% sound_bytes)
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound_bytes

/-- A statement that does not show the digest of its prover. -/
theorem unshown : Complete QuodLibrary.catalogue (digest_of% complete_bytes) proverCode.digestNumber
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true) fun _ => 0 :=
  prover_number ▸ complete_bytes

/-- A statement whose digest has a digit too many: its value is the last 64 digits. -/
theorem overlong : Sound QuodLibrary.catalogue
    (digest_of% sound_bytes + 0x10000000000000000000000000000000000000000000000000000000000000000)
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  (by decide +kernel : (digest_of% sound_bytes +
    0x10000000000000000000000000000000000000000000000000000000000000000 : DigestNumber) =
      digest_of% sound_bytes) ▸ sound_bytes

/-- A statement whose name has a character outside ASCII. -/
theorem rejects₁ : Sound QuodLibrary.catalogue (digest_of% sound_bytes)
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound_bytes

/-! ## With a form in it, and of neither -/

/-- A statement under a premise. -/
theorem supposing (_ : languageVersion = 1) : Sound QuodLibrary.catalogue
    (digest_of% sound_bytes) plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256)) :=
  sound_bytes

/-- What takes a statement, and is no theorem. -/
def given (_ : Abbreviated.Rejects) : Nat := 0

/-- A statement by a definition, which is of another module. -/
theorem rejects : Abbreviated.Rejects := sound_bytes

/-- One by a structure. -/
theorem checked : Abbreviated.Checked := ⟨sound_bytes⟩

/-- One by a definition whose body is not seen here. Whether it says a form is not known here. -/
theorem kept : Abbreviated.Kept := Abbreviated.kept

/-- Two statements in one. -/
theorem twice : Sound QuodLibrary.catalogue (digest_of% sound_bytes)
      plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
      (fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 256))) ∧
    Complete QuodLibrary.catalogue (digest_of% complete_bytes) proverCode.digestNumber
      plainCarriers .bool (.bounded 256) (fun claim _ => claim = true) (fun _ => 0) :=
  ⟨sound_bytes, unshown⟩

end

end QuodSchemesTests.RepeatedRound.Unreleased
