module

public import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Law

/-!
# The environment of a linked instance fits its header

A run of a linked description, and its decision, are at the meanings of what fills its slots and
packages. Where the filling is checked, that environment fits the place of the header, at every
size (`fits_checked_instance`): what the check asks of a step holds where the step runs.
-/

namespace Demonstrandum

open Quod.Datum

public section

/-- **The environment of a linked instance fits its header**, at any naturals as many as the
header has, where what fills its slots and packages is checked code. -/
theorem fits_checked_instance {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    {header : Header} (rules : ∀ rule ∈ header.rules, rule.1 = true)
    (holds : vocabulary.holds header.vocabulary = true) {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)} {own : List Nat}
    (fitted : header.fits vocabulary own.length families interfaces slots packages = true)
    (slotsChecked : checkedAll vocabulary false slots = true)
    (packagesChecked : checkedPackages vocabulary false packages = true) {count : Nat}
    {naturals : List Nat} (counted : naturals.length = count) :
    Fits I ⟨header.vocabulary, count, header.families, header.interfaces, header.slots,
      header.packages, false, none⟩
      interfaces
      ⟨families.map (Ty.family own [] []), meanings I own slots, packageMeanings I own packages⟩
      naturals :=
  fits_instance I header count false rules holds families interfaces slots packages own fitted
    (meanings_safe I false slots slotsChecked)
    (packageMeanings_safe I false packages packagesChecked) naturals counted

end

end Demonstrandum
