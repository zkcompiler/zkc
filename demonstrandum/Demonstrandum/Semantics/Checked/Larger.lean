module

public import Quod.Description.Linked
import Demonstrandum.Semantics.Checked.Operation
import Quod.Datum.Check.Header

/-!
# What is checked in a vocabulary is checked in a larger one

The check of code in hand asks three things of the vocabulary of its use: that it holds the
vocabulary of each item, that the types and operations which fill an item are declared there, and
that a type which fills a coin type is one. A vocabulary that holds another has all of these where
the other has them. So a definition in hand (`Resolved.checked_of_holds`), and the program that
projection gives from a linked description (`ResolvedDescription.program?_of_holds`), are checked
once, in the vocabulary of the units that they mention, and read in every vocabulary that holds it.
-/

namespace Quod.Datum

open Demonstrandum

public section

variable {whole part : Vocabulary}

/-- A written type that names what the part declares names what the whole declares. -/
private theorem declares_of_holds (held : whole.holds part = true)
    (classes : Nat → Option TypeClass) (type : Ty) (declared : part.declares classes type = true) :
    whole.declares classes type = true :=
  (Vocabulary.declares_eq held type (Vocabulary.mentions_of_declares type declared)).symm.trans
    declared

/-- An instance that fits in the part fits in the whole. -/
theorem Header.fits_of_holds (held : whole.holds part = true) {header : Header} {naturals : Nat}
    {families : List Ty} {interfaces : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    (fits : header.fits part naturals families interfaces slots packages = true) :
    header.fits whole naturals families interfaces slots packages = true := by
  unfold Header.fits at fits ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at fits ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨apart, counted⟩, types⟩, bound⟩, keys⟩, slots⟩, filled⟩, packages⟩, packed⟩ := fits
  refine ⟨⟨⟨⟨⟨⟨⟨⟨apart, counted⟩, fun entry member => ?_⟩, bound⟩,
    fun entry member key inside => ?_⟩, slots⟩, filled⟩, packages⟩, packed⟩
  · obtain ⟨forms, admitted⟩ := types entry member
    refine ⟨?_, admitsWritten_of_holds held _ _ _ admitted⟩
    unfold Vocabulary.forms at forms ⊢
    rw [Bool.and_eq_true] at forms ⊢
    exact ⟨forms.1, declares_of_holds held _ _ forms.2⟩
  · obtain ⟨admits, declared⟩ := keys entry member key inside
    refine ⟨admits, ?_⟩
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp declared
    exact Option.isSome_iff_exists.mpr ⟨_, Vocabulary.operationInScope?_of_holds held found⟩

mutual

/-- **Code in hand that is checked in a vocabulary is checked in every one that holds it.** -/
theorem Resolved.checked_of_holds (held : whole.holds part = true) {statement : Bool} :
    (code : Resolved) → code.checked part statement = true → code.checked whole statement = true
  | .mk _ _ _ _ slots packages, checked => by
    rw [Resolved.checked] at checked ⊢
    simp only [Bool.and_eq_true] at checked ⊢
    obtain ⟨⟨⟨⟨holds, passes⟩, fits⟩, filled⟩, packed⟩ := checked
    exact ⟨⟨⟨⟨Vocabulary.holds_trans held holds, passes⟩, Header.fits_of_holds held fits⟩,
      checkedAll_of_holds held slots filled⟩, checkedPackages_of_holds held packages packed⟩

/-- A package in hand that is checked in a vocabulary is checked in every one that holds it. -/
theorem ResolvedPackage.checked_of_holds (held : whole.holds part = true) {statement : Bool} :
    (package : ResolvedPackage) → package.checked part statement = true →
      package.checked whole statement = true
  | .mk _ _ _ _ slots packages, checked => by
    rw [ResolvedPackage.checked] at checked ⊢
    simp only [Bool.and_eq_true] at checked ⊢
    obtain ⟨⟨⟨⟨holds, passes⟩, fits⟩, filled⟩, packed⟩ := checked
    exact ⟨⟨⟨⟨Vocabulary.holds_trans held holds, passes⟩, Header.fits_of_holds held fits⟩,
      checkedAll_of_holds held slots filled⟩, checkedPackages_of_holds held packages packed⟩

/-- The same of the definitions that fill slots. -/
theorem checkedAll_of_holds (held : whole.holds part = true) {statement : Bool} :
    (slots : List (Resolved × List Size)) → checkedAll part statement slots = true →
      checkedAll whole statement slots = true
  | [], _ => by rw [checkedAll]
  | (filler, _) :: rest, checked => by
    rw [checkedAll, Bool.and_eq_true] at checked ⊢
    exact ⟨Resolved.checked_of_holds held filler checked.1,
      checkedAll_of_holds held rest checked.2⟩

/-- The same of the packages that fill slots. -/
theorem checkedPackages_of_holds (held : whole.holds part = true) {statement : Bool} :
    (packages : List (ResolvedPackage × List Size)) →
      checkedPackages part statement packages = true →
        checkedPackages whole statement packages = true
  | [], _ => by rw [checkedPackages]
  | (filler, _) :: rest, checked => by
    rw [checkedPackages, Bool.and_eq_true] at checked ⊢
    exact ⟨ResolvedPackage.checked_of_holds held filler checked.1,
      checkedPackages_of_holds held rest checked.2⟩

end

/-- An instance of a description that fits in the part fits in the whole. -/
theorem Description.fits_of_holds (held : whole.holds part = true) {description : Description}
    {naturals : Nat} {families : List Ty} {interfaces : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (fits : description.fits part naturals families interfaces slots packages protocols = true) :
    description.fits whole naturals families interfaces slots packages protocols = true := by
  unfold Description.fits at fits ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at fits ⊢
  exact ⟨⟨Header.fits_of_holds held fits.1.1, fits.1.2⟩, fits.2⟩

/-- A program that projection gives in a vocabulary is the one that it gives in every vocabulary
that holds it. -/
theorem ResolvedDescription.program?_of_holds (held : whole.holds part = true) {request : Request}
    {description : ResolvedDescription} {code : Resolved}
    (projected : description.program? part request = some code) :
    description.program? whole request = some code :=
  have ⟨emitted, checked⟩ := ResolvedDescription.program_spec.mp projected
  ResolvedDescription.program_spec.mpr ⟨emitted, code.checked_of_holds held checked⟩

end

end Quod.Datum
