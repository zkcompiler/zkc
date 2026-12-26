module

public import Quod.Datum.Check.Code
public import Quod.Description.Least
public import Demonstrandum.Semantics.Steps

/-!
# The meaning under the least vocabulary

The interpreter reads the vocabulary in the header of a definition or a package to ask one thing:
that the vocabulary of the interpretation holds it (`eval`, `evalPackage`). So the meaning of
code in hand stays when the vocabularies of its headers change and are still held
(`meaning_mapVocabulary`). The least vocabulary is held where the one that it is computed from is
(`Quod.Datum.Vocabulary.holds_mentioned`), and that is part of the check of code in hand: checked
code has one meaning with the vocabularies that it was written with and with the least ones
(`meaning_least`).

The premise is needed. Where the vocabulary of the interpretation does not hold a header, the
meaning is a fault, and with the least vocabulary it may be a run.

Two pieces of checked code that are the same but for the vocabularies of their headers have one
meaning (`meaning_of_bare`). The programs of a description and of the same description with the
least vocabularies are such code (`meaning_program_least`). That the least description has a
program where the description has one is not proved here: it is computed for the description at
hand.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The meaning of a definition stays under another vocabulary in its header, where the
vocabulary of the interpretation holds both. -/
theorem eval_withVocabulary (environment : Environment I) (code : Def) {other : Vocabulary}
    (held : vocabulary.holds code.vocabulary = true) (holds : vocabulary.holds other = true) :
    eval I environment { code with vocabulary := other } = eval I environment code := by
  funext naturals values
  simp only [eval, held, holds]

/-- The meaning of a package stays under another vocabulary in its header, where the vocabulary
of the interpretation holds both. -/
theorem evalPackage_withVocabulary (environment : Environment I) (code : Package)
    {other : Vocabulary} (held : vocabulary.holds code.vocabulary = true)
    (holds : vocabulary.holds other = true) :
    evalPackage I environment { code with vocabulary := other } =
      evalPackage I environment code := by
  funext naturals values
  simp only [evalPackage, held, holds]
  rfl

/-- The meaning of a definition stays with its least vocabulary, where the vocabulary of the
interpretation holds its own. -/
theorem eval_least (environment : Environment I) {code : Def}
    (held : vocabulary.holds code.vocabulary = true) :
    eval I environment code.least = eval I environment code :=
  eval_withVocabulary I environment code held (Vocabulary.holds_mentioned held _)

/-- Other vocabularies for the headers of definitions and packages, computed from the item, that
the vocabulary of the interpretation holds wherever it holds the header's own. -/
structure StaysHeld (vocabulary : Vocabulary) (ofDef : Def → Vocabulary)
    (ofPackage : Package → Vocabulary) : Prop where
  definition : ∀ code : Def, vocabulary.holds code.vocabulary = true →
    vocabulary.holds (ofDef code) = true
  package : ∀ code : Package, vocabulary.holds code.vocabulary = true →
    vocabulary.holds (ofPackage code) = true

section

variable {statement : Bool} {ofDef : Def → Vocabulary} {ofPackage : Package → Vocabulary}

mutual

/-- **The meaning of checked code in hand stays when the vocabularies of its headers change and
are still held.** -/
theorem meaning_mapVocabulary (held : StaysHeld vocabulary ofDef ofPackage) :
    (code : Resolved) → code.checked vocabulary statement = true →
      meaning I (code.mapVocabulary ofDef ofPackage) = meaning I code
  | .mk code naturals families interfaces slots packages, checked => by
    simp only [Resolved.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨holds, _⟩, _⟩, slotsChecked⟩, packagesChecked⟩ := checked
    funext given values
    rw [Resolved.mapVocabulary, meaning_mk, meaning_mk,
      eval_withVocabulary I _ code holds (held.definition code holds),
      meanings_mapVocabularyAll held slots slotsChecked,
      packageMeanings_mapVocabularyPackages held packages packagesChecked]
termination_by structural code => code

/-- The meaning of a checked package in hand stays when the vocabularies change and are held. -/
theorem packageMeaning_mapVocabulary (held : StaysHeld vocabulary ofDef ofPackage) :
    (code : ResolvedPackage) → code.checked vocabulary statement = true →
      packageMeaning I (code.mapVocabulary ofDef ofPackage) = packageMeaning I code
  | .mk code naturals families interfaces slots packages, checked => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨holds, _⟩, _⟩, slotsChecked⟩, packagesChecked⟩ := checked
    funext given values
    rw [ResolvedPackage.mapVocabulary, packageMeaning_mk, packageMeaning_mk,
      evalPackage_withVocabulary I _ code holds (held.package code holds),
      meanings_mapVocabularyAll held slots slotsChecked,
      packageMeanings_mapVocabularyPackages held packages packagesChecked]
termination_by structural code => code

theorem meanings_mapVocabularyAll (held : StaysHeld vocabulary ofDef ofPackage) :
    (slots : List (Resolved × List Size)) → checkedAll vocabulary statement slots = true → ∀ own,
      meanings I own (mapVocabularyAll ofDef ofPackage slots) = meanings I own slots
  | [], _, _ => rfl
  | (filler, leading) :: rest, checked, own => by
    simp only [checkedAll, Bool.and_eq_true] at checked
    rw [mapVocabularyAll, meanings_cons, meanings_cons,
      meaning_mapVocabulary held filler checked.1,
      meanings_mapVocabularyAll held rest checked.2 own]
termination_by structural slots => slots

theorem packageMeanings_mapVocabularyPackages (held : StaysHeld vocabulary ofDef ofPackage) :
    (packages : List (ResolvedPackage × List Size)) →
      checkedPackages vocabulary statement packages = true → ∀ own,
        packageMeanings I own (mapVocabularyPackages ofDef ofPackage packages) =
          packageMeanings I own packages
  | [], _, _ => rfl
  | (filler, leading) :: rest, checked, own => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    rw [mapVocabularyPackages, packageMeanings_cons, packageMeanings_cons,
      packageMeaning_mapVocabulary held filler checked.1,
      packageMeanings_mapVocabularyPackages held rest checked.2 own]
termination_by structural packages => packages

end

end

/-- **The meaning of checked code in hand stays under the least vocabulary**, at every
interpretation. -/
theorem meaning_least {statement : Bool} {code : Resolved}
    (checked : code.checked vocabulary statement = true) :
    meaning I code.least = meaning I code :=
  meaning_mapVocabulary I ⟨fun code held => Vocabulary.holds_mentioned held code.mentions,
    fun code held => Vocabulary.holds_mentioned held code.mentions⟩ code checked

/-- The meaning of checked code in hand is that of the code with no declaration in its headers. -/
theorem meaning_bare {statement : Bool} {code : Resolved}
    (checked : code.checked vocabulary statement = true) :
    meaning I code.bare = meaning I code :=
  meaning_mapVocabulary I ⟨fun _ _ => vocabulary.holds_none, fun _ _ => vocabulary.holds_none⟩
    code checked

/-- **Two pieces of checked code that differ in the vocabularies of their headers alone have one
meaning.** -/
theorem meaning_of_bare {statement reading : Bool} {one other : Resolved}
    (same : one.bare = other.bare) (checked : one.checked vocabulary statement = true)
    (checks : other.checked vocabulary reading = true) : meaning I one = meaning I other := by
  rw [← meaning_bare I checked, ← meaning_bare I checks, same]

/-! ## The programs of a description -/

/-- **The programs of a linked description and of the one with the least vocabularies have one
meaning**, at every request at which both descriptions have a program. -/
theorem meaning_program_least {d : ResolvedDescription} {request : Request}
    {code least : Resolved} (found : d.program? vocabulary request = some code)
    (narrowed : d.least.program? vocabulary request = some least) :
    meaning I least = meaning I code := by
  obtain ⟨emitted, checked⟩ := ResolvedDescription.program_spec.mp found
  obtain ⟨emits, checks⟩ := ResolvedDescription.program_spec.mp narrowed
  exact (meaning_of_bare I (d.bare_emit _ _ _ request code least emitted emits) checked
    checks).symm

end

end Demonstrandum
