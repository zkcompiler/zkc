module

public import Demonstrandum.Semantics.Checked.HeldBody
public import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Operation

/-!
# The handles of a held kind in checked code

**A handle of a kind that a package holds is made by that package alone, and reaches no operation,
package, slot, parameter or result outside it.** This is what the check's rules of a held kind are
for, and it is a law of checked code: wherever a statement that runs a body under a package passes
its check, in the environment of a checked instance, the handles of the kinds that the package holds
are confined to the run (`HoldsApart`, `code_holdsApart`, `package_holdsApart`).

Two things are said of the run. In the process of the body, every handle of a held kind that an
operation of the package takes is one that the package gave, and no other operation takes one or
replies with one; the body's value holds none (`Confined`). The process of the body has in it what
the code of the slots that the body calls performs, and what the packages that it runs other bodies
under perform, so what is said holds of them too. And the statement, where the package's own bodies
are run as well, performs no operation with a handle of a held kind, and gives none.

The law of the code is `keepsBody`: checked code keeps to permitted names, for every predicate that
permits those of the kinds beyond the ones held. Here it goes over the tree of code in hand, where
linking says that no filler reaches a package that serves a held kind without holding it, and gives
the property of a run.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

theorem checkedPackages_member {statement : Bool} :
    {packages : List (ResolvedPackage × List Size)} →
    checkedPackages vocabulary statement packages = true →
    ∀ entry ∈ packages, entry.1.checked vocabulary statement = true
  | [], _, _, member => nomatch member
  | (filler, _) :: rest, checked, entry, member => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    rcases List.mem_cons.mp member with rfl | inside
    · exact checked.1
    · exact checkedPackages_member checked.2 entry inside

/-- The bindings of an instance that fits its header are within their bounds. -/
theorem honors_of_fits {header : Header} {naturals : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (fitted : header.fits vocabulary naturals families interfaces slots packages = true) :
    Honors header.interfaces interfaces := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  exact honors_of_zip _ _ fitted.1.1.1.1.1.2 fitted.1.1.1.1.2

/-! ## The induction on the tree -/

/-- Code in hand keeps to permitted names, for every predicate that permits the names of the kinds
beyond `kinds`. -/
@[expose] def KeepsCode (kinds : List Key) (code : Resolved) : Prop :=
  ∀ P, OpenBeyond kinds P → ∀ given values, given.length = code.signature.naturals →
    ReadsAll I (groundAll given [] [] code.signature.parameters) values → Knows P values →
    Complies P (Known P) (meaning I code given values)

/-- The place of a header at naturals. -/
abbrev headerPlace (header : Header) (count : Nat) (statement : Bool) : Place :=
  ⟨header.vocabulary, count, header.families, header.interfaces, header.slots, header.packages,
    statement, none⟩

section

variable {I} {kinds : List Key}

/-- The environment of an instance that fits its header, with fillers that keep to permitted names,
keeps to them. -/
theorem keeping_instance (header : Header) (count : Nat) (statement : Bool)
    (rules : ∀ rule ∈ header.rules, rule.1 = true)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (own : List Nat)
    (fitted : header.fits vocabulary own.length families interfaces slots packages = true)
    (slotLaws : ∀ entry ∈ slots, KeepsCode I kinds entry.1)
    (packageLaws : ∀ entry ∈ packages, entry.1.signature.servesApart kinds = true →
      KeepsPackage I kinds [] entry.1.signature (packageMeaning I entry.1)) :
    Keeping I kinds (headerPlace header count statement) interfaces
      (instanceEnvironment I own families slots packages) := by
  obtain ⟨familyCount, familiesScoped⟩ := families_of_fits fitted
  obtain ⟨slotsWritten, packagesWritten⟩ := written_of_rules rules
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, boundCount⟩, bounds⟩, slotCount⟩, slotsFit⟩, packageCount⟩, packagesFit⟩ :=
    fitted
  refine ⟨nofun, honors_of_zip _ _ boundCount bounds, ?_, ?_⟩
  · refine (slots_at I own families _ familyCount familiesScoped interfaces header.slots slots
      slotsWritten slotCount slotsFit).imp ?_
    rintro signature callee ⟨entry, member, at_⟩ P free sizes values length reads known
    obtain ⟨given, givenLength, givenReads, meant, -, -⟩ := at_ sizes values length reads
    rw [meant]
    exact slotLaws entry member P free given values givenLength givenReads known
  · refine (packages_at I own families _ familyCount familiesScoped interfaces header.packages
      packages packagesWritten packageCount packagesFit).imp ?_
    rintro signature install ⟨entry, member, provides, holds, -, at_⟩ apart
    have entryApart : entry.1.signature.servesApart kinds = true := by
      unfold PackageSignature.servesApart at apart ⊢
      rw [holds]
      exact List.all_eq_true.mpr fun key inside =>
        List.all_eq_true.mp apart key ((provides key).mp inside)
    obtain ⟨queried, keeps⟩ := packageLaws entry member entryApart
    refine ⟨fun kind inside => (provides _).mp (queried kind (holds ▸ inside)),
      fun P free sizes values length reads known handler installed => ?_⟩
    obtain ⟨given, givenLength, givenReads, meant, state⟩ := at_ sizes values length reads
    obtain ⟨goodTable, empty, kept⟩ := keeps P free given values givenLength givenReads known
      handler (meant ▸ installed)
    refine ⟨goodTable, empty, fun operation inside => ?_⟩
    have here := kept operation ((provides _).mpr inside)
    rw [holds, state] at here
    exact here

/-- What fills the packages of an instance shows the signatures of the header: where every one holds
those of the kinds that it serves, every signature does. -/
theorem signatures_apart {header : Header} {naturals : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (fitted : header.fits vocabulary naturals families interfaces slots packages = true)
    (apart : packagesServeApart kinds packages = true) :
    ∀ signature ∈ header.packages, signature.servesApart kinds = true := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  obtain ⟨⟨-, count⟩, fits⟩ := fitted
  intro signature member
  obtain ⟨position, below, rfl⟩ := List.mem_iff_getElem.mp member
  have inPackages : position < packages.length := count ▸ below
  have fit := List.all_eq_true.mp fits (header.packages[position], packages[position])
    (List.mem_iff_getElem.mpr ⟨position, by simpa [List.length_zip, count] using below,
      List.getElem_zip⟩)
  simp only [Bool.and_eq_true, PackageSignature.fills, PackageSignature.atLeading,
    PackageSignature.atInstance, List.all_eq_true, List.contains_iff_mem] at fit
  have entryApart := signature_apart (packageApart_of_member apart (List.getElem_mem inPackages))
  unfold PackageSignature.servesApart at entryApart ⊢
  rw [← of_decide_eq_true fit.2.2]
  exact List.all_eq_true.mpr fun key inside =>
    List.all_eq_true.mp entryApart key (fit.2.1.1.2 key inside)

mutual

/-- **Checked code in hand keeps to permitted names**, for every predicate that permits the names of
the kinds beyond some, where every package in its reach holds those of the kinds that it serves. -/
theorem keepsCode (statement : Bool) : (code : Resolved) →
    code.checked vocabulary statement = true → code.servesApart kinds = true →
        KeepsCode I kinds code
  | .mk definition count families interfaces slots packages, checked, apart => by
    have slotsKeep := keepsSlots statement slots
    have packagesKeep := keepsPackages statement packages
    simp only [Resolved.checked, Bool.and_eq_true] at checked
    simp only [Resolved.servesApart, Bool.and_eq_true] at apart
    obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
    intro P free given values length reads known
    obtain ⟨own, naturals, ownCount, fits, typed, meant, -⟩ := meaning_at I statement definition
      count families interfaces slots packages (ok_of_passed passes) fitted holds
      (meanings_safe I statement slots slotsChecked)
      (packageMeanings_safe I statement packages packagesChecked) given values length reads
    rw [meant]
    exact keepsDef (ok_of_passed passes) fits
      (keeping_instance definition.toHeader definition.signature.naturals statement
        (rules_of_check (ok_of_passed passes)).1 families interfaces slots packages own
        (by rw [ownCount]; exact fitted) (slotsKeep slotsChecked apart.1)
        fun entry member _ => packagesKeep packagesChecked apart.2 entry member)
      (signatures_apart fitted apart.2) free typed known
termination_by structural code => code

/-- **A checked package in hand keeps to permitted names**, where it and every package in the reach
of its fillers hold those of the kinds that they serve. -/
theorem keepsPackageCode (statement : Bool) : (code : ResolvedPackage) →
    code.checked vocabulary statement = true → code.servesApart kinds = true →
      KeepsPackage I kinds [] code.signature (packageMeaning I code)
  | .mk package count families interfaces slots packages, checked, apart => by
    have slotsKeep := keepsSlots statement slots
    have packagesKeep := keepsPackages statement packages
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
    simp only [ResolvedPackage.servesApart, Bool.and_eq_true] at apart
    obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
    have keeps := fun own (ownCount : own.length = count) fits =>
      keepsPackage (I := I) (kinds := kinds) (ok_of_passed passes)
        (environment := instanceEnvironment I own families slots packages) (bindings := interfaces)
            fits
        (keeping_instance package.toHeader package.naturals statement
          (rules_of_packageCheck (ok_of_passed passes)).1 families interfaces slots packages own
          (by rw [ownCount]; exact fitted) (slotsKeep slotsChecked apart.2.1)
          fun entry member _ => packagesKeep packagesChecked apart.2.2 entry member)
        apart.1 (signatures_apart fitted apart.2.2)
    refine ⟨?_, fun P free given values length reads known handler installed => ?_⟩
    · exact (heldRules_of_check (ok_of_passed passes)).1
    · obtain ⟨own, naturals, ownCount, counted, fits, typed, meant, state⟩ := packageMeaning_at I
        statement package count families interfaces slots packages (ok_of_passed passes) fitted
            holds
        (meanings_safe I statement slots slotsChecked)
        (packageMeanings_safe I statement packages packagesChecked) given values length reads
      rw [meant] at installed
      rw [state]
      exact (keeps own ownCount fits).2 P free naturals values counted typed known handler installed
termination_by structural code => code

theorem keepsSlots (statement : Bool) : (slots : List (Resolved × List Size)) →
    checkedAll vocabulary statement slots = true → fillersServeApart kinds slots = true →
    ∀ entry ∈ slots, KeepsCode I kinds entry.1
  | [], _, _ => fun _ absent => nomatch absent
  | (filler, _) :: rest, checked, apart => by
    simp only [checkedAll, Bool.and_eq_true] at checked
    simp only [fillersServeApart, Bool.and_eq_true] at apart
    have here := keepsCode statement filler checked.1 apart.1
    have later := keepsSlots statement rest checked.2 apart.2
    intro entry member
    cases member with
    | head => exact here
    | tail _ inside => exact later entry inside
termination_by structural slots => slots

theorem keepsPackages (statement : Bool) : (packages : List (ResolvedPackage × List Size)) →
    checkedPackages vocabulary statement packages = true → packagesServeApart kinds packages =
        true →
    ∀ entry ∈ packages, KeepsPackage I kinds [] entry.1.signature (packageMeaning I entry.1)
  | [], _, _ => fun _ absent => nomatch absent
  | (filler, _) :: rest, checked, apart => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    simp only [packagesServeApart, Bool.and_eq_true] at apart
    have here := keepsPackageCode statement filler checked.1 apart.1
    have later := keepsPackages statement rest checked.2 apart.2
    intro entry member
    cases member with
    | head => exact here
    | tail _ inside => exact later entry inside
termination_by structural packages => packages

end

/-! ## The property -/

/-- Every process keeps to permitted names where every name is permitted. -/
theorem complies_all {P : OracleLabel → Nat → Prop} (all : ∀ label name, P label name)
    (process : Process I (Val I.carrier)) : Complies P (Known P) process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact known_all all value
  | query_bind node rest after =>
    cases node with
    | inl operation => exact ⟨knows_all all _, fun reply _ => after reply⟩
    | inr => trivial

variable (I) in
/-- **The handles of a held kind stay with the package that holds it**, at a place in an
environment. Of every statement that runs a body under a package of the place and passes its check
there, at every values in scope that read at their types: no value in scope at the run holds a
handle of a kind that the package holds; in the process of the body the handles of these kinds are
confined, whatever is said of those that the package made, and the body's value holds none; and the
statement performs no operation with a handle of these kinds and gives none, where none comes in a
reply from around it. -/
@[expose] def HoldsApart (place : Place) (environment : Environment I) (naturals : List Nat) :
    Prop :=
  ∀ (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (body : Body) (package : Nat) (sizes : List Size) (arguments : List Nat)
    (state : Nat) (signature : PackageSignature),
    place.packages[package]? = some signature →
    place.checkStatement allowed indices.length context
      (.run type body package sizes arguments state) = .ok () →
    ReadsAll I (groundAll naturals environment.families indices context) values →
    Knows (outside signature.holds) values ∧
    (∀ made, Confined signature.holds signature.provides made (Known (outside signature.holds))
      (evalBody I environment naturals body indices values)) ∧
    Complies (outside signature.holds) (Known (outside signature.holds))
      (evalStatement I environment naturals (.run type body package sizes arguments state) indices
        values)

/-- The handles of a held kind stay with their package at a place, in an environment that fits it
and that keeps to permitted names for the kinds of each package of the place that holds one. -/
theorem holdsApart_of_keeping {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) (honors : Honors place.interfaces bindings)
    (keeping : ∀ signature ∈ place.packages, signature.holds ≠ [] →
      Keeping I signature.holds { place with provides := none } bindings environment) :
    HoldsApart I place environment naturals := by
  intro allowed indices context values type body package sizes arguments state signature here
    checked typed
  obtain ⟨other, -, -, -, result, signatureAt, -, -, -, -, -, -, -, bodyChecked, keeps, alone, -,
      -⟩ :=
    run_at I place bindings environment naturals fits allowed indices context values type body
      package sizes arguments state checked typed
  cases Option.some.inj (signatureAt.symm.trans here)
  obtain ⟨valuesOutside, resultOutside⟩ := outside_of_keepsHandles fits keeps
  have safe := checkBody_safe I place bindings environment naturals fits body _ indices context
    values result bodyChecked typed
  have valuesKnown := valuesOutside values typed
  by_cases none : signature.holds = []
  · refine ⟨valuesKnown, fun made => ?_, complies_all (fun _ _ => by simp [outside, none]) _⟩
    exact (confined_of_complies fits.holds
      (fun key member past => passes_of_under honors (by simp [none]) member past)
      (complies_all (fun _ _ => by simp [onlyMade, none]) _) safe).mono
        fun value good => resultOutside value good.1
  · have kept := keeping signature (List.mem_of_getElem? here) none
    simp only [Place.holdsAlone, Bool.or_eq_true, List.isEmpty_iff, none, false_or,
      Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at alone
    have keepingHere : Keeping I signature.holds place bindings environment := by
      refine ⟨fun kind provided => ?_, kept.honors, kept.slots, kept.packages⟩
      simpa [provided] using alone.1
    obtain ⟨install, -, installKeeps⟩ := forall₂_getElem? kept.packages here
    have queried := (installKeeps (servesApart_holds signature)).1
    refine ⟨valuesKnown, fun made => ?_, ?_⟩
    · exact (confined_of_complies fits.holds
        (fun key member past => passes_of_under honors queried member past)
        (keepsBody fits keepingHere body (onlyMade signature.holds made)
          (fun _ _ other inside => absurd inside other) _ indices context values result bodyChecked
          alone.2 typed (valuesKnown.wider fun _ _ other inside => absurd inside other)) safe).mono
          fun value good => resultOutside value good.1
    · refine keepsStatement fits keepingHere (.run type body package sizes arguments state)
        (outside signature.holds) (fun _ _ => id) allowed indices context values checked ?_ typed
        valuesKnown
      rw [Statement.servesApart, Bool.and_eq_true, here]
      exact ⟨servesApart_holds signature, alone.2⟩

/-- The environment of an instance that fits its header, with checked fillers, keeps to permitted
names for the kinds of each package of the header that holds one: linking asks of the fillers that
no package in their reach serves such a kind without holding it. -/
theorem keeping_held (statement : Bool) (header : Header) (count : Nat)
    (rules : ∀ rule ∈ header.rules, rule.1 = true)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (own : List Nat)
    (fitted : header.fits vocabulary own.length families interfaces slots packages = true)
    (slotsChecked : checkedAll vocabulary statement slots = true)
    (packagesChecked : checkedPackages vocabulary statement packages = true) :
    ∀ signature ∈ header.packages, signature.holds ≠ [] →
      Keeping I signature.holds (headerPlace header count statement) interfaces
        (instanceEnvironment I own families slots packages) := by
  intro signature member some
  have subset : signature.holds ⊆ header.heldKinds := fun kind inside =>
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨signature, member, rfl⟩, inside⟩
  have apart : header.fillersApart slots packages = true := by
    simp only [Header.fits, Bool.and_eq_true] at fitted
    exact fitted.1.1.1.1.1.1.1.1
  have held : header.heldKinds ≠ [] := fun none =>
    some (List.eq_nil_of_subset_nil (none ▸ subset))
  simp only [Header.fillersApart, Bool.or_eq_true, List.isEmpty_iff, held, false_or,
    Bool.and_eq_true, List.all_eq_true] at apart
  refine keeping_instance header count statement rules families interfaces slots packages own fitted
    (keepsSlots statement slots slotsChecked (slotsApart_of_subset subset slots apart.1))
    fun entry inside shown => ?_
  exact keepsPackageCode statement entry.1 (checkedPackages_member packagesChecked entry inside)
    (packageApart_of_reach (reachApart_of_subset subset (apart.2 entry inside)) shown)

/-- **In checked code a handle of a kind that a package holds is made by that package alone and
reaches nothing outside it**: the meaning of an instance of a checked definition runs the
definition's body in an environment where the handles of a held kind stay with their package. -/
theorem code_holdsApart (statement : Bool) {definition : Def} {count : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (checked : (Resolved.mk definition count families interfaces slots packages).checked vocabulary
      statement = true) :
    ∀ given values, given.length =
        (Resolved.mk definition count families interfaces slots packages).signature.naturals →
      ReadsAll I (groundAll given [] []
        (Resolved.mk definition count families interfaces slots packages).signature.parameters)
        values →
      ∃ own naturals,
        meaning I (.mk definition count families interfaces slots packages) given values =
          eval I (instanceEnvironment I own families slots packages) definition naturals values ∧
        HoldsApart I (definition.place statement)
          (instanceEnvironment I own families slots packages) naturals := by
  simp only [Resolved.checked, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
  intro given values length reads
  obtain ⟨own, naturals, ownCount, fits, -, meant, -⟩ := meaning_at I statement definition count
    families interfaces slots packages (ok_of_passed passes) fitted holds
    (meanings_safe I statement slots slotsChecked)
    (packageMeanings_safe I statement packages packagesChecked) given values length reads
  exact ⟨own, naturals, meant, holdsApart_of_keeping fits (honors_of_fits fitted)
    (keeping_held statement definition.toHeader definition.signature.naturals
      (rules_of_check (ok_of_passed passes)).1 families interfaces slots packages own
      (by rw [ownCount]; exact fitted) slotsChecked packagesChecked)⟩

/-- `code_holdsApart`, of an instance of a checked package: the body of each operation runs in an
environment where the handles of a held kind stay with their package. -/
theorem package_holdsApart (statement : Bool) {package : Package} {count : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (checked : (ResolvedPackage.mk package count families interfaces slots packages).checked
      vocabulary statement = true) :
    ∀ given values, given.length =
        (ResolvedPackage.mk package count families interfaces slots packages).signature.naturals →
      ReadsAll I (groundAll given [] []
        (ResolvedPackage.mk package count families interfaces slots packages).signature.parameters)
        values →
      ∃ own naturals,
        packageMeaning I (.mk package count families interfaces slots packages) given values =
          evalPackage I (instanceEnvironment I own families slots packages) package naturals
            values ∧
        ∀ operation : Operation I, HoldsApart I (package.place operation.declaration statement)
          { instanceEnvironment I own families slots packages with
            families := (instanceEnvironment I own families slots packages).families ++
              operation.statics.families } (naturals ++ operation.naturals) := by
  simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
  intro given values length reads
  obtain ⟨own, naturals, ownCount, counted, fits, -, meant, -⟩ := packageMeaning_at I statement
    package count families interfaces slots packages (ok_of_passed passes) fitted holds
    (meanings_safe I statement slots slotsChecked)
    (packageMeanings_safe I statement packages packagesChecked) given values length reads
  refine ⟨own, naturals, meant, fun operation => holdsApart_of_keeping
    (fits_operation I (fits naturals counted) operation) (honors_of_fits fitted) ?_⟩
  exact fun signature member some => keeping_operation (fits naturals counted)
    (keeping_held statement package.toHeader package.naturals
      (rules_of_packageCheck (ok_of_passed passes)).1 families interfaces slots packages own
      (by rw [ownCount]; exact fitted) slotsChecked packagesChecked signature member some)
    operation none nofun

end

end

end Demonstrandum.Provenance
