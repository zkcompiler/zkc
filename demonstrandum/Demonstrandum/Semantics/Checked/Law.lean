module

import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Package
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Checked.Safe

/-!
# The law of checked code

The meaning of checked code in hand never ends with a fault, performs no operation outside
the interface of its signature, and gives a value that reads at the result of its signature:
at as many naturals as its signature has and at values that read at its parameters, under an
interpretation of the vocabulary in which the code is checked (`Resolved.checked`). That one
premise says that the vocabulary holds that of every item of the code, and judges the types
that each instance supplies in it.

It is by induction on the tree. An instance's environment owes its item's place what the
law of a definition asks (`Fits`): the families of the instance are of their classes at every
argument, since the check of the instance found each written type of its class in the
vocabulary of the interpretation (`ofClass_eval`); and what fills each slot and each package
has this law by induction, which is the law at the slot's signature because the check of the
instance compared the filler's signature, at its leading naturals, with the slot's as the
instance reads it.

A type of the item, read at the instance, evaluates at the naturals that the instance is
given to the item's type at the naturals beyond the instance's own and at the instance's
families there; and a type of a filler, at its leading naturals, evaluates to the filler's
type at the values of those naturals. So the two sides of each comparison that the check of
the instance made are one ground type at every run.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## What the checks say -/

/-- A check that passed gave no refusal. -/
private theorem ok_of_passed {check : Except CheckError Unit} (passes : passed check = true) :
    check = .ok () := by
  cases check with
  | error _ => simp [passed] at passes
  | ok _ => rfl

/-- A checked definition holds the rules of its header, and its signature is well formed in its
vocabulary. -/
private theorem rules_of_check {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ()) :
    (∀ rule ∈ definition.toHeader.rules, rule.1 = true) ∧
      definition.signature.scoped definition.vocabulary definition.families
        definition.interfaces = true := by
  obtain ⟨_, -, passed⟩ := ok_of_bind checked
  obtain ⟨_, rules, -⟩ := ok_of_bind passed
  have all := holds_of_firstRefused _ rules
  exact ⟨fun rule member => all rule (List.mem_append_left _ member),
    all _ (List.mem_append_right _ List.mem_cons_self)⟩

/-- The families of an instance that fits in a vocabulary are as many as its header's, each
written over the instance's naturals and its own arguments. -/
private theorem families_of_fits {header : Header} {naturals : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (fitted : header.fits vocabulary naturals families interfaces slots packages = true) :
    families.length = (header.families.map (·.arity)).length ∧
      ((header.families.map (·.arity)).zip families).all
        (fun entry => entry.2.wellScoped naturals [] entry.1) = true := by
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  obtain ⟨⟨⟨⟨⟨⟨⟨count, written⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := fitted
  refine ⟨by simp [count], ?_⟩
  rw [List.zip_map_left, List.all_map, List.all_eq_true]
  intro entry member
  have fit := List.all_eq_true.mp written entry member
  simp only [Bool.and_eq_true] at fit
  exact Vocabulary.wellScoped_of_forms fit.1

/-! ## Leading naturals and interfaces -/

/-- A key of an interface at no bindings is a key of the interface. -/
private theorem mem_of_at_nil {interface : Interface} {key : OperationKey}
    (member : key ∈ (interface.at []).keys) : key ∈ interface.keys := by
  have neutral (u : InterfaceUse) : u.read [] = [] := by
    cases u <;> simp [InterfaceUse.read]
  simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten,
    List.mem_map] at member
  rcases member with present | ⟨keys, ⟨u, _, rfl⟩, inside⟩
  · exact present
  · rw [neutral] at inside
    contradiction

/-- A key of an interface within another is a key of the other. -/
private theorem mem_of_within {inner outer : Interface} (within : inner.within outer = true)
    {key : OperationKey} (member : key ∈ inner.keys) : key ∈ outer.keys := by
  simp only [Interface.within, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    at within
  exact within.2 key member

/-! ## A filler's types against its slot's -/

/-- Types of a filler at leading naturals that are, as written, the types of a slot read at an
instance: at the values of the leading naturals followed by the slot's own naturals, their
ground types are the slot's types at the slot's naturals and the instance's families. -/
private theorem groundAll_filler (own sizes : List Nat) (leading : List Size)
    (leadingScoped : leading.all (·.wellScoped own.length 0) = true)
    (families : List Ty) (arities : List Nat) (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (fillerTypes slotTypes : List Ty) (slotNaturals : Nat)
    (slotScoped : slotTypes.all (·.wellScoped slotNaturals arities 0) = true)
    (same : fillerTypes.map (Ty.atLeading own.length leading) =
      slotTypes.map (Ty.atInstance own.length families)) :
    groundAll (leading.map (·.eval own []) ++ sizes) [] [] fillerTypes =
      groundAll sizes (families.map (Ty.family own [] [])) [] slotTypes := by
  have filler := Ty.evalAll_atLeading fillerTypes own sizes leading leadingScoped [] []
  have slot := Ty.evalAll_atInstance_append slotTypes own sizes families arities slotNaturals 0
    (by rw [Ty.wellScopedAll_eq_all]; exact slotScoped) count familiesScoped [] []
  rw [same, slot] at filler
  simp only [groundAll, ← Ty.evalAll_eq_map]
  exact filler.symm

/-- A type of a filler at leading naturals that is, as written, a type of a slot read at an
instance: at the values of the leading naturals followed by the slot's own naturals, its
ground type is the slot's type at the slot's naturals and the instance's families. -/
private theorem eval_filler (own sizes : List Nat) (leading : List Size)
    (leadingScoped : leading.all (·.wellScoped own.length 0) = true)
    (families : List Ty) (arities : List Nat) (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (fillerType slotType : Ty) (slotNaturals : Nat)
    (slotScoped : slotType.wellScoped slotNaturals arities 0 = true)
    (same : fillerType.atLeading own.length leading = slotType.atInstance own.length families) :
    fillerType.eval (leading.map (·.eval own []) ++ sizes) [] [] =
      slotType.eval sizes (families.map (Ty.family own [] [])) [] := by
  have filler := Ty.eval_atLeading fillerType own sizes leading leadingScoped [] []
  have slot := Ty.eval_atInstance_append slotType own sizes families arities slotNaturals 0
    slotScoped count familiesScoped [] []
  rw [same, slot] at filler
  exact filler.symm

/-! ## What fills the slots and the packages of an instance -/

/-- The meanings of the fillers of the slots of an instance that fits, each of which has the
law of code in hand, are safe at the slots' signatures. -/
private theorem slots_safe (own : List Nat) (families : List Ty) (arities : List Nat)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (interfaces : List (List OperationKey)) :
    (signatures : List Signature) → (slots : List (Resolved × List Size)) →
    (∀ signature ∈ signatures, (signature.result :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true) →
    slots.length = signatures.length →
    ((signatures.zip slots).all fun entry =>
      leadingInScope own.length entry.2.1.signature.naturals entry.2.2 &&
        (entry.2.1.signature.atLeading own.length entry.2.2).fills
          (entry.1.atInstance own.length families interfaces)) = true →
    (∀ entry ∈ slots, ∀ given values, given.length = entry.1.signature.naturals →
      ReadsAll I (groundAll given [] [] entry.1.signature.parameters) values →
      Safe I (keyed I entry.1.signature.interface.keys)
        (Reads I (entry.1.signature.result.eval given [] [])) (meaning I entry.1 given values)) →
    List.Forall₂ (SlotSafe I interfaces (families.map (Ty.family own [] []))) signatures
      (meanings I own slots)
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, counted, _, _ => by simp at counted
  | _ :: _, [], _, counted, _, _ => by simp at counted
  | slot :: signatures, (filler, leading) :: rest, typesScoped, counted, fitted, laws => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fitted
    obtain ⟨⟨inScope, fills⟩, others⟩ := fitted
    rw [meanings_cons]
    refine .cons ?_ (slots_safe own families arities count familiesScoped interfaces signatures
      rest (fun signature member => typesScoped signature (.tail _ member))
      (by simpa using counted) others (fun entry member => laws entry (.tail _ member)))
    intro sizes values length reads
    have law := laws (filler, leading) (.head _)
    simp only [leadingInScope, Bool.and_eq_true, decide_eq_true_eq] at inScope
    have leadingScoped : leading.all (·.wellScoped own.length 0) = true :=
      List.all_eq_true.mpr fun size member =>
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp inScope.2 size member)).1
    simp only [Signature.fills, Signature.atLeading, Signature.atInstance, Bool.and_eq_true,
      beq_iff_eq] at fills
    have slotScoped := typesScoped slot (.head _)
    simp only [List.all_cons, Bool.and_eq_true] at slotScoped
    simp only [mapM_sized_of_wellScoped own [] leading leadingScoped]
    have parameters := groundAll_filler own sizes leading leadingScoped families arities count
      familiesScoped _ _ slot.naturals slotScoped.2 (of_decide_eq_true fills.1.1.2)
    have result := eval_filler own sizes leading leadingScoped families arities count
      familiesScoped _ _ slot.naturals slotScoped.1 (of_decide_eq_true fills.1.2)
    have safe := law (leading.map (·.eval own []) ++ sizes) values
      (by simp only [List.length_append, List.length_map]; omega) (parameters ▸ reads)
    rw [result] at safe
    exact safe_mono I safe (fun _ allowed => mem_of_within fills.2 allowed)
      (fun _ isGood => isGood)

/-- The meanings of the fillers of the packages of an instance that fits, each of which has
the law of a package in hand, are safe at the packages' signatures. -/
private theorem packages_safe (own : List Nat) (families : List Ty) (arities : List Nat)
    (count : families.length = arities.length)
    (familiesScoped :
      ((arities.zip families).all fun entry => entry.2.wellScoped own.length [] entry.1) = true)
    (interfaces : List (List OperationKey)) :
    (signatures : List PackageSignature) → (packages : List (ResolvedPackage × List Size)) →
    (∀ signature ∈ signatures, (signature.state :: signature.parameters).all
      (·.wellScoped signature.naturals arities 0) = true) →
    packages.length = signatures.length →
    ((signatures.zip packages).all fun entry =>
      leadingInScope own.length entry.2.1.signature.naturals entry.2.2 &&
        (entry.2.1.signature.atLeading own.length entry.2.2).fills
          (entry.1.atInstance own.length families interfaces)) = true →
    (∀ entry ∈ packages, PackageSafe I [] [] entry.1.signature (packageMeaning I entry.1)) →
    List.Forall₂ (PackageSafe I interfaces (families.map (Ty.family own [] []))) signatures
      (packageMeanings I own packages)
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, counted, _, _ => by simp at counted
  | _ :: _, [], _, counted, _, _ => by simp at counted
  | slot :: signatures, (filler, leading) :: rest, typesScoped, counted, fitted, laws => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fitted
    obtain ⟨⟨inScope, fills⟩, others⟩ := fitted
    rw [packageMeanings_cons]
    refine .cons ?_ (packages_safe own families arities count familiesScoped interfaces
      signatures rest (fun signature member => typesScoped signature (.tail _ member))
      (by simpa using counted) others (fun entry member => laws entry (.tail _ member)))
    intro sizes values length reads
    have law := laws (filler, leading) (.head _)
    simp only [leadingInScope, Bool.and_eq_true, decide_eq_true_eq] at inScope
    have leadingScoped : leading.all (·.wellScoped own.length 0) = true :=
      List.all_eq_true.mpr fun size member =>
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp inScope.2 size member)).1
    simp only [PackageSignature.fills, PackageSignature.atLeading, PackageSignature.atInstance,
      Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at fills
    have slotScoped := typesScoped slot (.head _)
    simp only [List.all_cons, Bool.and_eq_true] at slotScoped
    simp only [mapM_sized_of_wellScoped own [] leading leadingScoped, Except.bind]
    have parameters := groundAll_filler own sizes leading leadingScoped families arities count
      familiesScoped _ _ slot.naturals slotScoped.2 (of_decide_eq_true fills.1.1.1.1.2)
    have state := eval_filler own sizes leading leadingScoped families arities count
      familiesScoped _ _ slot.naturals slotScoped.1 (of_decide_eq_true fills.1.1.1.2)
    obtain ⟨noFault, answers⟩ := law (leading.map (·.eval own []) ++ sizes) values
      (by simp only [List.length_append, List.length_map]; omega) (parameters ▸ reads)
    refine ⟨noFault, fun handler installed => ?_⟩
    have answered := answers handler installed
    rw [state] at answered
    exact answered.mono I
      (fun _ allowed => mem_of_within fills.2 (mem_of_at_nil allowed))
      (fun key => ⟨fun member => fills.1.2 key member, fun member => fills.1.1.2 key member⟩)

/-! ## The environment of an instance -/

/-- The environment of an instance that fits its header in the interpretation's vocabulary,
at the instance's naturals, with fillers that have the law of code in hand, fits the place of
the header at any naturals as many as the place has. -/
private theorem fits_instance (header : Header) (count : Nat) (statement : Bool)
    (rules : ∀ rule ∈ header.rules, rule.1 = true)
    (holds : vocabulary.holds header.vocabulary = true)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (own : List Nat)
    (fitted : header.fits vocabulary own.length families interfaces slots packages = true)
    (slotLaws : ∀ entry ∈ slots, ∀ given values, given.length = entry.1.signature.naturals →
      ReadsAll I (groundAll given [] [] entry.1.signature.parameters) values →
      Safe I (keyed I entry.1.signature.interface.keys)
        (Reads I (entry.1.signature.result.eval given [] [])) (meaning I entry.1 given values))
    (packageLaws :
      ∀ entry ∈ packages, PackageSafe I [] [] entry.1.signature (packageMeaning I entry.1))
    (naturals : List Nat) (naturalsCount : naturals.length = count) :
    Fits I ⟨header.vocabulary, count, header.families, header.slots, header.packages, statement⟩
      interfaces
      ⟨families.map (Ty.family own [] []), meanings I own slots, packageMeanings I own packages⟩
      naturals := by
  obtain ⟨familyCount, familiesScoped⟩ := families_of_fits fitted
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  obtain ⟨⟨⟨⟨⟨⟨⟨_, familiesFit⟩, _⟩, _⟩, slotCount⟩, slotsFit⟩, packageCount⟩, packagesFit⟩ :=
    fitted
  have slotsWritten : ∀ signature ∈ header.slots, (signature.result :: signature.parameters).all
      (·.wellScoped signature.naturals (header.families.map (·.arity)) 0) = true :=
    fun signature member => by
      have rule := List.all_eq_true.mp (rules _ (List.mem_cons_self ..)) signature member
      simp only [Signature.scoped, Bool.and_eq_true] at rule
      exact Vocabulary.wellScoped_of_formsAll rule.1
  have packagesWritten : ∀ signature ∈ header.packages,
      (signature.state :: signature.parameters).all
        (·.wellScoped signature.naturals (header.families.map (·.arity)) 0) = true :=
    fun signature member => by
      have rule := List.all_eq_true.mp
        (rules _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) signature member
      simp only [PackageSignature.scoped, Bool.and_eq_true] at rule
      exact Vocabulary.wellScoped_of_formsAll rule.1
  refine ⟨holds, naturalsCount, by simpa using familyCount, ?_, slotsWritten, packagesWritten,
    slots_safe I own families _ familyCount familiesScoped interfaces header.slots slots
      slotsWritten slotCount slotsFit slotLaws,
    packages_safe I own families _ familyCount familiesScoped interfaces header.packages packages
      packagesWritten packageCount packagesFit packageLaws⟩
  intro position signature found arguments
  have below : position < families.length := by
    have := (List.getElem?_eq_some_iff.mp found).1
    dsimp only at this
    simp only [List.length_map] at familyCount
    omega
  have entry : (signature, families[position]) ∈ header.families.zip families :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨found, List.getElem?_eq_getElem below⟩)
  have fit := List.all_eq_true.mp familiesFit _ entry
  simp only [Bool.and_eq_true] at fit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some, Ty.family]
  exact ofClass_eval vocabulary.coinType (fun _ => none) signature.bound families[position] own
    [] _ fit.2 (fun _ _ absent => nomatch absent)

/-! ## An instance whose fillers have the law -/

/-- An instance of a checked definition that fits its item in the interpretation's
vocabulary, which holds the definition's, with fillers that have the law of code in hand, has
the law of code in hand. -/
private theorem meaning_safe_of_fillers (statement : Bool) (definition : Def) (count : Nat)
    (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (checked : definition.check statement = .ok ())
    (fitted : definition.toHeader.fits vocabulary count families interfaces slots packages =
      true)
    (holds : vocabulary.holds definition.vocabulary = true)
    (slotLaws : ∀ entry ∈ slots, ∀ given values, given.length = entry.1.signature.naturals →
      ReadsAll I (groundAll given [] [] entry.1.signature.parameters) values →
      Safe I (keyed I entry.1.signature.interface.keys)
        (Reads I (entry.1.signature.result.eval given [] [])) (meaning I entry.1 given values))
    (packageLaws :
      ∀ entry ∈ packages, PackageSafe I [] [] entry.1.signature (packageMeaning I entry.1)) :
    let code := Resolved.mk definition count families interfaces slots packages
    ∀ given values, given.length = code.signature.naturals →
      ReadsAll I (groundAll given [] [] code.signature.parameters) values →
      Safe I (keyed I code.signature.interface.keys)
        (Reads I (code.signature.result.eval given [] [])) (meaning I code given values) := by
  intro code given values length reads
  obtain ⟨rules, written⟩ := rules_of_check checked
  simp only [Signature.scoped, Bool.and_eq_true, List.all_cons] at written
  obtain ⟨familyCount, familiesScoped⟩ := families_of_fits fitted
  simp only [code, Resolved.signature, Signature.atInstance] at length reads ⊢
  have within : count ≤ given.length := by omega
  have ownCount : (given.take count).length = count := List.length_take_of_le within
  rw [meaning_mk]
  simp only [within, ↓reduceIte]
  have fits := fits_instance I definition.toHeader definition.signature.naturals statement rules
    holds families interfaces slots packages (given.take count) (by rw [ownCount]; exact fitted)
    slotLaws packageLaws (given.drop count) (by simp only [List.length_drop]; omega)
  have parameters := Ty.evalAll_atInstance definition.signature.parameters count families _
    definition.signature.naturals 0
    (by rw [Ty.wellScopedAll_eq_all]; exact Vocabulary.wellScoped_of_formsAll written.1.2)
    familyCount familiesScoped given [] []
  have result := Ty.eval_atInstance definition.signature.result count families _
    definition.signature.naturals 0 (Vocabulary.wellScoped_of_forms written.1.1) familyCount
    familiesScoped given [] []
  simp only [groundAll, ← Ty.evalAll_eq_map, parameters] at reads
  rw [result]
  exact eval_safe I definition statement checked interfaces _ (given.drop count) fits values
    (by simpa only [groundAll, ← Ty.evalAll_eq_map] using reads)

/-- An instance of a checked package that fits its item in the interpretation's vocabulary,
which holds the package's, with fillers that have the law of code in hand, has the law of a
package in hand. -/
private theorem packageMeaning_safe_of_fillers (statement : Bool) (package : Package)
    (count : Nat) (families : List Ty) (interfaces : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (checked : package.check statement = .ok ())
    (fitted : package.toHeader.fits vocabulary count families interfaces slots packages =
      true)
    (holds : vocabulary.holds package.vocabulary = true)
    (slotLaws : ∀ entry ∈ slots, ∀ given values, given.length = entry.1.signature.naturals →
      ReadsAll I (groundAll given [] [] entry.1.signature.parameters) values →
      Safe I (keyed I entry.1.signature.interface.keys)
        (Reads I (entry.1.signature.result.eval given [] [])) (meaning I entry.1 given values))
    (packageLaws :
      ∀ entry ∈ packages, PackageSafe I [] [] entry.1.signature (packageMeaning I entry.1)) :
    let code := ResolvedPackage.mk package count families interfaces slots packages
    PackageSafe I [] [] code.signature (packageMeaning I code) := by
  intro code given values length reads
  obtain ⟨rules, written⟩ := rules_of_packageCheck checked
  simp only [PackageSignature.scoped, Bool.and_eq_true, List.all_cons, Package.signature]
    at written
  obtain ⟨familyCount, familiesScoped⟩ := families_of_fits fitted
  simp only [code, ResolvedPackage.signature, PackageSignature.atInstance, Package.signature]
    at length reads ⊢
  have within : count ≤ given.length := by omega
  have ownCount : (given.take count).length = count := List.length_take_of_le within
  rw [packageMeaning_mk]
  simp only [within, ↓reduceIte]
  have law := evalPackage_safe I package statement checked interfaces _ fun naturals counted =>
    fits_instance I package.toHeader package.naturals statement rules holds families
      interfaces slots packages (given.take count) (by rw [ownCount]; exact fitted) slotLaws
      packageLaws naturals counted
  have parameters := Ty.evalAll_atInstance package.parameters count families _
    package.naturals 0
    (by rw [Ty.wellScopedAll_eq_all]; exact Vocabulary.wellScoped_of_formsAll written.1.2)
    familyCount familiesScoped given [] []
  have state := Ty.eval_atInstance package.state count families _ package.naturals 0
    (Vocabulary.wellScoped_of_forms written.1.1) familyCount familiesScoped given [] []
  simp only [groundAll, ← Ty.evalAll_eq_map, parameters] at reads
  obtain ⟨noFault, answers⟩ := law (given.drop count) values
    (by simp only [Package.signature, List.length_drop]; omega)
    (by simpa only [groundAll, ← Ty.evalAll_eq_map, Package.signature] using reads)
  refine ⟨noFault, fun handler installed => ?_⟩
  rw [state]
  exact (answers handler installed).mono I (fun _ allowed => mem_at_keys allowed)
    fun _ => Iff.rfl

/-! ## The law, by induction on the tree -/

mutual

/-- The law of checked code in hand: at as many naturals as its signature has and at values
that read at its parameters, under an interpretation of the vocabulary in which the code is
checked, the meaning of a definition in hand never ends with a fault, performs only operations
of its interface, and gives a value that reads at its result. -/
theorem meaning_safe (statement : Bool) (code : Resolved)
    (checked : code.checked vocabulary statement = true) :
    ∀ given values, given.length = code.signature.naturals →
      ReadsAll I (groundAll given [] [] code.signature.parameters) values →
      Safe I (keyed I code.signature.interface.keys)
        (Reads I (code.signature.result.eval given [] [])) (meaning I code given values) :=
  match code, checked with
  | .mk definition count families interfaces slots packages, checked => by
    simp only [Resolved.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
    exact meaning_safe_of_fillers I statement definition count families interfaces slots
      packages (ok_of_passed passes) fitted holds
      (meanings_safe statement slots slotsChecked)
      (packageMeanings_safe statement packages packagesChecked)
termination_by structural code

/-- The law of a checked package in hand: under an interpretation of the vocabulary in which
the package is checked, it is installed or ends with no fault, and its handler answers what it
provides safely within what it uses, and passes every other operation on. -/
theorem packageMeaning_safe (statement : Bool) (code : ResolvedPackage)
    (checked : code.checked vocabulary statement = true) :
    PackageSafe I [] [] code.signature (packageMeaning I code) :=
  match code, checked with
  | .mk package count families interfaces slots packages, checked => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩ := checked
    exact packageMeaning_safe_of_fillers I statement package count families interfaces slots
      packages (ok_of_passed passes) fitted holds
      (meanings_safe statement slots slotsChecked)
      (packageMeanings_safe statement packages packagesChecked)
termination_by structural code

/-- Each checked filler of a list of slots has the law of code in hand. -/
private theorem meanings_safe (statement : Bool) :
    (slots : List (Resolved × List Size)) → checkedAll vocabulary statement slots = true →
    ∀ entry ∈ slots, ∀ given values, given.length = entry.1.signature.naturals →
      ReadsAll I (groundAll given [] [] entry.1.signature.parameters) values →
      Safe I (keyed I entry.1.signature.interface.keys)
        (Reads I (entry.1.signature.result.eval given [] [])) (meaning I entry.1 given values)
  | [], _ => fun _ absent => nomatch absent
  | (filler, _) :: rest, checked => by
    simp only [checkedAll, Bool.and_eq_true] at checked
    have here := meaning_safe statement filler checked.1
    have later := meanings_safe statement rest checked.2
    intro entry member
    cases member with
    | head => exact here
    | tail _ inside => exact later entry inside
termination_by structural slots => slots

/-- Each checked filler of a list of packages has the law of a package in hand. -/
private theorem packageMeanings_safe (statement : Bool) :
    (packages : List (ResolvedPackage × List Size)) →
    checkedPackages vocabulary statement packages = true →
    ∀ entry ∈ packages, PackageSafe I [] [] entry.1.signature (packageMeaning I entry.1)
  | [], _ => fun _ absent => nomatch absent
  | (filler, _) :: rest, checked => by
    simp only [checkedPackages, Bool.and_eq_true] at checked
    have here := packageMeaning_safe statement filler checked.1
    have later := packageMeanings_safe statement rest checked.2
    intro entry member
    cases member with
    | head => exact here
    | tail _ inside => exact later entry inside
termination_by structural packages => packages

end

end

end Demonstrandum
