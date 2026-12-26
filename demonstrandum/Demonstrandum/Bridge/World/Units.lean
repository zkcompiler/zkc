module

public import Demonstrandum.Statement.Catalogue
public import Demonstrandum.Statement.Ownership
import Quod.Datum.Check.Held

/-!
# A unit's function in a library has the unit's meaning

The interpretation of a library takes the meaning of each function of the vocabulary from the
one unit that declares its key (`Meanings.provide`). So a function that a unit of the library
owns has, through the interpretation, the meaning that the unit gives it, at every key that the
vocabulary declares (`Library.function?_of_unit`); a valid library declares every key that a
unit owns (`Library.function?_of_valid`). A key of the core is answered by the core before the
vocabulary, so the law of what the interpretation applies is stated at a key of no core function
(`Library.apply_of_valid`).

A key that a unit declares twice is found at its first declaration, by the unit and by the
interpretation alike; a key that two units declare gives no meaning, and a library has a meaning
for every function of its vocabulary, so no two units of a library declare one key of it.

Whether units own a vocabulary, and whether services route its operations, does not depend on the
order of the units (`Ownership.valid_perm`, `Ownership.routes_perm`). Units own the vocabulary that
they declare together exactly where they stand together (`Ownership.valid_vocabulary`), which is
what closing a deployment asks of its uses. So closing refuses no deployment for its units that has
a meaning at a catalogue (`Catalogue.together_of_assembly`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum

public section

namespace Ownership

/-- Whether a list is exactly what is expected does not depend on its order. -/
theorem exactly_perm {α : Type} [DecidableEq α] (expected : List α) {supplied other : List α}
    (same : supplied.Perm other) : exactly expected supplied = exactly expected other := by
  have held : supplied.contains = other.contains := funext fun entry => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, same.mem_iff]
  simp only [exactly, same.nodup_iff, same.all_eq, held]

/-- Whether units own a vocabulary does not depend on their order. -/
theorem valid_perm (whole : Vocabulary) {units others : List UnitData} (same : units.Perm others) :
    valid whole units = valid whole others := by
  simp only [valid, (same.map _).nodup_iff, same.all_eq, exactly_perm _ (same.flatMap_right _)]

/-- Whether services route the operations of units does not depend on the order of the units. -/
theorem routes_perm {units others : List UnitData} (same : units.Perm others)
    (services : List ServiceName) : routes units services = routes others services := by
  have owned : owns units = owns others := funext fun _ => same.any_eq
  have served : service units = service others := funext fun _ => by simp only [service, owned]
  simp only [routes, served]

/-- Entries that a vocabulary lists in increasing order of keys are exactly those of units, in any
order of the units, by a name that says the key. -/
theorem exactly_of_increasing {α β : Type} [DecidableEq β] (name : α → β) (key : α → Key)
    (named : ∀ first second, name first = name second → key first = key second)
    {listed : List α} {entries : UnitData → List α} {units : List UnitData}
    (same : listed.Perm (units.flatMap entries)) (ordered : increasing (listed.map key) = true) :
    exactly (listed.map name) (units.flatMap fun unit => (entries unit).map name) = true := by
  have distinct : (listed.map name).Nodup :=
    List.pairwise_map.mpr ((List.pairwise_map.mp (pairwise_of_increasing ordered)).imp
      fun {first second} less (equal : name first = name second) =>
        Nat.lt_irrefl _ (named first second equal ▸ less))
  have within : (listed.map name).all (listed.map name).contains = true :=
    List.all_eq_true.mpr fun _ inside => List.contains_iff_mem.mpr inside
  rw [← List.map_flatMap, exactly_perm _ (same.symm.map name)]
  simp only [exactly, distinct, within, decide_true, Bool.and_true]

/-- **Units own the vocabulary that they declare together exactly where they stand together**: what
closing a deployment asks of its uses is what a valid assembly asks of the units of its library. -/
theorem valid_vocabulary (units : List UnitData) :
    valid (UnitData.vocabulary units) units = UnitData.together units := by
  unfold valid UnitData.together
  cases checked : passed (UnitData.vocabulary units).check with
  | false => simp only [Bool.false_and]
  | true =>
    have rules := holds_of_firstRefused _ (show (UnitData.vocabulary units).check = .ok () by
      revert checked
      cases (UnitData.vocabulary units).check <;> simp [passed])
    simp only [Vocabulary.formRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq] at rules
    obtain ⟨⟨types, functions, operations, kinds, -⟩, -⟩ := rules
    have one := exactly_of_increasing (·.key) (·.key) (fun _ _ same => same)
      (orderBy_perm _ (units.flatMap (·.owned.types))) types
    have two := exactly_of_increasing (·.key) (·.key) (fun _ _ same => same)
      (orderBy_perm _ (units.flatMap (·.owned.functions))) functions
    have three := exactly_of_increasing (·.key) (·.listedKey)
      (fun first second same => by rw [OperationDecl.listedKey, OperationDecl.listedKey, same])
      (orderBy_perm _ (units.flatMap (·.owned.operations))) (operations_of_rule operations).2
    have four := exactly_of_increasing (·.key) (·.key) (fun _ _ same => same)
      (orderBy_perm _ (units.flatMap (·.owned.kinds))) kinds
    unfold UnitData.vocabulary at one two three four ⊢
    simp only [one, two, three, four, Bool.and_true]

end Ownership

/-- **Closing refuses no deployment for its units that has a meaning**: the units that it finds
stand together. -/
theorem Catalogue.together_of_assembly {catalogue : Catalogue} {choices : DeploymentChoices}
    {capacity : Nat} {v : Vocabulary} {a : Assembly v}
    (means : catalogue.assembly choices capacity = some ⟨v, a⟩)
    {found : List (UnitRecord × UnitData)}
    (finds : choices.found catalogue.records capacity = some found) :
    UnitData.together (found.map (·.2)) = true := by
  have valid := valid_of_assembly means
  simp only [Assembly.valid, Bool.and_eq_true] at valid
  obtain ⟨placed, -, rfl, declared⟩ := placed_of_assembly means
  have same : UnitData.vocabulary a.library.declarations = PlacedUnit.vocabulary placed :=
    congrArg UnitData.vocabulary declared
  rw [found_of_assembly means finds, ← Ownership.valid_vocabulary, same]
  exact valid.1.1

variable {v : Vocabulary} {carrier : Carriers}

theorem FunctionMeanings.find_of_ofUnits (units : List (Meanings carrier))
    {unit : Meanings carrier} (supplied : unit ∈ units) {key : Key}
    {found : (declaration : FunctionDecl) × FunctionMeaning carrier declaration}
    (owned : FunctionMeanings.find unit.declarations unit.meanings key = some found) :
    (declarations : List FunctionDecl) → (meanings : FunctionMeanings carrier declarations) →
      FunctionMeanings.ofUnits units declarations = some meanings →
      (∃ declaration ∈ declarations, declaration.key = key) →
      FunctionMeanings.find declarations meanings key = some found
  | [], _, _, declared => by simp at declared
  | declaration :: rest, meanings, given, declared => by
    obtain ⟨meaning, others⟩ := meanings
    change (match Meanings.provide units declaration, FunctionMeanings.ofUnits units rest with
      | some meaning, some others => some (meaning, others)
      | _, _ => none) = some (meaning, others) at given
    change (if declaration.key = key then some ⟨declaration, meaning⟩
      else FunctionMeanings.find rest others key) = some found
    split at given
    · rename_i provided rested
      simp only [Option.some.injEq, Prod.mk.injEq] at given
      obtain ⟨rfl, rfl⟩ := given
      split
      · rename_i here
        simp only [Meanings.provide] at provided
        split at provided
        · rename_i first firstMeaning only
          split at provided
          · rename_i same
            subst same
            simp only [Option.some.injEq] at provided
            subst provided
            have mem : found ∈ units.filterMap fun unit =>
                FunctionMeanings.find unit.declarations unit.meanings first.key := by
              rw [here]
              exact List.mem_filterMap.mpr ⟨unit, supplied, owned⟩
            rw [only, List.mem_singleton] at mem
            exact congrArg some mem.symm
          · cases provided
        · cases provided
      · rename_i apart
        obtain ⟨other, inside, keyed⟩ := declared
        rcases List.mem_cons.mp inside with same | later
        · exact absurd (same ▸ keyed) apart
        · exact FunctionMeanings.find_of_ofUnits units supplied owned rest _ rested
            ⟨other, later, keyed⟩
    · cases given

/-- A function that a unit of a library owns has, through the library's interpretation, the
meaning that the unit gives it, at a key that the vocabulary declares. -/
theorem Library.function?_of_unit (library : Library v) {unit : UnitSpec library.carrier}
    (supplied : unit ∈ library.units) {key : Key}
    {found : (declaration : FunctionDecl) × FunctionMeaning library.carrier declaration}
    (owned : FunctionMeanings.find unit.declarations.owned.functions unit.functions key =
      some found)
    (declared : ∃ declaration ∈ v.functions, declaration.key = key) :
    library.interpretation.function? key = some found :=
  FunctionMeanings.find_of_ofUnits (library.units.map UnitSpec.meanings)
    (List.mem_map_of_mem supplied) owned v.functions _ (Option.some_get _).symm declared

/-- In a valid library, a function that a unit owns has, through the interpretation, the
meaning that the unit gives it. -/
theorem Library.function?_of_valid (library : Library v)
    (valid : Ownership.valid v library.declarations = true) {unit : UnitSpec library.carrier}
    (supplied : unit ∈ library.units) {key : Key}
    {found : (declaration : FunctionDecl) × FunctionMeaning library.carrier declaration}
    (owned : FunctionMeanings.find unit.declarations.owned.functions unit.functions key =
      some found) :
    library.interpretation.function? key = some found := by
  refine library.function?_of_unit supplied owned ?_
  have listed := (FunctionMeanings.find_declaration _ unit.functions key).symm
  rw [owned, Option.map_some] at listed
  have mine : key ∈ unit.declarations.owned.functions.map (·.key) := by
    have keyed : decide (found.1.key = key) = true :=
      List.find?_some (p := fun declaration : FunctionDecl => decide (declaration.key = key)) listed
    exact List.mem_map.mpr ⟨found.1, List.mem_of_find?_eq_some listed, of_decide_eq_true keyed⟩
  simp only [Ownership.valid, Ownership.exactly, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at valid
  have whole := valid.1.1.2.2 key (List.mem_flatMap.mpr
    ⟨unit.declarations, List.mem_map_of_mem supplied, mine⟩)
  obtain ⟨declaration, inside, keyed⟩ := List.mem_map.mp whole
  exact ⟨declaration, inside, keyed⟩

/-- In a valid library, a function that a unit owns, at a key of no core function, is applied
through the interpretation as the unit's meaning calls it. -/
theorem Library.apply_of_valid (library : Library v)
    (valid : Ownership.valid v library.declarations = true) {unit : UnitSpec library.carrier}
    (supplied : unit ∈ library.units) {key : Key}
    {found : (declaration : FunctionDecl) × FunctionMeaning library.carrier declaration}
    (owned : FunctionMeanings.find unit.declarations.owned.functions unit.functions key =
      some found)
    (noncore : key ∉ typedCore.map (·.key)) (statics : Statics)
    (arguments : List (Val library.carrier)) :
    library.interpretation.apply key statics arguments = found.2.call statics arguments := by
  have core : FunctionMeanings.find typedCore (typedCoreMeanings library.interpretation.carrier
      library.interpretation.equal library.interpretation.formats
      library.interpretation.ranks) key = none := by
    have listed := FunctionMeanings.find_declaration typedCore
      (typedCoreMeanings library.interpretation.carrier library.interpretation.equal
        library.interpretation.formats library.interpretation.ranks) key
    cases found' : FunctionMeanings.find typedCore (typedCoreMeanings
        library.interpretation.carrier library.interpretation.equal
        library.interpretation.formats library.interpretation.ranks) key with
    | none => rfl
    | some entry =>
      rw [found', Option.map_some] at listed
      have keyed : decide (entry.1.key = key) = true :=
        List.find?_some (p := fun declaration : FunctionDecl => decide (declaration.key = key))
          listed.symm
      exact absurd (List.mem_map.mpr ⟨entry.1, List.mem_of_find?_eq_some listed.symm,
        of_decide_eq_true keyed⟩) noncore
  unfold Interpretation.apply Interpretation.typed?
  rw [core, Option.none_or, library.function?_of_valid valid supplied owned]
  rfl

end

end Demonstrandum
