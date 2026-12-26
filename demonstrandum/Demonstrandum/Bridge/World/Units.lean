module

public import Demonstrandum.Statement.Ownership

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
order of the units (`Ownership.valid_perm`, `Ownership.routes_perm`).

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

end Ownership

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
