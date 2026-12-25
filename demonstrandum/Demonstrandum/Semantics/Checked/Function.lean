module

public import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Function

/-!
# The domain of a checked call

For an unguarded function the result has a value given the families at their declared
arities and the values the caller supplied. These are facts about the call.
The interpreter does not inspect the result type to establish them.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {carrier : Carriers}

mutual

/-- A value witnesses the ground test for the existence of a value. -/
theorem hasValue_of_El : (type : GroundTy) → El carrier type → type.hasValue = true
  | .bool, _ | .nat, _ | .bytes, _ | .primitive _, _ | .handle _ _ _, _ => by
    simp only [GroundTy.hasValue]
  | .bounded bound, value => by
    rw [GroundTy.hasValue, decide_eq_true_eq]
    exact Nat.zero_lt_of_lt (show Fin bound from value).isLt
  | .sequence length item, value => by
    rw [GroundTy.hasValue, everyPosition_eq_true]
    exact fun position => hasValue_of_El (item position) (value position)
  | .tuple items, value => by
    rw [GroundTy.hasValue]
    exact hasValueAll_of_ElAll items value
  | .variant cases, value => by
    rw [GroundTy.hasValue]
    exact hasValueAny_of_ElAny cases value
termination_by structural type => type

theorem hasValueAll_of_ElAll :
    (types : List GroundTy) → ElAll carrier types → GroundTy.hasValueAll types = true
  | [], _ => rfl
  | type :: rest, values => by
    rw [GroundTy.hasValueAll, Bool.and_eq_true]
    exact ⟨hasValue_of_El type values.1, hasValueAll_of_ElAll rest values.2⟩
termination_by structural types => types

theorem hasValueAny_of_ElAny :
    (types : List GroundTy) → ElAny carrier types → GroundTy.hasValueAny types = true
  | [], value => nomatch value
  | type :: rest, value => by
    rw [GroundTy.hasValueAny, Bool.or_eq_true]
    cases value with
    | inl here => exact .inl (hasValue_of_El type here)
    | inr later => exact .inr (hasValueAny_of_ElAny rest later)
termination_by structural types => types

end

/-- Every declared family produces types with values at its declared arity. -/
def DeclaredStatics.HasValues {signature : StaticSignature} (inputs : DeclaredStatics signature) :
    Prop :=
  ∀ position arguments count, (inputs.family position arguments count).hasValue = true

private theorem hasValue_extend (arity : Nat) (family : TypeFamily arity)
    (has : ∀ arguments count, (family arguments count).hasValue = true) (arguments : List Nat) :
    (TypeFamily.extend arity family arguments).hasValue = true := by
  cases arity with
  | zero => exact has [] rfl
  | succ n =>
    simp only [TypeFamily.extend]
    split
    · apply has
    · simp [GroundTy.hasValue, GroundTy.hasValueAll]

/-- The representation for evaluating types preserves the declared domain. -/
theorem DeclaredStatics.HasValues.getD {signature : StaticSignature}
    {inputs : DeclaredStatics signature} (has : inputs.HasValues)
    (position : Nat) (there : signature.families[position]?.isSome = true)
    (arguments : List Nat) :
    ((inputs.values.families.getD position (fun _ => .tuple [])) arguments).hasValue = true := by
  have below : position < signature.families.length := by simpa using there
  simp only [DeclaredStatics.values, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    below, ↓reduceDIte, Option.getD_some]
  exact hasValue_extend _ _ (has ⟨position, below⟩) arguments

theorem Statics.declared_hasValues {signature : StaticSignature} {statics : Statics}
    (fits : statics.fits signature = true)
    (has : ∀ i : Fin signature.families.length, ∀ xs : List Nat,
      xs.length = signature.families[i].arity →
      GroundTy.hasValue (statics.families.getD i.val (fun _ => .tuple []) xs) = true) :
    (statics.declared signature fits).HasValues := by
  intro i xs length
  have here : i.val < statics.families.length := by
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp fits).2]
    exact i.isLt
  simpa only [Statics.declared, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem here,
    Option.getD_some] using has i xs length

/-- Every static family passed by a checked use has a value at each index. -/
theorem hasValue_of_staticFamilies {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) (indices : List Nat)
    (signatures : List FamilySignature) (families : List Ty)
    (count : families.length = signatures.length)
    (checked : (signatures.zip families).all (fun entry =>
      place.scopes (indices.length + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2) = true)
    (position : Nat) (present : signatures[position]?.isSome = true) (arguments : List Nat) :
    GroundTy.hasValue ((families.map (Ty.family naturals environment.families indices)).getD
      position (fun _ => .tuple []) arguments) = true := by
  have below : position < signatures.length := by simpa using present
  have within : position < families.length := count.symm ▸ below
  have atPosition := List.all_eq_true.mp checked _
    (List.getElem_mem (l := signatures.zip families) (n := position) (by simp [below, within]))
  rw [List.getElem_zip, Bool.and_eq_true] at atPosition
  have inhabited := (Bool.and_eq_true_iff.mp atPosition.2).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem within,
    Option.map_some, Option.getD_some, Ty.family]
  refine hasValue_eval (fun i => (place.classes i).isSome) _ _ ?_ _ _ inhabited
  intro i there xs
  simp only [Place.classes, Option.isSome_map] at there
  obtain ⟨signature, found⟩ := Option.isSome_iff_exists.mp there
  exact hasValue_of_ofClass (fits.classes i signature found xs)

/-- Only the declared arities and the supplied arguments matter for totality. -/
theorem FunctionMeaning.returns_of_canReturn {declaration : FunctionDecl}
    (meaning : FunctionMeaning carrier declaration) (canReturn : declaration.canReturn = true)
    (total : declaration.guarded = false)
    {inputs : DeclaredStatics declaration.statics} (has : inputs.HasValues)
    (arguments : Arguments carrier inputs.values declaration.parameters) :
    (meaning.run inputs arguments).isSome = true := by
  apply meaning.defined _ _ total
  rw [FunctionDecl.canReturn, total, Bool.false_or] at canReturn
  exact hasValue_of_inhabitedGiven _ _ _ _ _ has.getD (hasValueAll_of_ElAll _ arguments)
    declaration.result canReturn

/-- A core function returns at every static argument and every typed argument: each meaning of
the core is total, whatever the form of its result type. -/
theorem typedCore_returns (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key))
    (formats : Formats carrier) (ranks : Ranks carrier) {key : Key}
    {declaration : FunctionDecl} {meaning : FunctionMeaning carrier declaration}
    (found : FunctionMeanings.find typedCore (typedCoreMeanings carrier equal formats ranks) key =
      some ⟨declaration, meaning⟩)
    (inputs : DeclaredStatics declaration.statics)
    (arguments : Arguments carrier inputs.values declaration.parameters) :
    (meaning.run inputs arguments).isSome = true := by
  have either : ∀ {c : Prop} [Decidable c] {α : Type _} {a b x : Option α},
      (if c then a else b) = x → a = x ∨ b = x := by
    intro _ _ _ _ _ _ same
    split at same
    · exact .inl same
    · exact .inr same
  simp only [typedCore, typedCoreMeanings, FunctionMeanings.find] at found
  repeat'
    first
    | (cases found; rfl)
    | (simp only [reduceCtorEq] at found)
    | (obtain found | found := either found)

/-- **An unguarded function in scope returns** at static arguments whose families have values
and at typed arguments: a core function by its meaning, whatever the form of its result type,
and a function of the vocabulary by the rule that its result has a value by its form. -/
theorem Interpretation.returns_of_functionInScope? {vocabulary : Vocabulary}
    (I : Interpretation vocabulary) {key : Key} {declaration : FunctionDecl}
    {meaning : FunctionMeaning I.carrier declaration}
    (found : vocabulary.functionInScope? key = some declaration)
    (typed : I.typed? key = some ⟨declaration, meaning⟩) (total : declaration.guarded = false)
    {inputs : DeclaredStatics declaration.statics} (has : inputs.HasValues)
    (arguments : Arguments I.carrier inputs.values declaration.parameters) :
    (meaning.run inputs arguments).isSome = true := by
  cases core : FunctionMeanings.find typedCore
      (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key with
  | some entry =>
    unfold Interpretation.typed? at typed
    rw [core, Option.some_or] at typed
    exact typedCore_returns I.carrier I.equal I.formats I.ranks (core.trans typed) inputs arguments
  | none =>
    have notCore : Core.vocabulary.function? key = none := by
      unfold Vocabulary.function?
      rw [← typedCore_eq_core, ← FunctionMeanings.find_declaration typedCore
        (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key, core]
      rfl
    exact meaning.returns_of_canReturn (I.canReturn_of_functionInScope? notCore found) total has
      arguments

end

end Demonstrandum
