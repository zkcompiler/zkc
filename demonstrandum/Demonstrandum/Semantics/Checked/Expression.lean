module

public import Demonstrandum.Semantics.Checked.Reads
public import Demonstrandum.Semantics.Checked.SafeLaws
public import Demonstrandum.Semantics.Checked.Class
public import Demonstrandum.Semantics.Instantiate
public import Demonstrandum.Semantics.Checked.Strict

/-!
# A checked expression

An expression that the check passes at a type has a value that reads at the type, or the run
ends there with no fault. The check of each form is the interpreter's reading of that form:
a function is the typed meaning of the declaration in scope, at the values of its static
arguments, and its instantiated types evaluate to the declaration's types there; a natural in
scope has a strict value or stops the run; a part, a case and a recast read what is in scope
at the types in scope.

A function that only a statement may call is a declaration of the interpretation's
vocabulary as every other one is, with a meaning there: the interpreter does not read that a
function is for statements only. So the law holds whether or not the place is a statement's.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## The function of a key -/

/-- The function with a typed meaning at a key is the function in scope of the
interpretation's vocabulary. -/
theorem Interpretation.typed?_declaration (key : Key) :
    (I.typed? key).map (·.1) = vocabulary.functionInScope? key := by
  have core := FunctionMeanings.find_declaration typedCore
    (typedCoreMeanings I.carrier I.formats vocabulary.coinType) key
  have own := FunctionMeanings.find_declaration vocabulary.functions I.functions key
  unfold Interpretation.typed? Vocabulary.functionInScope? Interpretation.function?
  unfold Vocabulary.function?
  rw [← typedCore_eq_core, ← core, ← own]
  cases FunctionMeanings.find typedCore
    (typedCoreMeanings I.carrier I.formats vocabulary.coinType) key <;> rfl

/-- A function in scope of the interpretation's vocabulary has a typed meaning, with that
declaration. -/
theorem Interpretation.typed?_of_functionInScope? {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) :
    ∃ meaning, I.typed? key = some ⟨declaration, meaning⟩ := by
  have law := I.typed?_declaration key
  rw [found] at law
  cases typed : I.typed? key with
  | none => simp [typed] at law
  | some entry =>
    obtain ⟨same, meaning⟩ := entry
    simp only [typed, Option.map_some, Option.some.injEq] at law
    subst law
    exact ⟨meaning, rfl⟩

include I in
/-- The types of a function in scope of the interpretation's vocabulary are written over the
function's own static parameters: the vocabulary is a checked one, and the core passes the
same rule. -/
theorem Interpretation.functionInScope?_scoped {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) :
    (declaration.result :: declaration.parameters).all
      (·.wellScoped declaration.statics.naturals
        (declaration.statics.families.map (·.arity)) 0) = true := by
  have scopedOf : ∀ functions : Vocabulary, declaration ∈ functions.functions →
      (∀ rule ∈ functions.formRules, rule.1 = true) →
      (declaration.result :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals
          (declaration.statics.families.map (·.arity)) 0) = true := by
    intro functions member rules
    have rule := rules (functions.functions.all fun declaration =>
        (declaration.result :: declaration.parameters).all
          (·.wellScoped declaration.statics.naturals
            (declaration.statics.families.map (·.arity)) 0), .scope "function")
      (by simp [Vocabulary.formRules])
    exact List.all_eq_true.mp rule declaration member
  unfold Vocabulary.functionInScope? at found
  cases core : Core.vocabulary.function? key with
  | some first =>
    rw [core, Option.some_or, Option.some.injEq] at found
    subst found
    exact scopedOf Core.vocabulary (List.mem_of_find?_eq_some core)
      (holds_of_firstRefused _ (rfl : Core.vocabulary.wellFormed = .ok ()))
  | none =>
    rw [core, Option.none_or] at found
    exact scopedOf vocabulary (List.mem_of_find?_eq_some found)
      fun rule member => holds_of_firstRefused _ I.checked rule (List.mem_append_left _ member)

/-- A function with a typed meaning, on values that read at its parameters, is its typed
meaning at what they read as. -/
theorem Interpretation.apply_of_decodeAll {key : Key} {declaration : FunctionDecl}
    {meaning : FunctionMeaning I.carrier declaration}
    (found : I.typed? key = some ⟨declaration, meaning⟩) (statics : Statics)
    (arguments : List (Val I.carrier)) (typed : Arguments I.carrier statics declaration.parameters)
    (decoded : decodeAll I.carrier _ arguments = some typed) :
    I.apply key statics arguments =
      (inDomain (meaning statics typed).toOption).map (encode I.carrier _) := by
  unfold Interpretation.apply
  simp only [found]
  rw [decoded]
  rfl

/-! ## The law of a checked expression -/

/-- A result of the interpreter that ends with no fault, and gives a value that `good` holds
of. -/
private def EndsWell {α : Type} (good : α → Prop) : Except Ending α → Prop
  | .ok value => good value
  | .error which => which ≠ .fault

/-- A checked expression, at values that read at the types in scope and at naturals as many
as the place's, in an interpretation whose vocabulary holds the place's, ends well. -/
private theorem evalExpression_endsWell (place : Place) (environment : Environment I)
    (naturals : List Nat) (holds : vocabulary.holds place.vocabulary = true)
    (count : naturals.length = place.naturals) (indices : List Nat) (context : List Ty)
    (values : List (Val I.carrier)) (type : Ty)
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    (expression : Expression) →
    place.checkExpression indices.length context type expression = .ok () →
    EndsWell (Reads I (type.eval naturals environment.families indices))
      (evalExpression I environment naturals indices values type expression)
  | .function key statics arguments, checked => by
    cases declared : place.vocabulary.functionInScope? key with
    | none => simp [Place.checkExpression, declared] at checked
    | some declaration =>
      simp only [Place.checkExpression, declared] at checked
      have rules := holds_of_firstRefused _ checked
      have naturalsCount : statics.naturals.length = declaration.statics.naturals := by
        simpa using rules (statics.naturals.length == declaration.statics.naturals,
          .scope "static naturals") (by simp [Place.staticRules])
      have naturalsScoped :
          statics.naturals.all (·.wellScoped naturals.length indices.length) = true := by
        rw [count]
        exact rules (statics.naturals.all (·.wellScoped place.naturals indices.length),
          .scope "static natural") (by simp [Place.staticRules])
      have familiesCount :
          statics.families.length = declaration.statics.families.length := by
        simpa using rules (statics.families.length == declaration.statics.families.length,
          .scope "static families") (by simp [Place.staticRules])
      have argumentsTyped : typesAt context arguments = some (declaration.parameters.map
          (Ty.instantiate statics.naturals statics.families)) := by
        simpa using rules (typesAt context arguments == some (declaration.parameters.map
          (Ty.instantiate statics.naturals statics.families)), .type "arguments") (by simp)
      have resultTyped :
          type = Ty.instantiate statics.naturals statics.families declaration.result := by
        simpa using rules (type == Ty.instantiate statics.naturals statics.families
          declaration.result, .type "result") (by simp)
      have inScopeHere := Vocabulary.functionInScope?_of_holds holds declared
      obtain ⟨meaning, typedMeaning⟩ := I.typed?_of_functionInScope? inScopeHere
      have closed := I.functionInScope?_scoped inScopeHere
      rw [List.all_cons, Bool.and_eq_true] at closed
      have arities : statics.families.length =
          (declaration.statics.families.map (·.arity)).length := by
        simp [familiesCount]
      obtain ⟨sizesStop, sizesValue⟩ :=
        mapM_strict_of_wellScoped naturals indices statics.naturals naturalsScoped
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentsTyped
      simp only [evalExpression]
      cases sizesIs : statics.naturals.mapM (strict naturals indices) with
      | error which =>
        simp only [bind, Except.bind, EndsWell]
        rw [sizesStop which sizesIs]
        nofun
      | ok sizes =>
        have sizesAre := sizesValue sizes sizesIs
        simp only [bind, Except.bind, located, inScope]
        have groundArguments :
            groundAll naturals environment.families indices
                (declaration.parameters.map (Ty.instantiate statics.naturals statics.families)) =
              Ty.evalAll sizes (statics.families.map (Ty.family naturals environment.families
                indices)) [] declaration.parameters := by
          simp only [groundAll]
          rw [← Ty.evalAll_eq_map, sizesAre, evalAll_instantiate _ _ _ _
            (by rw [Ty.wellScopedAll_eq_all, naturalsCount]; exact closed.2) arities]
        rw [groundArguments] at foundReads
        obtain ⟨typedArguments, decoded⟩ := Option.isSome_iff_exists.mp foundReads
        rw [I.apply_of_decodeAll typedMeaning _ found typedArguments decoded]
        cases outcome : (meaning ⟨sizes, statics.families.map
            (Ty.family naturals environment.families indices)⟩ typedArguments).toOption with
        | none =>
          simp only [inDomain, Except.map, EndsWell]
          nofun
        | some result =>
          simp only [inDomain, Except.map, EndsWell]
          have resultType : type.eval naturals environment.families indices =
              Statics.ground ⟨sizes, statics.families.map
                (Ty.family naturals environment.families indices)⟩ declaration.result := by
            rw [resultTyped, sizesAre, eval_instantiate _ _ _ _
              (by rw [naturalsCount]; exact closed.1) arities]
          rw [resultType]
          exact reads_encode I _ result
  | .natural value, checked => by
    simp only [Place.checkExpression] at checked
    have rules := holds_of_firstRefused _ checked
    have within : value.wellScoped naturals.length indices.length = true := by
      rw [count]
      exact rules (value.wellScoped place.naturals indices.length, .scope "natural") (by simp)
    have isNatural : type = .nat := by
      simpa using rules (type == .nat, .type "natural") (by simp)
    obtain ⟨stops, gives⟩ := strict_of_wellScoped naturals indices value within
    simp only [evalExpression]
    cases strictIs : strict naturals indices value with
    | error which =>
      simp only [Functor.map, Except.map, EndsWell]
      rw [stops which strictIs]
      nofun
    | ok size =>
      simp only [Functor.map, Except.map, EndsWell]
      rw [isNatural]
      exact reads_encode I .nat size
  | .boolean value, checked => by
    simp only [Place.checkExpression] at checked
    have isBoolean : type = .bool := by
      simpa using holds_of_firstRefused _ checked (type == .bool, .type "boolean") (by simp)
    simp only [evalExpression, EndsWell]
    rw [isBoolean]
    exact reads_encode I .bool value
  | .bytes value, checked => by
    simp only [Place.checkExpression] at checked
    have isBytes : type = .bytes := by
      simpa using holds_of_firstRefused _ checked (type == .bytes, .type "bytes") (by simp)
    simp only [evalExpression, EndsWell]
    rw [isBytes]
    exact reads_encode I .bytes value
  | .tuple items, checked => by
    simp only [Place.checkExpression] at checked
    have shaped := holds_of_firstRefused _ checked
      ((typesAt context items).map Ty.tuple == some type, .type "tuple") (by simp)
    cases typesIs : typesAt context items with
    | none => simp [typesIs] at shaped
    | some types =>
      have isTuple : type = .tuple types := by
        simp only [typesIs, Option.map_some, beq_iff_eq, Option.some.injEq] at shaped
        exact shaped.symm
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I items types typesIs
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      rw [isTuple]
      have evaluated : ReadsAll I (Ty.evalAll naturals environment.families indices types) found :=
        by rw [Ty.evalAll_eq_map]; exact foundReads
      exact (reads_tuple I).mpr ⟨_, rfl, evaluated⟩
  | .project tuple position, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i types tupleType
      have partType : types[position]? = some type := by
        simpa using holds_of_firstRefused _ checked
          (types[position]? == some type, .type "part") (by simp)
      obtain ⟨value, located, valueReads⟩ := typed.at I tuple
        (.tuple (Ty.evalAll naturals environment.families indices types))
        (by simp [groundAll, tupleType, Ty.eval])
      obtain ⟨items, rfl, itemsRead⟩ := (reads_tuple I).mp valueReads
      obtain ⟨item, itemAt, itemReads⟩ := itemsRead.at I position
        (type.eval naturals environment.families indices)
        (by rw [Ty.evalAll_eq_map, List.getElem?_map, partType]; rfl)
      simp only [evalExpression, located, itemAt, inScope, EndsWell]
      exact itemReads
    · nomatch checked
  | .inject position payload, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i cases
      have caseRule := holds_of_firstRefused _ checked
        (context[payload]?.isSome && cases[position]? == context[payload]?, .type "case")
        (by simp)
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at caseRule
      obtain ⟨⟨payloadType, payloadIs⟩, caseIs⟩ := caseRule
      rw [payloadIs] at caseIs
      obtain ⟨value, located, valueReads⟩ := typed.at I payload
        (payloadType.eval naturals environment.families indices) (by simp [groundAll, payloadIs])
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      exact (reads_variant I (cases := Ty.evalAll naturals environment.families indices cases)).mpr
        ⟨_, _, _, rfl, by rw [Ty.evalAll_eq_map, List.getElem?_map, caseIs]; rfl, valueReads⟩
    · nomatch checked
  | .sequence items, checked => by
    simp only [Place.checkExpression] at checked
    split at checked
    · rename_i item length
      have rules := holds_of_firstRefused _ checked
      have lengthIs : length = .literal items.length := by
        simpa using rules (length == .literal items.length, .type "length") (by simp)
      have itemsTyped : typesAt context items = some ((List.range items.length).map
          fun position => item.atIndex (.literal position)) := by
        simpa using rules (typesAt context items == some ((List.range items.length).map
          fun position => item.atIndex (.literal position)), .type "items") (by simp)
      obtain ⟨found, located, foundReads⟩ := typed.valuesAt I items _ itemsTyped
      have foundCount : found.length = items.length := by
        simpa using foundReads.length_eq I
      simp only [evalExpression, located, inScope, Functor.map, Except.map, EndsWell]
      subst lengthIs
      change Reads I (.sequence items.length fun position =>
        item.eval naturals environment.families (position.val :: indices))
        (.sequence found.toArray)
      refine (reads_sequence I).mpr
        ⟨found.toArray, rfl, by simpa using foundCount, fun position => ?_⟩
      obtain ⟨value, valueAt, valueReads⟩ := foundReads.at I position.val
        (item.eval naturals environment.families (position.val :: indices))
        (by simp [groundAll, Ty.eval_atIndex, NatExpr.eval, position.isLt])
      obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp valueAt
      simp only [List.getElem_toArray]
      rw [same]
      exact valueReads
    · nomatch checked
  | .recast source value, checked => by
    simp only [Place.checkExpression] at checked
    have sourceIs : context[value]? = some source := by
      simpa using holds_of_firstRefused _ checked
        (context[value]? == some source, .type "recast source") (by simp)
    simp only [evalExpression]
    split
    · rename_i same
      obtain ⟨found, located, foundReads⟩ := typed.at I value
        (source.eval naturals environment.families indices) (by simp [groundAll, sourceIs])
      simp only [located, inScope, EndsWell]
      rw [← Ty.eval_eq_of_sameAt naturals environment.families source type indices same]
      exact foundReads
    · simp only [EndsWell]
      nofun

/-- A checked expression, at values that read at the types in scope: no fault, and a value
that reads at the type that the expression is bound at. -/
theorem checkExpression_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (indices : List Nat) (context : List Ty) (values : List (Val I.carrier)) (type : Ty)
    (expression : Expression)
    (checked : place.checkExpression indices.length context type expression = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    (∀ which, evalExpression I environment naturals indices values type expression = .error which →
      which ≠ .fault) ∧
    ∀ value, evalExpression I environment naturals indices values type expression = .ok value →
      Reads I (type.eval naturals environment.families indices) value :=
  have ends := evalExpression_endsWell I place environment naturals fits.holds fits.naturals
    indices context values type typed expression checked
  ⟨fun which gives => by rw [gives] at ends; exact ends,
    fun value gives => by rw [gives] at ends; exact ends⟩

end

end Demonstrandum
