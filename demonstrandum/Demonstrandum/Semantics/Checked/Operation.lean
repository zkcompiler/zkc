module

public import Demonstrandum.Semantics.Reads
public import Demonstrandum.Semantics.Safe
public import Demonstrandum.Semantics.Checked.Class
public import Demonstrandum.Semantics.Instantiate
public import Demonstrandum.Semantics.Checked.Strict

/-!
# A checked operation and a checked call

A statement that performs an operation, and one that calls what fills a slot: each is safe
within what the check allowed, and gives a value that reads at the statement's type.

The check reads the declarations and the coin types of the place's vocabulary, and the
interpreter builds a node at those of the interpretation's vocabulary, which holds the place's:
a declaration in scope is the same there, and a written coin type is still one. The check of
the interpretation's vocabulary writes a declaration's types over its own static parameters,
so instantiated at the static arguments of a use they read, where the use runs, as the types
of the node. A slot's types are written over the slot's naturals and the holder's families,
and instantiated at the naturals of a call they read as the slot's types at their values.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## The declaration of an operation in scope -/

/-- An operation that a vocabulary declares, or one of a kind that it declares, is declared
under the key that finds it. -/
theorem operation?_key {vocabulary : Vocabulary} {key : OperationKey}
    {declaration : OperationDecl} (found : vocabulary.operation? key = some declaration) :
    declaration.key = key := by
  cases key with
  | declared key => exact (find?_key OperationDecl.key _ _ _ found).2
  | ofKind kind operation =>
    simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found
    obtain ⟨declared, inVocabulary, rfl⟩ := found
    have keyIs := (find?_key KindDecl.key _ _ _ inVocabulary).2
    cases operation <;> simp only [KindDecl.operation, keyIs]

/-- An operation in scope of a unit is declared under the key that finds it. -/
theorem operationInScope?_key {vocabulary : Vocabulary} {key : OperationKey}
    {declaration : OperationDecl} (found : vocabulary.operationInScope? key = some declaration) :
    declaration.key = key := by
  unfold Vocabulary.operationInScope? at found
  cases core : Core.vocabulary.operation? key with
  | some first =>
    rw [core, Option.some_or] at found
    cases found
    exact operation?_key core
  | none =>
    rw [core, Option.none_or] at found
    exact operation?_key found

/-- The handle of a kind is written over the kind's own static parameters. -/
theorem handle_wellScoped (kind : KindDecl) :
    kind.handle.wellScoped kind.statics.naturals (kind.statics.types.map fun _ => 0) 0 = true := by
  simp [KindDecl.handle, KindDecl.own, Ty.wellScoped, Ty.wellScopedAll_eq_all,
    NatExpr.wellScoped, List.all_map, List.mem_range, List.getElem?_replicate]

/-- The operations of the core are written over their own static parameters. -/
theorem coreOperations_wellScoped :
    Core.vocabulary.operations.all (fun declaration =>
      (declaration.reply :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals (declaration.statics.types.map fun _ => 0) 0)) =
      true := by
  decide

/-- The reply and the parameter types of an operation in scope of a checked vocabulary are
written over the operation's own static parameters. -/
theorem operationInScope?_wellScoped {vocabulary : Vocabulary}
    (checked : vocabulary.check = .ok ()) {key : OperationKey} {declaration : OperationDecl}
    (found : vocabulary.operationInScope? key = some declaration) :
    (declaration.reply :: declaration.parameters).all
      (·.wellScoped declaration.statics.naturals (declaration.statics.types.map fun _ => 0) 0) =
      true := by
  unfold Vocabulary.operationInScope? at found
  cases core : Core.vocabulary.operation? key with
  | some first =>
    rw [core, Option.some_or] at found
    cases found
    cases key with
    | declared key =>
      simp only [Vocabulary.operation?] at core
      exact List.all_eq_true.mp coreOperations_wellScoped _ (List.mem_of_find?_eq_some core)
    | ofKind kind operation =>
      simp [Vocabulary.operation?, Vocabulary.kind?, Core.vocabulary] at core
  | none =>
    rw [core, Option.none_or] at found
    cases key with
    | declared key =>
      have rule := holds_of_firstRefused _ checked
        (vocabulary.operations.all fun declaration =>
          (declaration.reply :: declaration.parameters).all
            (·.wellScoped declaration.statics.naturals
              (declaration.statics.types.map fun _ => 0) 0), .scope "operation")
        (by simp [Vocabulary.formRules])
      exact List.all_eq_true.mp rule declaration (List.mem_of_find?_eq_some found)
    | ofKind kind operation =>
      simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found
      obtain ⟨declared, inVocabulary, rfl⟩ := found
      have rule := holds_of_firstRefused _ checked
        (vocabulary.kinds.all fun kind =>
          [kind.payload, kind.index, kind.answer].all
            (·.wellScoped kind.statics.naturals (kind.statics.types.map fun _ => 0) 0),
         .scope "kind") (by simp [Vocabulary.formRules])
      have own := List.all_eq_true.mp rule declared (List.mem_of_find?_eq_some inVocabulary)
      have handle := handle_wellScoped declared
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at own
      cases operation <;>
        simp only [KindDecl.operation, List.all_cons, List.all_nil, handle, own, Bool.and_self]

/-! ## Coin types of a vocabulary that holds another -/

mutual

/-- A written coin type by some primitive coin types is one by more of them. -/
theorem coinForm_mono {coin wider : Key → Bool} (more : ∀ key, coin key = true → wider key = true)
    (parameters : Nat → Bool) :
    (type : Ty) → type.coinForm coin parameters = true → type.coinForm wider parameters = true
  | .bool, _ | .bounded _, _ => by simp only [Ty.coinForm]
  | .primitive key, form => by
    simp only [Ty.coinForm] at form ⊢
    exact more key form
  | .sequence item _, form => by
    simp only [Ty.coinForm] at form ⊢
    exact coinForm_mono more parameters item form
  | .tuple items, form => by
    simp only [Ty.coinForm] at form ⊢
    exact coinFormAll_mono more parameters items form
  | .parameter _ _, form => by simpa only [Ty.coinForm] using form
  | .nat, form | .bytes, form | .variant _, form | .handle _ _ _, form => by
    simp only [Ty.coinForm, Bool.false_eq_true] at form
termination_by structural type => type

/-- Written coin types by some primitive coin types are ones by more of them. -/
theorem coinFormAll_mono {coin wider : Key → Bool}
    (more : ∀ key, coin key = true → wider key = true) (parameters : Nat → Bool) :
    (types : List Ty) → Ty.coinFormAll coin parameters types = true →
      Ty.coinFormAll wider parameters types = true
  | [], _ => by simp only [Ty.coinFormAll]
  | type :: rest, form => by
    simp only [Ty.coinFormAll, Bool.and_eq_true] at form ⊢
    exact ⟨coinForm_mono more parameters type form.1, coinFormAll_mono more parameters rest form.2⟩
termination_by structural types => types

end

/-- A written type of a class by the coin types of a vocabulary is one by those of every
vocabulary that holds it. -/
theorem admitsWritten_of_holds {whole part : Vocabulary} (held : whole.holds part = true)
    (classes : Nat → Option TypeClass) (bound : TypeClass) (type : Ty)
    (admitted : bound.admitsWritten part.coinType classes type = true) :
    bound.admitsWritten whole.coinType classes type = true := by
  cases bound with
  | any => rfl
  | data => exact admitted
  | coin => exact coinForm_mono (fun _ => coinType_of_holds held) _ type admitted

/-- Ground types are admitted in form one by one. -/
theorem admitsTypesForm_cons (coin : Key → Bool) (bound : TypeClass) (bounds : List TypeClass)
    (type : GroundTy) (types : List GroundTy) :
    admitsTypesForm coin (bound :: bounds) (type :: types) =
      (ofClassForm coin bound type && admitsTypesForm coin bounds types) := by
  cases bound <;> rfl

/-- Type arguments of an operation that the check of a use passed are, where the use runs in
an environment that fits its place, of the classes of the operation's type parameters, in
form, by the coin types of the interpretation's vocabulary. -/
theorem admitsTypesForm_of_check {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) (indices : List Nat) :
    (bounds : List TypeClass) → (families : List Ty) →
    families.length = bounds.length →
    ((bounds.map fun bound => (⟨0, bound⟩ : FamilySignature)).zip families).all (fun entry =>
      place.scopes (indices.length + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2) = true →
    admitsTypesForm vocabulary.coinType bounds
      (families.map (·.eval naturals environment.families indices)) = true
  | [], [], _, _ => rfl
  | [], _ :: _, count, _ | _ :: _, [], count, _ => nomatch count
  | bound :: bounds, family :: families, count, rule => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at rule
    rw [List.map_cons, admitsTypesForm_cons, Bool.and_eq_true]
    refine ⟨?_, admitsTypesForm_of_check fits indices bounds families
      (Nat.succ.inj count) rule.2⟩
    refine ofClassForm_eval vocabulary.coinType place.classes bound family naturals
      environment.families indices
      (admitsWritten_of_holds fits.holds place.classes bound family rule.1.2) ?_
    intro position found present arguments
    simp only [Place.classes, Option.map_eq_some_iff] at present
    obtain ⟨signature, there, rfl⟩ := present
    exact fits.classes position signature there arguments

/-! ## The types of a node -/

/-- A declaration's type, instantiated at static arguments whose families take no argument and
read where the use runs, is the declaration's type at the static values of the use as a node
holds them. `bounds` are the classes of the declaration's type parameters. -/
theorem eval_instantiate_node (type : Ty) (statics : StaticArgs) (bounds : List TypeClass)
    (closed : type.wellScoped statics.naturals.length (bounds.map fun _ => 0) 0 = true)
    (count : statics.families.length = bounds.length)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (Ty.instantiate statics.naturals statics.families type).eval naturals families indices =
      (Statics.ofTypes (statics.naturals.map (·.eval naturals indices))
        (statics.families.map (·.eval naturals families indices))).ground type := by
  rw [eval_instantiate type statics.naturals statics.families (bounds.map fun _ => 0) closed
    (by rw [List.length_map]; exact count) naturals families indices]
  simp only [Statics.ground, Statics.ofTypes]
  refine Ty.eval_congr_families statics.naturals.length (bounds.map fun _ => 0) 0 _ _ _ []
    (fun position arity present arguments length => ?_) type closed
  simp only [List.getElem?_map, Option.map_eq_some_iff] at present
  obtain ⟨_, inBounds, rfl⟩ := present
  have below : position < statics.families.length :=
    count ▸ (List.getElem?_eq_some_iff.mp inBounds).1
  rw [List.eq_nil_of_length_eq_zero length]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some, Ty.family, List.reverse_nil, List.nil_append]

/-- A declaration's types, instantiated at static arguments whose families take no argument
and read where the use runs, are the declaration's types at the static values of the use as a
node holds them. -/
theorem groundAll_instantiate_node (types : List Ty) (statics : StaticArgs)
    (bounds : List TypeClass)
    (closed : types.all (·.wellScoped statics.naturals.length (bounds.map fun _ => 0) 0) = true)
    (count : statics.families.length = bounds.length)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    groundAll naturals families indices
        (types.map (Ty.instantiate statics.naturals statics.families)) =
      let node := Statics.ofTypes (statics.naturals.map (·.eval naturals indices))
        (statics.families.map (·.eval naturals families indices))
      Ty.evalAll node.naturals node.families [] types := by
  rw [List.all_eq_true] at closed
  simp only [groundAll, List.map_map, Ty.evalAll_eq_map]
  exact List.map_congr_left fun type member =>
    eval_instantiate_node type statics bounds (closed type member) count naturals families indices

/-- A slot's type, with its naturals instantiated at the naturals of a call and read where the
call runs, is the slot's type at the values of those naturals and the holder's families. -/
theorem eval_instantiate_naturals (type : Ty) (sizes : List NatExpr) (naturalCount : Nat)
    (arities : List Nat) (closed : type.wellScoped naturalCount arities 0 = true)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (Ty.instantiate sizes [] type).eval naturals families indices =
      type.eval (sizes.map (·.eval naturals indices)) families [] := by
  have substituted := Ty.eval_substitute_bodies (fun position => sizes.getD position (.literal 0))
    [] naturals families indices (sizes.map (·.eval naturals indices))
    (fun position => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases sizes[position]? <;> rfl)
    type []
  simp only [List.nil_append, List.map_nil, List.length_nil, List.drop_zero] at substituted
  exact substituted.trans (Ty.eval_append_indices naturalCount arities _ families [] indices type
    closed)

/-! ## A node from values -/

/-- The node of a key in scope, at static values of the form of a node and at values that read
at the declared parameters there: no fault, and a node of that declaration and those static
values. -/
theorem ofValues_of_form {key : OperationKey} {declaration : OperationDecl}
    {naturals : List Nat} {types : List GroundTy} {values : List (Val I.carrier)}
    (found : vocabulary.operationInScope? key = some declaration)
    (form : admitsForm vocabulary declaration naturals types = true)
    (typed : ReadsAll I (Ty.evalAll (Statics.ofTypes naturals types).naturals
      (Statics.ofTypes naturals types).families [] declaration.parameters) values) :
    (∀ which, Operation.ofValues I key naturals types values = .error which → which ≠ .fault) ∧
    ∀ operation, Operation.ofValues I key naturals types values = .ok operation →
      operation.declaration = declaration ∧ operation.naturals = naturals ∧
        operation.types = types := by
  unfold Operation.ofValues
  simp only [found]
  split
  · obtain ⟨arguments, decoded⟩ := Option.isSome_iff_exists.mp typed
    rw [decoded]
    exact ⟨fun _ ended => (nomatch ended), fun operation given => by
      cases given
      exact ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨fun which ended => by cases ended; decide, fun _ given => nomatch given⟩

/-! ## Lists in relation -/

/-- Lists in relation, position by position: where the first has an entry, the second has one
in relation to it. -/
theorem forall₂_getElem? {α β : Type} {relation : α → β → Prop} :
    {left : List α} → {right : List β} → List.Forall₂ relation left right →
    {position : Nat} → {first : α} → left[position]? = some first →
    ∃ second, right[position]? = some second ∧ relation first second
  | _, _, .nil, _, _, present => by simp at present
  | _, _, .cons head _, 0, _, present => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at present
    subst present
    exact ⟨_, rfl, head⟩
  | _, _, .cons _ tail, _ + 1, _, present => by
    simp only [List.getElem?_cons_succ] at present ⊢
    exact forall₂_getElem? tail present

/-! ## Interfaces -/

/-- A key of an interface is a key of it at what its parameters are bound to. -/
theorem mem_at_keys {bindings : List (List OperationKey)} {interface : Interface}
    {key : OperationKey} (member : key ∈ interface.keys) : key ∈ (interface.at bindings).keys := by
  simp only [Interface.at, List.mem_eraseDups, List.mem_append]
  exact Or.inl member

/-- An interface inside another has, at what their parameters are bound to, keys of the
other. -/
theorem at_keys_of_inside {bindings : List (List OperationKey)} {inner outer : Interface}
    (inside : inner.inside outer = true) {key : OperationKey}
    (member : key ∈ (inner.at bindings).keys) : key ∈ (outer.at bindings).keys := by
  simp only [Interface.inside, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    at inside
  simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map]
    at member ⊢
  rcases member with inKeys | ⟨keys, ⟨position, inParameters, rfl⟩, inKeys⟩
  · exact Or.inl (inside.1 key inKeys)
  · exact Or.inr ⟨_, ⟨position, inside.2 position inParameters, rfl⟩, inKeys⟩

/-! ## The two statements -/

/-- A checked operation is the node of an allowed key, with a reply that reads at its type. -/
theorem operation_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (key : OperationKey) (statics : StaticArgs) (arguments : List Nat)
    (checked : place.checkStatement allowed indices.length context
      (.op type key statics arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.op type key statics arguments) indices values) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i declaration lookup
  have rules := holds_of_firstRefused _ checked
  simp only [Place.staticRules, OperationStatics.signature, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map,
    beq_iff_eq] at rules
  obtain ⟨permitted, naturalCount, staticsScoped, familyCount, familyRule, argumentRule,
    replyRule⟩ := rules
  subst replyRule
  have whole := Vocabulary.operationInScope?_of_holds fits.holds lookup
  have keyIs := operationInScope?_key whole
  have declared := operationInScope?_wellScoped I.checked whole
  rw [← naturalCount, List.all_cons, Bool.and_eq_true] at declared
  rw [← fits.naturals] at staticsScoped
  obtain ⟨stops, gives⟩ := mapM_strict_of_wellScoped _ _ statics.naturals staticsScoped
  obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentRule
  show Safe I _ _ (evalOperation I environment naturals indices values key statics arguments)
  unfold evalOperation
  cases sized : statics.naturals.mapM (strict naturals indices) with
  | error which =>
    simp only [bind, Except.bind]
    exact safe_exit I (by rw [stops which sized]; decide)
  | ok sizes =>
    have sizesAre := gives sizes sized
    subst sizesAre
    simp only [bind, Except.bind, located, inScope]
    have form : admitsForm vocabulary declaration (statics.naturals.map (·.eval naturals indices))
        (statics.families.map (·.eval naturals environment.families indices)) = true := by
      simp only [admitsForm, keyIs, whole, beq_self_eq_true, List.length_map, naturalCount,
        Bool.true_and]
      exact admitsTypesForm_of_check I fits indices declaration.statics.types statics.families
        familyCount familyRule
    rw [groundAll_instantiate_node _ statics declaration.statics.types declared.2 familyCount]
      at foundReads
    obtain ⟨noFault, built⟩ := ofValues_of_form I whole form foundReads
    cases node : Operation.ofValues I key (statics.naturals.map (·.eval naturals indices))
      (statics.families.map (·.eval naturals environment.families indices)) found with
    | error which => exact safe_exit I (noFault which node)
    | ok operation =>
      obtain ⟨declarationIs, naturalsAre, typesAre⟩ := built operation node
      refine safe_map I (mid := fun _ => True)
        (safe_perform I operation ?_ (fun _ => trivial)) (fun reply _ => ?_)
      · show operation.declaration.key ∈ (allowed.at bindings).keys
        rw [declarationIs, keyIs]
        exact mem_at_keys (List.contains_iff_mem.mp permitted)
      · have typeIs : (Ty.instantiate statics.naturals statics.families declaration.reply).eval
            naturals environment.families indices = operation.reply := by
          rw [eval_instantiate_node _ statics declaration.statics.types declared.1 familyCount]
          show _ = (Statics.ofTypes operation.naturals operation.types).ground
            operation.declaration.reply
          rw [declarationIs, naturalsAre, typesAre]
        rw [typeIs]
        exact reads_encode I operation.reply reply

/-- A checked call is safe as what fills the slot is, within what the check allowed. -/
theorem call_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (slot : Nat) (sizes : List NatExpr) (arguments : List Nat)
    (checked : place.checkStatement allowed indices.length context
      (.call type slot sizes arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.call type slot sizes arguments) indices values) := by
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i signature present
  have rules := holds_of_firstRefused _ checked
  simp only [Place.naturalRules, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq] at rules
  obtain ⟨sizeCount, sizesScoped, argumentRule, resultRule, inside⟩ := rules
  subst resultRule
  have signatureScoped := fits.slotsScoped signature (List.mem_of_getElem? present)
  rw [List.all_cons, Bool.and_eq_true, List.all_eq_true] at signatureScoped
  rw [← fits.naturals] at sizesScoped
  obtain ⟨stops, gives⟩ := mapM_strict_of_wellScoped _ _ sizes sizesScoped
  obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentRule
  obtain ⟨callee, filled, calleeSafe⟩ := forall₂_getElem? fits.slots present
  simp only [evalStatement, filled, located, inScope, bind, Except.bind]
  cases sized : sizes.mapM (strict naturals indices) with
  | error which => exact safe_exit I (by rw [stops which sized]; decide)
  | ok given =>
    have givenAre := gives given sized
    subst givenAre
    have parametersAre : groundAll naturals environment.families indices
        (signature.parameters.map (Ty.instantiate sizes [])) =
          groundAll (sizes.map (·.eval naturals indices)) environment.families []
            signature.parameters := by
      simp only [groundAll, List.map_map]
      exact List.map_congr_left fun parameter member =>
        eval_instantiate_naturals parameter sizes signature.naturals place.arities
          (signatureScoped.2 parameter member) naturals environment.families indices
    rw [parametersAre] at foundReads
    have resultIs := eval_instantiate_naturals signature.result sizes signature.naturals
      place.arities signatureScoped.1 naturals environment.families indices
    rw [resultIs]
    exact safe_mono I (calleeSafe _ found (by rw [List.length_map]; exact sizeCount) foundReads)
      (fun _ member => at_keys_of_inside inside member) (fun _ reads => reads)

end

end Demonstrandum
