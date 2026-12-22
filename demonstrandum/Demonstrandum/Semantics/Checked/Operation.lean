module

import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Semantics.Checked.Safe

/-!
# A checked operation and a checked call

A statement that performs an operation, and one that calls what fills a slot: each is safe
within what the check allowed, and gives a value that reads at the statement's type.

A checked use of an operation is admitted at every run (`admits_of_check`): where the use runs
in an environment that fits its place, the declaration in scope for its key, at the values of
its static arguments there, is a node. The check reads the declarations and the coin types of
the place's vocabulary, and the interpreter builds a node at those of the interpretation's
vocabulary, which holds the place's: a declaration in scope is the same there, and a written
type of a class is of it there too. A written type of a class is of the class at every
instance whose families are of theirs (`ofClass_eval`), and the families of an environment
that fits are. The check of the interpretation's vocabulary writes each reply with a value
wherever the type parameters have one, and a type of a class has one. So where the values
read, the interpreter builds the node (`ofValues_of_admits`), and no path of checked code ends
with the fault of a node that is not admitted.

The check of the interpretation's vocabulary writes a declaration's types over its own static
parameters, so instantiated at the static arguments of a use they read, where the use runs, as
the types of the node. A slot's types are written over the slot's naturals and the holder's
families, and instantiated at the naturals of a call they read as the slot's types at their
values.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## The declaration of an operation in scope -/

/-- The handle of a kind is written over the kind's own static parameters. -/
theorem handle_wellScoped (kind : KindDecl) :
    kind.handle.wellScoped kind.statics.naturals (kind.statics.types.map fun _ => 0) 0 = true := by
  simp [KindDecl.handle, KindDecl.own, OperationStatics.own, Ty.wellScoped, Ty.wellScopedAll_eq_all,
    Size.wellScoped_parameter, List.all_map, List.mem_range, List.getElem?_replicate]

/-- The operations of the core are written over their own static parameters. -/
theorem coreOperations_wellScoped :
    Core.vocabulary.operations.all (fun declaration =>
      (declaration.reply :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals (declaration.statics.types.map fun _ => 0) 0)) =
      true := by
  decide

/-- The families of the static parameters of an operation take no argument. -/
theorem OperationStatics.arities_signature (statics : OperationStatics) :
    statics.signature.families.map (·.arity) = statics.types.map fun _ => 0 := by
  simp only [OperationStatics.signature, List.map_map]
  rfl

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
            (vocabulary.forms declaration.statics.naturals
              declaration.statics.signature.families 0), .scope "operation")
        (by simp [Vocabulary.formRules])
      have formed := Vocabulary.wellScoped_of_formsAll
        (List.all_eq_true.mp rule declaration (List.mem_of_find?_eq_some found))
      rwa [OperationStatics.arities_signature] at formed
    | ofKind kind operation =>
      simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found
      obtain ⟨declared, inVocabulary, rfl⟩ := found
      have rule := holds_of_firstRefused _ checked
        (vocabulary.kinds.all fun kind =>
          [kind.payload, kind.index, kind.answer].all
            (vocabulary.forms kind.statics.naturals kind.statics.signature.families 0),
         .scope "kind") (by simp [Vocabulary.formRules])
      have own := Vocabulary.wellScoped_of_formsAll
        (List.all_eq_true.mp rule declared (List.mem_of_find?_eq_some inVocabulary))
      rw [OperationStatics.arities_signature] at own
      have handle := handle_wellScoped declared
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at own
      cases operation <;>
        simp only [KindDecl.operation, List.all_cons, List.all_nil, handle, own, Bool.and_self]

/-- The replies of the operations of the core have a value by their form wherever their type
parameters have one. -/
theorem coreOperations_inhabited :
    Core.vocabulary.operations.all (fun declaration =>
      declaration.reply.inhabited fun position => declaration.statics.types[position]?.isSome) =
      true := by
  decide

/-- The reply of an operation in scope of a checked vocabulary has a value by its form wherever
the operation's type parameters have one. -/
theorem operationInScope?_inhabited {vocabulary : Vocabulary}
    (checked : vocabulary.check = .ok ()) {key : OperationKey} {declaration : OperationDecl}
    (found : vocabulary.operationInScope? key = some declaration) :
    declaration.reply.inhabited (fun position => declaration.statics.types[position]?.isSome) =
      true := by
  unfold Vocabulary.operationInScope? at found
  cases core : Core.vocabulary.operation? key with
  | some first =>
    rw [core, Option.some_or] at found
    cases found
    cases key with
    | declared key =>
      simp only [Vocabulary.operation?] at core
      exact List.all_eq_true.mp coreOperations_inhabited _ (List.mem_of_find?_eq_some core)
    | ofKind kind operation =>
      simp [Vocabulary.operation?, Vocabulary.kind?, Core.vocabulary] at core
  | none =>
    rw [core, Option.none_or] at found
    cases key with
    | declared key =>
      have rule := holds_of_firstRefused _ checked
        (vocabulary.operations.all fun declaration => declaration.reply.inhabited fun position =>
          declaration.statics.types[position]?.isSome, .type "reply")
        (by simp [Vocabulary.formRules])
      exact List.all_eq_true.mp rule declaration (List.mem_of_find?_eq_some found)
    | ofKind kind operation =>
      simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found
      obtain ⟨declared, inVocabulary, rfl⟩ := found
      have rule := holds_of_firstRefused _ checked
        (vocabulary.kinds.all fun kind => kind.answer.inhabited fun position =>
          kind.statics.types[position]?.isSome, .type "answer")
        (by simp [Vocabulary.formRules])
      have answer := List.all_eq_true.mp rule declared (List.mem_of_find?_eq_some inVocabulary)
      cases operation with
      | send | receive => simp only [KindDecl.operation, KindDecl.handle, Ty.inhabited]
      | query => exact answer

/-! ## Classes of a vocabulary that holds another -/

mutual

/-- A written coin type, by some primitive coin types, is one by any wider choice of them. -/
theorem Ty.isCoin_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) (parameters : Nat → Bool) :
    (type : Ty) → type.isCoin coin parameters = true → type.isCoin wider parameters = true
  | .bool, _ => by simp only [Ty.isCoin]
  | .bounded _, written => by simpa only [Ty.isCoin] using written
  | .primitive key, written => by
    simp only [Ty.isCoin] at written ⊢
    exact within key written
  | .sequence item _, written => by
    simp only [Ty.isCoin] at written ⊢
    exact Ty.isCoin_mono within parameters item written
  | .tuple items, written => by
    simp only [Ty.isCoin] at written ⊢
    exact Ty.isCoinAll_mono within parameters items written
  | .parameter _ _, written => by simpa only [Ty.isCoin] using written
  | .nat, written | .bytes, written | .variant _, written | .handle _ _ _, written => by
    simp only [Ty.isCoin, Bool.false_eq_true] at written
termination_by structural type => type

/-- Written coin types, by some primitive coin types, are ones by any wider choice of them. -/
theorem Ty.isCoinAll_mono {coin wider : Key → Bool}
    (within : ∀ key, coin key = true → wider key = true) (parameters : Nat → Bool) :
    (types : List Ty) → Ty.isCoinAll coin parameters types = true →
      Ty.isCoinAll wider parameters types = true
  | [], _ => by simp only [Ty.isCoinAll]
  | type :: rest, written => by
    simp only [Ty.isCoinAll, Bool.and_eq_true] at written ⊢
    exact ⟨Ty.isCoin_mono within parameters type written.1,
      Ty.isCoinAll_mono within parameters rest written.2⟩
termination_by structural types => types

end

/-- A written type of a class by the coin types of a vocabulary is one by those of every
vocabulary that holds it. -/
theorem admitsWritten_of_holds {whole part : Vocabulary} (held : whole.holds part = true)
    (classes : Nat → Option TypeClass) (bound : TypeClass) (type : Ty)
    (admitted : bound.admitsWritten part.coinType classes type = true) :
    bound.admitsWritten whole.coinType classes type = true := by
  unfold TypeClass.admitsWritten at admitted ⊢
  rw [Bool.and_eq_true] at admitted ⊢
  refine ⟨admitted.1, ?_⟩
  cases bound with
  | any => rfl
  | data => exact admitted.2
  | coin => exact Ty.isCoin_mono (fun _ => coinType_of_holds held) _ type admitted.2

/-! ## Admitted type arguments -/

/-- Ground types are admitted as the type parameters of an operation one by one. -/
theorem admitsTypes_cons (coin : Key → Bool) (bound : TypeClass) (bounds : List TypeClass)
    (type : GroundTy) (types : List GroundTy) :
    admitsTypes coin (bound :: bounds) (type :: types) =
      (ofClass coin bound type && admitsTypes coin bounds types) := rfl

/-- Ground types that are admitted as the type parameters of an operation are each of the
class that is asked for. -/
theorem ofClass_of_admitsTypes {coin : Key → Bool} :
    (bounds : List TypeClass) → (types : List GroundTy) → admitsTypes coin bounds types = true →
      ∀ (position : Nat) (bound : TypeClass) (type : GroundTy), bounds[position]? = some bound →
        types[position]? = some type →
        ofClass coin bound type = true
  | [], _, _, _, _, _, absent, _ => by simp at absent
  | _ :: _, [], _, _, _, _, _, absent => by simp at absent
  | _ :: _, _ :: _, admitted, 0, _, _, boundIs, typeIs => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.getElem?_cons_zero, Option.some.injEq] at boundIs typeIs
    subst boundIs typeIs
    exact admitted.1
  | _ :: bounds, _ :: types, admitted, position + 1, bound, type, boundIs, typeIs => by
    simp only [admitsTypes, Bool.and_eq_true] at admitted
    simp only [List.getElem?_cons_succ] at boundIs typeIs
    exact ofClass_of_admitsTypes bounds types admitted.2 position bound type boundIs typeIs

/-- The reply of a declaration that has a value by its form wherever the declaration's type
parameters have one has a value at type arguments that are admitted. -/
theorem hasValue_reply {coin : Key → Bool} {declaration : OperationDecl}
    (naturals : List Nat) {types : List GroundTy}
    (inhabited : declaration.reply.inhabited
      (fun position => declaration.statics.types[position]?.isSome) = true)
    (admitted : admitsTypes coin declaration.statics.types types = true) :
    GroundTy.hasValue ((Statics.ofTypes naturals types).ground declaration.reply) = true := by
  have counted := length_of_admitsTypes _ _ admitted
  refine hasValue_eval _ naturals (types.map fun type _ => type) ?_ declaration.reply []
    inhabited
  intro position present arguments
  obtain ⟨bound, boundIs⟩ := Option.isSome_iff_exists.mp present
  have below : position < types.length := by
    rw [counted]
    exact (List.getElem?_eq_some_iff.mp boundIs).1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some]
  exact hasValue_of_ofClass
    (ofClass_of_admitsTypes _ _ admitted position bound _ boundIs (List.getElem?_eq_getElem below))

/-- Type arguments of an operation that the check of a use passed are, where the use runs in
an environment that fits its place, of the classes of the operation's type parameters, by the
coin types of the interpretation's vocabulary. -/
theorem admitsTypes_of_check {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) (indices : List Nat) :
    (bounds : List TypeClass) → (families : List Ty) →
    families.length = bounds.length →
    ((bounds.map fun bound => (⟨0, bound⟩ : FamilySignature)).zip families).all (fun entry =>
      place.scopes (indices.length + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2) = true →
    admitsTypes vocabulary.coinType bounds
      (families.map (·.eval naturals environment.families indices)) = true
  | [], [], _, _ => rfl
  | [], _ :: _, count, _ | _ :: _, [], count, _ => nomatch count
  | bound :: bounds, family :: families, count, rule => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at rule
    rw [List.map_cons, admitsTypes_cons, Bool.and_eq_true]
    refine ⟨?_, admitsTypes_of_check fits indices bounds families
      (Nat.succ.inj count) rule.2⟩
    refine ofClass_eval vocabulary.coinType place.classes bound family naturals
      environment.families indices
      (admitsWritten_of_holds fits.holds place.classes bound family rule.1.2) ?_
    intro position found present arguments
    simp only [Place.classes, Option.map_eq_some_iff] at present
    obtain ⟨signature, there, rfl⟩ := present
    exact fits.classes position signature there arguments

/-! ## A checked use of an operation is admitted -/

/-- A checked use of an operation is admitted at every run: where the use runs in an
environment that fits its place, the declaration in scope for its key in the interpretation's
vocabulary, at the values of the use's static arguments there, is a node. -/
theorem admits_of_check {place : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I place bindings environment naturals) {allowed : Interface}
    {indices : List Nat} {context : List Ty} {type : Ty} {key : OperationKey}
    {statics : StaticArgs} {arguments : List Nat}
    (checked : place.checkStatement allowed indices.length context
      (.op type key statics arguments) = .ok ()) :
    ∃ declaration, vocabulary.operationInScope? key = some declaration ∧
      admits vocabulary declaration (statics.naturals.map (·.eval naturals indices))
        (statics.families.map (·.eval naturals environment.families indices)) = true := by
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i declaration lookup
  have rules := holds_of_firstRefused _ checked
  simp only [Place.staticRules, OperationStatics.signature, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map,
    beq_iff_eq] at rules
  obtain ⟨-, naturalCount, -, familyCount, familyRule, -, -⟩ := rules
  have whole := Vocabulary.operationInScope?_of_holds fits.holds lookup
  have keyIs := Vocabulary.operationInScope?_key whole
  have typesAdmitted := admitsTypes_of_check I fits indices declaration.statics.types
    statics.families familyCount familyRule
  refine ⟨declaration, whole, ?_⟩
  simp only [admits, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨by rw [keyIs]; exact whole, by rw [List.length_map, naturalCount]⟩,
    typesAdmitted⟩, ?_⟩
  exact hasValue_reply _ (operationInScope?_inhabited I.checked whole) typesAdmitted

/-! ## A node from values -/

/-- The node of a key in scope, at static values that are admitted and at values that read at
the declared parameters there, is built: of that declaration, at those static values, with
what the values read as. -/
theorem ofValues_of_admits {key : OperationKey} {declaration : OperationDecl}
    {naturals : List Nat} {types : List GroundTy} {values : List (Val I.carrier)}
    (found : vocabulary.operationInScope? key = some declaration)
    (admitted : admits vocabulary declaration naturals types = true)
    (typed : ReadsAll I (Ty.evalAll (Statics.ofTypes naturals types).naturals
      (Statics.ofTypes naturals types).families [] declaration.parameters) values) :
    ∃ arguments, Operation.ofValues I key naturals types values =
      .ok ⟨declaration, naturals, types, admitted, arguments⟩ := by
  obtain ⟨arguments, decoded⟩ := Option.isSome_iff_exists.mp typed
  refine ⟨arguments, ?_⟩
  unfold Operation.ofValues
  simp only [found]
  rw [dite_eq_left_of_eq_true (eq_true admitted), decoded]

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
  obtain ⟨declaration, whole, admitted⟩ := admits_of_check I fits checked
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i inPlace lookup
  have same : declaration = inPlace := by
    rw [Vocabulary.operationInScope?_of_holds fits.holds lookup] at whole
    exact (Option.some.inj whole).symm
  subst same
  have rules := holds_of_firstRefused _ checked
  simp only [Place.staticRules, OperationStatics.signature, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map,
    beq_iff_eq] at rules
  obtain ⟨permitted, naturalCount, staticsFormed, familyCount, -, argumentRule, replyRule⟩ :=
    rules
  subst replyRule
  have keyIs := Vocabulary.operationInScope?_key whole
  have written := operationInScope?_wellScoped I.checked whole
  rw [← naturalCount, List.all_cons, Bool.and_eq_true] at written
  have staticsScoped := Place.wellScoped_of_sizesAll staticsFormed
  rw [← fits.naturals] at staticsScoped
  have sizesAre := mapM_sized_of_wellScoped _ _ statics.naturals staticsScoped
  obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentRule
  show Safe I _ _ (evalOperation I environment naturals indices values key statics arguments)
  unfold evalOperation
  simp only [sizesAre, bind, Except.bind, located, inScope]
  rw [groundAll_instantiate_node _ statics declaration.statics.types written.2 familyCount]
    at foundReads
  obtain ⟨_, built⟩ := ofValues_of_admits I whole admitted foundReads
  rw [built]
  refine safe_map I (mid := fun _ => True)
    (safe_perform I _ ?_ (fun _ => trivial)) (fun reply _ => ?_)
  · show declaration.key ∈ (allowed.at bindings).keys
    rw [keyIs]
    exact mem_at_keys (List.contains_iff_mem.mp permitted)
  · rw [eval_instantiate_node _ statics declaration.statics.types written.1 familyCount]
    exact reads_encode I _ reply

/-- A checked call, at values that read at the types in scope, is the meaning of what fills one of
the place's slots, at naturals as many as the slot's signature has and values in scope that read at
its parameters, within what the check allowed. -/
theorem call_at (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (slot : Nat) (sizes : List Size) (arguments : List Nat)
    (checked : place.checkStatement allowed indices.length context
      (.call type slot sizes arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    ∃ (signature : Signature) (callee : Meaning I) (found : List (Val I.carrier)),
      place.slots[slot]? = some signature ∧ environment.slots[slot]? = some callee ∧
      signature.interface.inside allowed = true ∧
      (sizes.map (·.eval naturals indices)).length = signature.naturals ∧
      valuesAt values arguments = some found ∧
      ReadsAll I (groundAll (sizes.map (·.eval naturals indices)) environment.families []
        signature.parameters) found ∧
      type.eval naturals environment.families indices =
        signature.result.eval (sizes.map (·.eval naturals indices)) environment.families [] ∧
      evalStatement I environment naturals (.call type slot sizes arguments) indices values =
        callee (sizes.map (·.eval naturals indices)) found := by
  simp only [Place.checkStatement] at checked
  split at checked
  · exact nomatch checked
  rename_i signature present
  have rules := holds_of_firstRefused _ checked
  simp only [Place.naturalRules, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, beq_iff_eq] at rules
  obtain ⟨sizeCount, sizesFormed, argumentRule, resultRule, inside⟩ := rules
  subst resultRule
  have signatureScoped := fits.slotsScoped signature (List.mem_of_getElem? present)
  rw [List.all_cons, Bool.and_eq_true, List.all_eq_true] at signatureScoped
  have sizesScoped := Place.wellScoped_of_sizesAll sizesFormed
  rw [← fits.naturals] at sizesScoped
  have givenAre := mapM_sized_of_wellScoped _ _ sizes sizesScoped
  obtain ⟨found, located, foundReads⟩ := typed.valuesAt I arguments _ argumentRule
  obtain ⟨callee, filled, -⟩ := forall₂_getElem? fits.slots present
  have parametersAre : groundAll naturals environment.families indices
      (signature.parameters.map (Ty.instantiate sizes [])) =
        groundAll (sizes.map (·.eval naturals indices)) environment.families []
          signature.parameters := by
    simp only [groundAll, List.map_map]
    exact List.map_congr_left fun parameter member =>
      eval_instantiate_naturals parameter sizes signature.naturals place.arities
        (signatureScoped.2 parameter member) naturals environment.families indices
  rw [parametersAre] at foundReads
  refine ⟨signature, callee, found, present, filled, inside,
    by rw [List.length_map]; exact sizeCount,
    located, foundReads, eval_instantiate_naturals signature.result sizes signature.naturals
      place.arities signatureScoped.1 naturals environment.families indices, ?_⟩
  rw [evalStatement_call]
  simp only [callMeaning, filled, givenAre, located, inScope, bind, Except.bind]
  rfl

/-- A checked call is safe as what fills the slot is, within what the check allowed. -/
theorem call_safe (place : Place) (bindings : List (List OperationKey))
    (environment : Environment I) (naturals : List Nat)
    (fits : Fits I place bindings environment naturals)
    (allowed : Interface) (indices : List Nat) (context : List Ty) (values : List (Val I.carrier))
    (type : Ty) (slot : Nat) (sizes : List Size) (arguments : List Nat)
    (checked : place.checkStatement allowed indices.length context
      (.call type slot sizes arguments) = .ok ())
    (typed : ReadsAll I (groundAll naturals environment.families indices context) values) :
    Safe I (keyed I (allowed.at bindings).keys)
      (Reads I (type.eval naturals environment.families indices))
      (evalStatement I environment naturals (.call type slot sizes arguments) indices values) := by
  obtain ⟨signature, callee, found, present, filled, inside, count, -, reads, typeIs, meant⟩ :=
    call_at I place bindings environment naturals fits allowed indices context values type slot
      sizes arguments checked typed
  obtain ⟨other, otherAt, calleeSafe⟩ := forall₂_getElem? fits.slots present
  cases Option.some.inj (otherAt.symm.trans filled)
  rw [meant, typeIs]
  exact safe_mono I (calleeSafe _ found count reads)
    (fun _ member => at_keys_of_inside inside member) (fun _ reads => reads)

end

end Demonstrandum
