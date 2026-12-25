module

public import Quod.Datum.Check.Code
public import Quod.Datum.Least

/-!
# What checked code mentions is declared

The check looks up what an item writes. A written type is well formed where the vocabulary declares
each primitive type and each kind that it names, an expression and a statement are checked at the
declaration of the function or the operation that they name, and each operation that an interface
lists is in scope. So everything that a checked definition or package mentions (`Def.mentions`,
`Package.mentions`) is declared, by its vocabulary or by the core (`Def.mentions_declared`,
`Package.mentions_declared`), and so is everything that a declaration of a checked vocabulary
mentions (`Vocabulary.mentions_declared`).

Each lemma here takes one part of the check that passed and says that what the checked datum
mentions is in scope (`Vocabulary.declaresMention`).
-/

namespace Quod.Datum

@[expose] public section

/-! ## What a check that passed says -/

namespace Check

/-- Two steps of a check that passed: the first gave a value, at which the second passed. -/
theorem of_bind {ε α β : Type} {first : Except ε α} {rest : α → Except ε β} {value : β}
    (passed : first >>= rest = .ok value) :
    ∃ middle, first = .ok middle ∧ rest middle = .ok value := by
  cases first with
  | error refusal => cases passed
  | ok middle => exact ⟨middle, rfl, passed⟩

/-- Each step of a check that goes through a list passed. -/
theorem of_forM {ε α : Type} {step : α → Except ε Unit} : {items : List α} →
    items.forM step = .ok () → ∀ item ∈ items, step item = .ok ()
  | [], _ => fun _ none => nomatch none
  | _ :: _, passed => by
    obtain ⟨_, first, rest⟩ := of_bind passed
    exact List.forall_mem_cons.mpr ⟨first, of_forM rest⟩

end Check

/-! ## What is in scope -/

/-- Whether what is mentioned is in scope of an item with this vocabulary: the vocabulary or the
core declares it. An operation of a kind is mentioned as its kind, and no vocabulary lists it as an
operation. -/
def Vocabulary.declaresMention (vocabulary : Vocabulary) : Mention → Bool
  | .type key => (vocabulary.type? key).isSome
  | .function key => (vocabulary.functionInScope? key).isSome
  | .operation (.declared key) => vocabulary.declaresOperation (.declared key)
  | .operation (.ofKind _ _) => false
  | .kind key => (vocabulary.kind? key).isSome

/-- An operation of a kind is in scope where the kind is. -/
theorem Vocabulary.declaresMention_mention (vocabulary : Vocabulary) (key : OperationKey) :
    vocabulary.declaresMention key.mention = vocabulary.declaresOperation key := by
  cases key with
  | declared key => rfl
  | ofKind kind action =>
    show (vocabulary.kind? kind).isSome = ((vocabulary.kind? kind).map (·.operation action)).isSome
    rw [Option.isSome_map]

/-- What keys mention is in scope where the operations are. -/
theorem Vocabulary.declaresMention_all (vocabulary : Vocabulary) (keys : List OperationKey) :
    (keys.map OperationKey.mention).all vocabulary.declaresMention =
      keys.all vocabulary.declaresOperation := by
  rw [List.all_map]
  exact congrArg keys.all (funext vocabulary.declaresMention_mention)

/-! ## Types and static arguments -/

/-- What the types of a list mention is what each of them mentions. -/
theorem Ty.mentions_of_all {declared : Mention → Bool} : {types : List Ty} →
    (Ty.mentionsAll types).all declared = true → ∀ type ∈ types, type.mentions.all declared = true
  | [], _ => fun _ none => nomatch none
  | _ :: _, all => by
    rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true] at all
    exact List.forall_mem_cons.mpr ⟨all.1, Ty.mentions_of_all all.2⟩

/-- What the types of two lists mention is what those of each do. -/
theorem Ty.mentionsAll_append (one other : List Ty) :
    Ty.mentionsAll (one ++ other) = Ty.mentionsAll one ++ Ty.mentionsAll other := by
  induction one with
  | nil => rfl
  | cons first rest ih =>
    rw [List.cons_append, Ty.mentionsAll, Ty.mentionsAll, ih, List.append_assoc]

theorem Ty.mentionsAll_flatMap {α : Type} {types : α → List Ty} (items : List α) :
    Ty.mentionsAll (items.flatMap types) =
      items.flatMap fun item => Ty.mentionsAll (types item) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, Ty.mentionsAll_append, ih]

section

variable {vocabulary : Vocabulary}

mutual

/-- What a type mentions is declared where a vocabulary declares the type. -/
theorem Vocabulary.mentions_of_declares {classes : Nat → Option TypeClass} : (type : Ty) →
    vocabulary.declares classes type = true → type.mentions.all vocabulary.declaresMention = true
  | .bool, _ | .nat, _ | .bytes, _ | .bounded _, _ | .parameter _ _, _ => rfl
  | .primitive _, declares => by
    rw [Ty.mentions, List.all_cons, List.all_nil, Bool.and_true]
    exact declares
  | .sequence item _, declares => mentions_of_declares item declares
  | .tuple items, declares | .variant items, declares => mentions_of_declaresAll items declares
  | .handle _ _ types, declares => by
    rw [Vocabulary.declares] at declares
    split at declares
    next found =>
      rw [Bool.and_eq_true] at declares
      rw [Ty.mentions, List.all_cons, Bool.and_eq_true]
      exact ⟨Option.isSome_of_eq_some found, mentions_of_declaresAll types declares.2⟩
    next => nomatch declares
termination_by structural type => type

theorem Vocabulary.mentions_of_declaresAll {classes : Nat → Option TypeClass} :
    (types : List Ty) → vocabulary.declaresAll classes types = true →
      (Ty.mentionsAll types).all vocabulary.declaresMention = true
  | [], _ => rfl
  | type :: rest, declares => by
    rw [Vocabulary.declaresAll, Bool.and_eq_true] at declares
    rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_declares type declares.1, mentions_of_declaresAll rest declares.2⟩
termination_by structural types => types

end

/-- What a well formed type mentions is declared. -/
theorem Vocabulary.mentions_of_forms {naturals indices : Nat} {families : List FamilySignature}
    {type : Ty} (forms : vocabulary.forms naturals families indices type = true) :
    type.mentions.all vocabulary.declaresMention = true := by
  rw [Vocabulary.forms, Bool.and_eq_true] at forms
  exact mentions_of_declares type forms.2

theorem Vocabulary.mentions_of_formsAll {naturals indices : Nat}
    {families : List FamilySignature} : {types : List Ty} →
      types.all (vocabulary.forms naturals families indices) = true →
        (Ty.mentionsAll types).all vocabulary.declaresMention = true
  | [], _ => rfl
  | _ :: _, forms => by
    rw [List.all_cons, Bool.and_eq_true] at forms
    rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_forms forms.1, mentions_of_formsAll forms.2⟩

end

section

variable {place : Place}

/-- What static arguments mention is declared where they keep the rules of a use. -/
theorem Place.mentions_of_staticRules {indices : Nat} {signature : StaticSignature}
    {statics : StaticArgs}
    (rules : ∀ rule ∈ place.staticRules indices signature statics, rule.1 = true) :
    statics.mentions.all place.vocabulary.declaresMention = true := by
  simp only [Place.staticRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, beq_iff_eq] at rules
  obtain ⟨-, -, same, written⟩ := rules
  have go : (signatures : List FamilySignature) → (types : List Ty) →
      types.length = signatures.length →
      ((signatures.zip types).all fun entry =>
        place.scopes (indices + entry.1.arity) entry.2 &&
          entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2) = true →
        (Ty.mentionsAll types).all place.vocabulary.declaresMention = true := by
    intro signatures types
    induction types generalizing signatures with
    | nil => exact fun _ _ => rfl
    | cons type rest ih =>
      cases signatures with
      | nil => exact fun same => nomatch same
      | cons signature signatures =>
        intro same written
        rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at written
        rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true]
        exact ⟨Vocabulary.mentions_of_forms written.1.1, ih _ (Nat.succ.inj same) written.2⟩
  exact go _ _ same written

/-! ## Bodies -/

/-- What a checked expression mentions is declared. -/
theorem Place.mentions_of_checkExpression {indices : Nat} {context : List Ty} {type : Ty} :
    (value : Expression) → place.checkExpression indices context type value = .ok () →
      value.mentions.all place.vocabulary.declaresMention = true
  | .function _ _ _, check => by
    rw [Place.checkExpression] at check
    split at check
    next => nomatch check
    next found =>
      rw [Expression.mentions, List.all_cons, Bool.and_eq_true]
      exact ⟨Option.isSome_of_eq_some found, mentions_of_staticRules fun rule member =>
        holds_of_firstRefused _ check rule
          (List.mem_append_left _ (List.mem_append_right _ member))⟩
  | .namedHandle _ _ _, check => by
    rw [Place.checkExpression] at check
    exact Vocabulary.mentions_of_forms
      (holds_of_firstRefused _ check _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | .natural _, _ | .boolean _, _ | .bytes _, _ | .tuple _, _ | .project _ _, _
  | .inject _ _, _ | .sequence _, _ | .handleName _, _ => rfl

mutual

/-- What a checked statement mentions is declared, where what the type of its binder mentions is:
the check of the statements asks that of each binder. -/
theorem Place.mentions_of_checkStatement {allowed : Interface} {indices : Nat}
    {context : List Ty} : (statement : Statement) →
      statement.type.mentions.all place.vocabulary.declaresMention = true →
      place.checkStatement allowed indices context statement = .ok () →
        statement.mentions.all place.vocabulary.declaresMention = true
  | .compute _ value, written, check => by
    rw [Place.checkStatement] at check
    rw [Statement.mentions, List.all_append, Bool.and_eq_true]
    exact ⟨written, mentions_of_checkExpression value check⟩
  | .call .., written, _ => by
    rw [Statement.mentions]
    exact written
  | .op _ _ _ _, written, check => by
    unfold Place.checkStatement at check
    split at check
    next => nomatch check
    next found =>
      rw [Statement.mentions, List.cons_append, List.all_cons, List.all_append,
        Bool.and_eq_true, Bool.and_eq_true, Vocabulary.declaresMention_mention]
      exact ⟨Option.isSome_of_eq_some found, written, mentions_of_staticRules fun rule member =>
        holds_of_firstRefused _ check rule
          (List.mem_append_left _ (List.mem_append_right _ member))⟩
  | .exit _, _, _ => rfl
  | .branch _ _ _ arms, written, check => by
    rw [Place.checkStatement] at check
    split at check
    next => nomatch check
    next =>
      rw [Statement.mentions, List.all_append, Bool.and_eq_true]
      exact ⟨written, mentions_of_checkArms arms check⟩
  | .loop _ _ _ _ _ _ body, written, check => by
    rw [Place.checkStatement] at check
    obtain ⟨_, rules, check⟩ := Check.of_bind check
    have rules := holds_of_firstRefused _ rules
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at rules
    split at check
    next => nomatch check
    next =>
      obtain ⟨_, inside, _⟩ := Check.of_bind check
      simp only [Statement.mentions, Ty.mentionsAll, List.all_append, List.append_nil,
        Bool.and_eq_true]
      exact ⟨⟨written, Vocabulary.mentions_of_forms rules.2.1,
        Vocabulary.mentions_of_forms rules.2.2.1⟩, mentions_of_checkBody body inside⟩
  | .search _ _ _ _ _ _ body, written, check => by
    rw [Place.checkStatement] at check
    obtain ⟨_, rules, check⟩ := Check.of_bind check
    have rules := holds_of_firstRefused _ rules
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at rules
    split at check
    next => nomatch check
    next =>
      obtain ⟨_, inside, _⟩ := Check.of_bind check
      simp only [Statement.mentions, Ty.mentionsAll, List.all_append, List.append_nil,
        Bool.and_eq_true]
      exact ⟨⟨written, Vocabulary.mentions_of_forms rules.2.1,
        Vocabulary.mentions_of_forms rules.2.2.1⟩, mentions_of_checkBody body inside⟩
  | .run _ body .., written, check => by
    rw [Place.checkStatement] at check
    split at check
    next => nomatch check
    next =>
      obtain ⟨_, _, check⟩ := Check.of_bind check
      obtain ⟨_, inside, _⟩ := Check.of_bind check
      rw [Statement.mentions, List.all_append, Bool.and_eq_true]
      exact ⟨written, mentions_of_checkBody body inside⟩
termination_by structural statement => statement

/-- What a checked body mentions is declared. -/
theorem Place.mentions_of_checkBody {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} : (body : Body) → place.checkBody allowed indices context body = .ok type →
      body.mentions.all place.vocabulary.declaresMention = true
  | .mk statements _, check => by
    rw [Place.checkBody] at check
    rw [Body.mentions]
    exact mentions_of_checkStatements statements check
termination_by structural body => body

theorem Place.mentions_of_checkStatements {allowed : Interface} {indices : Nat}
    {context : List Ty} {result : Nat} {type : Ty} : (statements : List Statement) →
      place.checkStatements allowed indices context statements result = .ok type →
        (Statement.mentionsAll statements).all place.vocabulary.declaresMention = true
  | [], _ => rfl
  | statement :: rest, check => by
    rw [Place.checkStatements] at check
    obtain ⟨_, written, check⟩ := Check.of_bind check
    obtain ⟨_, first, check⟩ := Check.of_bind check
    rw [Statement.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_checkStatement statement (Vocabulary.mentions_of_forms
      (holds_of_firstRefused _ written _ List.mem_cons_self)) first,
      mentions_of_checkStatements rest check⟩
termination_by structural statements => statements

theorem Place.mentions_of_checkArms {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} : (arms : List Body) → {payloads : List (Option Ty)} →
      place.checkArms allowed indices context type arms payloads = .ok () →
        (Body.mentionsAll arms).all place.vocabulary.declaresMention = true
  | [], _, _ => rfl
  | _ :: _, [], check => by cases check
  | arm :: rest, _ :: _, check => by
    rw [Place.checkArms] at check
    obtain ⟨_, first, check⟩ := Check.of_bind check
    obtain ⟨_, _, check⟩ := Check.of_bind check
    rw [Body.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_checkBody arm first, mentions_of_checkArms rest check⟩
termination_by structural arms => arms

end

end

/-! ## Items -/

section

variable {vocabulary : Vocabulary} {families : List FamilySignature} {bounds : List InterfaceBound}

theorem Interface.mentions_of_scoped {interface : Interface}
    (written : interface.scoped vocabulary bounds = true) :
    interface.mentions.all vocabulary.declaresMention = true := by
  rw [Interface.scoped, Bool.and_eq_true] at written
  rw [Interface.mentions, vocabulary.declaresMention_all]
  exact written.1

theorem Signature.mentions_of_scoped {signature : Signature}
    (written : signature.scoped vocabulary families bounds = true) :
    signature.mentions.all vocabulary.declaresMention = true := by
  rw [Signature.scoped, Bool.and_eq_true] at written
  rw [Signature.mentions, List.all_append, Bool.and_eq_true]
  exact ⟨Vocabulary.mentions_of_formsAll written.1, Interface.mentions_of_scoped written.2⟩

theorem PackageSignature.mentions_of_scoped {signature : PackageSignature}
    (written : signature.scoped vocabulary families bounds = true) :
    signature.mentions.all vocabulary.declaresMention = true := by
  rw [PackageSignature.scoped, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at written
  obtain ⟨types, ⟨uses, provides⟩, holds⟩ := written
  rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, vocabulary.declaresMention_all,
    List.all_map]
  exact ⟨⟨⟨Vocabulary.mentions_of_formsAll types, provides⟩, Interface.mentions_of_scoped uses⟩,
    holds⟩

theorem Header.mentions_of_rules {header : Header}
    (rules : ∀ rule ∈ header.rules, rule.1 = true) :
    header.mentions.all header.vocabulary.declaresMention = true := by
  rw [Header.mentions, List.all_append, Bool.and_eq_true, List.all_flatMap, List.all_flatMap,
    List.all_eq_true, List.all_eq_true]
  exact ⟨fun signature member => Signature.mentions_of_scoped
      (List.all_eq_true.mp (rules _ List.mem_cons_self) signature member),
    fun signature member => PackageSignature.mentions_of_scoped
      (List.all_eq_true.mp (rules _ (List.mem_cons_of_mem _ List.mem_cons_self)) signature member)⟩

end

/-- **What a checked definition mentions is declared**, by its vocabulary or by the core. -/
theorem Def.mentions_declared {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ()) :
    definition.mentions.all definition.vocabulary.declaresMention = true := by
  obtain ⟨_, _, checked⟩ := Check.of_bind checked
  obtain ⟨_, rules, checked⟩ := Check.of_bind checked
  obtain ⟨_, body, _⟩ := Check.of_bind checked
  have rules := holds_of_firstRefused _ rules
  rw [Def.mentions, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨Header.mentions_of_rules fun rule member => rules rule (List.mem_append_left _ member),
    Signature.mentions_of_scoped (rules _ (List.mem_append_right _ List.mem_cons_self))⟩,
    (definition.place statement).mentions_of_checkBody _ body⟩

/-- What a checked package holds of each kind passes its rules. -/
theorem Package.held_of_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    ∀ entry ∈ package.holds, ∀ rule ∈ package.heldScoped entry, rule.1 = true := by
  obtain ⟨_, _, checked⟩ := Check.of_bind checked
  obtain ⟨_, rules, _⟩ := Check.of_bind checked
  refine fun entry member rule inside => holds_of_firstRefused _ rules rule ?_
  refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
  rw [Package.heldRules, ite_eq_right (by
    rw [List.isEmpty_iff]; exact List.ne_nil_of_mem member)]
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem member, inside⟩)

/-- **The signature of a checked package is in scope** of the package's vocabulary: the check finds
a declaration of each operation that the package provides where it checks the body, and of each kind
that it holds where it checks the value held. -/
theorem Package.scoped_of_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    package.signature.scoped package.vocabulary package.families package.interfaces = true := by
  have held := Package.held_of_check checked
  obtain ⟨_, _, checked⟩ := Check.of_bind checked
  obtain ⟨_, rules, bodies⟩ := Check.of_bind checked
  have written := holds_of_firstRefused _ rules _ (List.mem_append_right _ List.mem_cons_self)
  rw [PackageSignature.written, Bool.and_eq_true] at written
  rw [PackageSignature.scoped, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨written.1, ⟨written.2, List.all_eq_true.mpr fun key member => ?_⟩,
    List.all_eq_true.mpr fun kind member => ?_⟩
  · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    have body := Check.of_forM bodies entry inside
    rw [Package.checkOperation] at body
    split at body
    next => nomatch body
    next found => exact Option.isSome_of_eq_some found
  · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    have rules := held entry inside
    unfold Package.heldScoped at rules
    split at rules
    next => nomatch rules _ List.mem_cons_self
    next found => exact Option.isSome_of_eq_some found

/-- **What a checked package mentions is declared**, by its vocabulary or by the core. -/
theorem Package.mentions_declared {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) :
    package.mentions.all package.vocabulary.declaresMention = true := by
  have written := Package.scoped_of_check checked
  have held := Package.held_of_check checked
  obtain ⟨_, _, checked⟩ := Check.of_bind checked
  obtain ⟨_, rules, bodies⟩ := Check.of_bind checked
  have rules := holds_of_firstRefused _ rules
  rw [Package.mentions, List.all_append, List.all_append, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨Header.mentions_of_rules fun rule member => rules rule (List.mem_append_left _ member),
    PackageSignature.mentions_of_scoped written⟩, ?_⟩, ?_⟩
  · have bodies := Check.of_forM bodies
    generalize package.operations = operations at bodies
    induction operations with
    | nil => rfl
    | cons entry rest ih =>
      rw [List.map_cons, Body.mentionsAll, List.all_append, Bool.and_eq_true]
      refine ⟨?_, ih fun other member => bodies other (List.mem_cons_of_mem _ member)⟩
      have body := bodies entry List.mem_cons_self
      rw [Package.checkOperation] at body
      split at body
      next => nomatch body
      next declaration _ =>
        obtain ⟨_, body, _⟩ := Check.of_bind body
        exact (package.place declaration statement).mentions_of_checkBody _ body
  · generalize package.holds = holds at held
    induction holds with
    | nil => rfl
    | cons entry rest ih =>
      rw [List.map_cons, Ty.mentionsAll, List.all_append, Bool.and_eq_true]
      refine ⟨?_, ih fun other member => held other (List.mem_cons_of_mem _ member)⟩
      have rules := held entry List.mem_cons_self
      unfold Package.heldScoped at rules
      split at rules
      next => nomatch rules _ List.mem_cons_self
      next => exact Vocabulary.mentions_of_forms (rules _ List.mem_cons_self)

/-- **What a declaration of a checked vocabulary mentions is declared**, by the vocabulary or by
the core. -/
theorem Vocabulary.mentions_declared {vocabulary : Vocabulary}
    (checked : vocabulary.check = .ok ()) {one : Mention × List Mention}
    (declares : one ∈ vocabulary.declared) :
    one.2.all vocabulary.declaresMention = true := by
  have rules := holds_of_firstRefused _ checked
  simp only [Vocabulary.formRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq] at rules
  obtain ⟨⟨-, -, -, -, functions, -, operations, -, -, kinds, -, -, reads⟩, -⟩ := rules
  simp only [Vocabulary.declared, List.mem_append, List.mem_map] at declares
  rcases declares with ((⟨_, _, rfl⟩ | ⟨one, member, rfl⟩) | ⟨one, member, rfl⟩) |
    ⟨one, member, rfl⟩
  · rfl
  · exact mentions_of_formsAll (List.all_eq_true.mp functions one member)
  · exact mentions_of_formsAll (List.all_eq_true.mp operations one member)
  · have read := List.all_eq_true.mp reads one member
    rw [Vocabulary.reads] at read
    split at read
    next found =>
      rw [FunctionDecl.readsAs, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at read
      rw [KindDecl.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
        Bool.and_eq_true]
      exact ⟨Option.isSome_of_eq_some found,
        Place.mentions_of_staticRules (List.all_eq_true.mp read.1.1.2),
        mentions_of_formsAll (List.all_eq_true.mp kinds one member)⟩
    next => nomatch read

end

end Quod.Datum
