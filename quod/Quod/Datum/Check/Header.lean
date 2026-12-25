module

public import Quod.Datum.Check.Mentions

/-!
# What the check asks of the vocabulary in a header

The check of an item reads the item's vocabulary in two ways: it asks that the vocabulary passes a
check of its own, and it looks up what the item mentions. A vocabulary that holds another gives the
same declaration as the other for each key that the other declares. So a part of the check has one
result with both, where the smaller one declares what the checked datum mentions
(`Place.checkBody_over`, `Signature.scoped_over`), and an item that passes its check with one
vocabulary passes it with a part of that vocabulary exactly where the part passes the check of
vocabularies and declares what the item mentions (`Def.check_iff`, `Package.check_iff`).
-/

namespace Quod.Datum

@[expose] public section

/-! ## Lists -/

namespace Check

/-- Two conditions that agree on the items of a list hold of all of them alike. -/
theorem all_congr {α : Type} {first second : α → Bool} : {items : List α} →
    (∀ item ∈ items, first item = second item) → items.all first = items.all second
  | [], _ => rfl
  | item :: _, same => by
    rw [List.all_cons, List.all_cons, same item List.mem_cons_self,
      all_congr fun one member => same one (List.mem_cons_of_mem _ member)]

/-- The same of two lists that are gone through together, where the conditions agree on the items of
the second. -/
theorem all_zip_congr {α β : Type} {first second : α × β → Bool} {left : List α}
    {right : List β} (same : ∀ one ∈ right, ∀ other, first (other, one) = second (other, one)) :
    (left.zip right).all first = (left.zip right).all second :=
  all_congr fun entry member => same entry.2 (List.of_mem_zip member).2 entry.1

/-- Two steps that agree on the items of a list go through it alike. -/
theorem forM_congr {ε α : Type} {first second : α → Except ε Unit} : {items : List α} →
    (∀ item ∈ items, first item = second item) → items.forM first = items.forM second
  | [], _ => rfl
  | item :: rest, same => by
    show (first item >>= fun _ => rest.forM first) = (second item >>= fun _ => rest.forM second)
    rw [same item List.mem_cons_self,
      forM_congr fun one member => same one (List.mem_cons_of_mem _ member)]

end Check

/-! ## Types -/

section

variable {whole part : Vocabulary}

/-- A function in scope of a part is the one in scope of the whole. -/
theorem Vocabulary.functionInScope?_eq (held : whole.holds part = true) {key : Key}
    (declared : part.declaresMention (.function key) = true) :
    part.functionInScope? key = whole.functionInScope? key := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp declared
  rw [found, functionInScope?_of_holds held found]

/-- An operation in scope of a part is the one in scope of the whole. -/
theorem Vocabulary.operationInScope?_eq (held : whole.holds part = true) {key : OperationKey}
    (declared : part.declaresOperation key = true) :
    part.operationInScope? key = whole.operationInScope? key := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp declared
  rw [found, operationInScope?_of_holds held found]

/-- A kind that a part declares is the one of the whole. -/
theorem Vocabulary.kind?_eq (held : whole.holds part = true) {key : Key}
    (declared : part.declaresMention (.kind key) = true) :
    part.kind? key = whole.kind? key := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp declared
  obtain ⟨member, same⟩ := find?_key KindDecl.key _ _ _ found
  rw [found, ← same, kind?_of_holds held member]

/-- A primitive type that a part declares is the one of the whole. -/
theorem Vocabulary.type?_eq (held : whole.holds part = true) {key : Key}
    (declared : part.declaresMention (.type key) = true) :
    part.type? key = whole.type? key := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp declared
  rw [found, type?_of_holds held found]

mutual

theorem Ty.isCoin_eq (held : whole.holds part = true) {parameters : Nat → Bool} : (type : Ty) →
    type.mentions.all part.declaresMention = true →
      type.isCoin part.coinType parameters = type.isCoin whole.coinType parameters
  | .bool, _ | .nat, _ | .bytes, _ | .bounded _, _ | .parameter _ _, _ | .variant _, _
  | .handle _ _ _, _ => rfl
  | .primitive key, declared => by
    rw [Ty.mentions, List.all_cons, Bool.and_eq_true] at declared
    show part.coinType key = whole.coinType key
    unfold Vocabulary.coinType
    rw [Vocabulary.type?_eq held declared.1]
  | .sequence item _, declared => Ty.isCoin_eq held item declared
  | .tuple items, declared => Ty.isCoinAll_eq held items declared
termination_by structural type => type

theorem Ty.isCoinAll_eq (held : whole.holds part = true) {parameters : Nat → Bool} :
    (types : List Ty) → (Ty.mentionsAll types).all part.declaresMention = true →
      Ty.isCoinAll part.coinType parameters types = Ty.isCoinAll whole.coinType parameters types
  | [], _ => rfl
  | type :: rest, declared => by
    rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    rw [Ty.isCoinAll, Ty.isCoinAll, Ty.isCoin_eq held type declared.1,
      Ty.isCoinAll_eq held rest declared.2]
termination_by structural types => types

end

theorem TypeClass.admitsWritten_eq (held : whole.holds part = true)
    {classes : Nat → Option TypeClass} {type : Ty} (bound : TypeClass)
    (declared : type.mentions.all part.declaresMention = true) :
    bound.admitsWritten part.coinType classes type =
      bound.admitsWritten whole.coinType classes type := by
  unfold TypeClass.admitsWritten
  cases bound <;> simp only [Ty.isCoin_eq held type declared]

mutual

theorem Vocabulary.declares_eq (held : whole.holds part = true)
    {classes : Nat → Option TypeClass} : (type : Ty) →
      type.mentions.all part.declaresMention = true →
        part.declares classes type = whole.declares classes type
  | .bool, _ | .nat, _ | .bytes, _ | .bounded _, _ | .parameter _ _, _ => rfl
  | .primitive _, declared => by
    rw [Ty.mentions, List.all_cons, Bool.and_eq_true] at declared
    rw [Vocabulary.declares, Vocabulary.declares, Vocabulary.type?_eq held declared.1]
  | .sequence item _, declared => Vocabulary.declares_eq held item declared
  | .tuple items, declared | .variant items, declared =>
    Vocabulary.declaresAll_eq held items declared
  | .handle kind _ types, declared => by
    rw [Ty.mentions, List.all_cons, Bool.and_eq_true] at declared
    rw [Vocabulary.declares, Vocabulary.declares, Vocabulary.kind?_eq held declared.1,
      Vocabulary.declaresAll_eq held types declared.2]
    split
    next =>
      rw [Check.all_zip_congr (second := fun entry =>
        entry.1.admitsWritten whole.coinType classes entry.2) fun type member bound =>
          TypeClass.admitsWritten_eq held bound (Ty.mentions_of_all declared.2 type member)]
    next => rfl
termination_by structural type => type

theorem Vocabulary.declaresAll_eq (held : whole.holds part = true)
    {classes : Nat → Option TypeClass} : (types : List Ty) →
      (Ty.mentionsAll types).all part.declaresMention = true →
        part.declaresAll classes types = whole.declaresAll classes types
  | [], _ => rfl
  | type :: rest, declared => by
    rw [Ty.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    rw [Vocabulary.declaresAll, Vocabulary.declaresAll,
      Vocabulary.declares_eq held type declared.1, Vocabulary.declaresAll_eq held rest declared.2]
termination_by structural types => types

end

/-- **A type is well formed in a part as in the whole**, where the part declares what the type
mentions. -/
theorem Vocabulary.forms_eq (held : whole.holds part = true) {naturals indices : Nat}
    {families : List FamilySignature} {type : Ty}
    (declared : type.mentions.all part.declaresMention = true) :
    part.forms naturals families indices type = whole.forms naturals families indices type := by
  unfold Vocabulary.forms
  rw [Vocabulary.declares_eq held type declared]

theorem Vocabulary.formsAll_eq (held : whole.holds part = true) {naturals indices : Nat}
    {families : List FamilySignature} {types : List Ty}
    (declared : (Ty.mentionsAll types).all part.declaresMention = true) :
    types.all (part.forms naturals families indices) =
      types.all (whole.forms naturals families indices) :=
  Check.all_congr fun type member =>
    Vocabulary.forms_eq held (Ty.mentions_of_all declared type member)

theorem Vocabulary.takesNone_eq (held : whole.holds part = true) {kinds : List Key}
    {key : OperationKey} (declared : part.declaresOperation key = true) :
    part.takesNone kinds key = whole.takesNone kinds key := by
  cases key with
  | ofKind _ _ => rfl
  | declared _ =>
    unfold Vocabulary.takesNone
    dsimp only
    rw [Vocabulary.operationInScope?_eq held declared]

end

/-! ## Bodies -/

/-- A place with another vocabulary. -/
abbrev Place.over (place : Place) (part : Vocabulary) : Place := { place with vocabulary := part }

section

variable {place : Place} {part : Vocabulary}

theorem Place.staticRules_over (held : place.vocabulary.holds part = true) {indices : Nat}
    {signature : StaticSignature} {statics : StaticArgs}
    (declared : statics.mentions.all part.declaresMention = true) :
    (place.over part).staticRules indices signature statics =
      place.staticRules indices signature statics := by
  unfold Place.staticRules
  rw [Check.all_zip_congr (second := fun entry => place.scopes (indices + entry.1.arity) entry.2 &&
    entry.1.bound.admitsWritten place.vocabulary.coinType place.classes entry.2)
    fun type member signature => by
      have declared := Ty.mentions_of_all declared type member
      show (part.forms _ _ _ type && _) = (place.vocabulary.forms _ _ _ type && _)
      rw [Vocabulary.forms_eq held declared, TypeClass.admitsWritten_eq held _ declared]
      rfl]
  rfl

/-- A kind is read by its function in a part as in the whole, where the part declares what the kind
mentions. -/
theorem Vocabulary.reads_eq {whole : Vocabulary} (held : whole.holds part = true) {kind : KindDecl}
    (declared : kind.mentions.all part.declaresMention = true) :
    part.reads kind = whole.reads kind := by
  rw [KindDecl.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true] at declared
  unfold Vocabulary.reads
  rw [Vocabulary.functionInScope?_eq held declared.1]
  split
  next declaration _ =>
    have rules := Place.staticRules_over (place := ⟨whole, kind.statics.naturals,
      kind.statics.signature.families, [], [], [], false, Option.none⟩) held (indices := 0)
        (signature := declaration.statics) declared.2.1
    unfold FunctionDecl.readsAs
    dsimp only at rules ⊢
    rw [rules]
  next => rfl

theorem Place.checkExpression_over (held : place.vocabulary.holds part = true) {indices : Nat}
    {context : List Ty} {type : Ty} : (value : Expression) →
      value.mentions.all part.declaresMention = true →
        (place.over part).checkExpression indices context type value =
          place.checkExpression indices context type value
  | .function _ _ _, declared => by
    rw [Expression.mentions, List.all_cons, Bool.and_eq_true] at declared
    unfold Place.checkExpression
    dsimp only
    rw [Vocabulary.functionInScope?_eq held declared.1]
    split
    · rfl
    · rw [Place.staticRules_over held declared.2]
  | .namedHandle kind statics _, declared => by
    unfold Place.checkExpression Place.scopes
    dsimp only
    rw [Vocabulary.forms_eq held (type := .handle kind statics.naturals statics.families) declared]
  | .natural _, _ | .boolean _, _ | .bytes _, _ | .tuple _, _ | .project _ _, _
  | .inject _ _, _ | .sequence _, _ | .handleName _, _ => rfl

theorem Place.under_over (held : place.vocabulary.holds part = true)
    {signature : PackageSignature} {allowed : Interface}
    (declared : allowed.keys.all part.declaresOperation = true) :
    (place.over part).under signature allowed = place.under signature allowed := by
  unfold Place.under Vocabulary.passes
  rw [List.filter_congr fun key member => by
    rw [Vocabulary.takesNone_eq held (List.all_eq_true.mp declared key member)]]

/-- What a body under a package may perform is in scope where what is allowed around it and what the
package provides are. -/
theorem Place.declares_under {signature : PackageSignature} {allowed : Interface}
    (declared : allowed.keys.all part.declaresOperation = true)
    (provided : signature.provides.all part.declaresOperation = true) :
    (place.under signature allowed).keys.all part.declaresOperation = true := by
  unfold Place.under
  split
  · rw [List.all_append, declared, provided]
    rfl
  · rw [List.all_append, provided, Bool.and_true, List.all_eq_true]
    exact fun key member => List.all_eq_true.mp declared key (List.mem_filter.mp member).1

/-- What a statement mentions holds what its type mentions. -/
theorem Statement.mentions_type {declared : Mention → Bool} {statement : Statement}
    (all : statement.mentions.all declared = true) :
    statement.type.mentions.all declared = true := by
  cases statement with
  | exit => rfl
  | call => rw [Statement.mentions] at all; exact all
  | op =>
    rw [Statement.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true] at all
    exact all.2.1
  | loop | search =>
    rw [Statement.mentions, Ty.mentionsAll, List.append_assoc, List.all_append,
      Bool.and_eq_true] at all
    exact all.1
  | compute | branch | run =>
    rw [Statement.mentions, List.all_append, Bool.and_eq_true] at all
    exact all.1

/-- An operation has one check with a vocabulary and with a part of it that declares what the
operation mentions. -/
theorem Place.checkOp_over (held : place.vocabulary.holds part = true) {allowed : Interface}
    {indices : Nat} {context : List Ty} {type : Ty} {key : OperationKey} {statics : StaticArgs}
    {arguments : List Nat} (performed : part.declaresOperation key = true)
    (declared : statics.mentions.all part.declaresMention = true) :
    (place.over part).checkStatement allowed indices context (.op type key statics arguments) =
      place.checkStatement allowed indices context (.op type key statics arguments) := by
  unfold Place.checkStatement
  dsimp only
  rw [Vocabulary.operationInScope?_eq held performed]
  split
  · rfl
  · rw [Place.staticRules_over held declared]

mutual

/-- The check of a statement has one result with a vocabulary and with a part of it that declares
what the statement mentions, what is allowed around it and what the packages of the place provide:
under a package that holds a kind, the check reads the declaration of each operation that is
allowed. -/
theorem Place.checkStatement_over (held : place.vocabulary.holds part = true)
    (provided : ∀ signature ∈ place.packages,
      signature.provides.all part.declaresOperation = true) {allowed : Interface}
    (performs : allowed.keys.all part.declaresOperation = true) {indices : Nat}
    {context : List Ty} : (statement : Statement) →
      statement.mentions.all part.declaresMention = true →
        (place.over part).checkStatement allowed indices context statement =
          place.checkStatement allowed indices context statement
  | .compute _ value, declared => by
    rw [Statement.mentions, List.all_append, Bool.and_eq_true] at declared
    rw [Place.checkStatement, Place.checkStatement]
    exact Place.checkExpression_over held value declared.2
  | .call .., _ | .exit _, _ => rfl
  | .op _ _ _ _, declared => by
    rw [Statement.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true, Vocabulary.declaresMention_mention] at declared
    exact Place.checkOp_over held declared.1 declared.2.2
  | .branch _ _ _ arms, declared => by
    rw [Statement.mentions, List.all_append, Bool.and_eq_true] at declared
    rw [Place.checkStatement, Place.checkStatement]
    split
    · rfl
    · exact Place.checkArms_over held provided performs arms declared.2
  | .loop _ _ _ _ _ _ body, declared | .search _ _ _ _ _ _ body, declared => by
    simp only [Statement.mentions, Ty.mentionsAll, List.all_append, List.append_nil,
      Bool.and_eq_true] at declared
    rw [Place.checkStatement, Place.checkStatement]
    unfold Place.scopes
    dsimp only
    rw [Vocabulary.forms_eq held declared.1.2.1, Vocabulary.forms_eq held declared.1.2.2]
    split
    · rfl
    · rw [Place.checkBody_over held provided performs body declared.2]
      rfl
  | .run _ body package _ _ _, declared => by
    rw [Statement.mentions, List.all_append, Bool.and_eq_true] at declared
    rw [Place.checkStatement, Place.checkStatement,
      show (place.over part).packages[package]? = place.packages[package]? from rfl]
    split
    · rfl
    next signature found =>
      rw [Place.under_over held performs, Place.checkBody_over held provided
        (Place.declares_under performs (provided signature (List.mem_of_getElem? found))) body
          declared.2]
      rfl
termination_by structural statement => statement

theorem Place.checkBody_over (held : place.vocabulary.holds part = true)
    (provided : ∀ signature ∈ place.packages,
      signature.provides.all part.declaresOperation = true) {allowed : Interface}
    (performs : allowed.keys.all part.declaresOperation = true) {indices : Nat}
    {context : List Ty} : (body : Body) → body.mentions.all part.declaresMention = true →
      (place.over part).checkBody allowed indices context body =
        place.checkBody allowed indices context body
  | .mk statements _, declared => by
    rw [Body.mentions] at declared
    rw [Place.checkBody, Place.checkBody]
    exact Place.checkStatements_over held provided performs statements declared
termination_by structural body => body

theorem Place.checkStatements_over (held : place.vocabulary.holds part = true)
    (provided : ∀ signature ∈ place.packages,
      signature.provides.all part.declaresOperation = true) {allowed : Interface}
    (performs : allowed.keys.all part.declaresOperation = true) {indices : Nat}
    {context : List Ty} {result : Nat} : (statements : List Statement) →
      (Statement.mentionsAll statements).all part.declaresMention = true →
        (place.over part).checkStatements allowed indices context statements result =
          place.checkStatements allowed indices context statements result
  | [], _ => by rw [Place.checkStatements, Place.checkStatements]
  | statement :: rest, declared => by
    rw [Statement.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    rw [Place.checkStatements, Place.checkStatements,
      Place.checkStatement_over held provided performs statement declared.1,
      Place.checkStatements_over held provided performs rest declared.2]
    unfold Place.scopes
    dsimp only
    rw [Vocabulary.forms_eq held (Statement.mentions_type declared.1)]
termination_by structural statements => statements

theorem Place.checkArms_over (held : place.vocabulary.holds part = true)
    (provided : ∀ signature ∈ place.packages,
      signature.provides.all part.declaresOperation = true) {allowed : Interface}
    (performs : allowed.keys.all part.declaresOperation = true) {indices : Nat}
    {context : List Ty} {type : Ty} : (arms : List Body) → {payloads : List (Option Ty)} →
      (Body.mentionsAll arms).all part.declaresMention = true →
        (place.over part).checkArms allowed indices context type arms payloads =
          place.checkArms allowed indices context type arms payloads
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | arm :: rest, _ :: _, declared => by
    rw [Body.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    rw [Place.checkArms, Place.checkArms,
      Place.checkBody_over held provided performs arm declared.1,
      Place.checkArms_over held provided performs rest declared.2]
termination_by structural arms => arms

end

end

/-! ## Items -/

section

variable {whole part : Vocabulary}

theorem Vocabulary.declaresOperation_eq (held : whole.holds part = true)
    {keys : List OperationKey} (declared : keys.all part.declaresOperation = true) :
    keys.all part.declaresOperation = keys.all whole.declaresOperation :=
  Check.all_congr fun key member => congrArg Option.isSome
    (Vocabulary.operationInScope?_eq held (List.all_eq_true.mp declared key member))

/-- Where each operation listed is declared, an item is refused for what else the signature
writes. -/
theorem Vocabulary.refusal_of_declared {vocabulary : Vocabulary} {listed : List OperationKey}
    {place : String} (declared : listed.all vocabulary.declaresOperation = true) :
    vocabulary.refusal listed place = .scope place := by
  have found : (listed.find? fun key => !vocabulary.declaresOperation key) = Option.none :=
    List.find?_eq_none.mpr fun key member => by
      simp only [List.all_eq_true.mp declared key member, Bool.not_true, Bool.false_eq_true,
        not_false_eq_true]
  rw [Vocabulary.refusal, found]

theorem Vocabulary.refusal_over (held : whole.holds part = true) {listed : List OperationKey}
    {place : String} (declared : listed.all part.declaresOperation = true) :
    part.refusal listed place = whole.refusal listed place := by
  rw [refusal_of_declared declared,
    refusal_of_declared ((Vocabulary.declaresOperation_eq held declared).symm.trans declared)]

theorem Interface.scoped_over (held : whole.holds part = true) {bounds : List InterfaceBound}
    {interface : Interface} (declared : interface.mentions.all part.declaresMention = true) :
    interface.scoped part bounds = interface.scoped whole bounds := by
  rw [Interface.mentions, part.declaresMention_all] at declared
  unfold Interface.scoped
  rw [Vocabulary.declaresOperation_eq held declared]

theorem Signature.scoped_over (held : whole.holds part = true) {families : List FamilySignature}
    {bounds : List InterfaceBound} {signature : Signature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.scoped part families bounds = signature.scoped whole families bounds := by
  rw [Signature.mentions, List.all_append, Bool.and_eq_true] at declared
  unfold Signature.scoped
  rw [Vocabulary.formsAll_eq held declared.1, Interface.scoped_over held declared.2]

theorem Signature.keys_declared {signature : Signature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.interface.keys.all part.declaresOperation = true := by
  rw [Signature.mentions, List.all_append, Bool.and_eq_true, Interface.mentions,
    part.declaresMention_all] at declared
  exact declared.2

theorem PackageSignature.listed_declared {signature : PackageSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.listed.all part.declaresOperation = true := by
  rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Interface.mentions,
    part.declaresMention_all, part.declaresMention_all, List.all_map] at declared
  obtain ⟨⟨⟨_, provides⟩, uses⟩, holds⟩ := declared
  rw [PackageSignature.listed, List.all_append, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true, List.all_map]
  exact ⟨⟨uses, provides⟩, List.all_eq_true.mpr fun kind member =>
    (part.declaresMention_mention (.ofKind kind .query)).symm.trans
      (List.all_eq_true.mp holds kind member)⟩

theorem PackageSignature.provides_declared {signature : PackageSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.provides.all part.declaresOperation = true := by
  rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, part.declaresMention_all] at declared
  exact declared.1.1.2

theorem PackageSignature.written_over (held : whole.holds part = true)
    {families : List FamilySignature} {bounds : List InterfaceBound}
    {signature : PackageSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.written part families bounds = signature.written whole families bounds := by
  rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at declared
  unfold PackageSignature.written
  rw [Vocabulary.formsAll_eq held declared.1.1.1, Interface.scoped_over held declared.1.2]

theorem PackageSignature.scoped_over (held : whole.holds part = true)
    {families : List FamilySignature} {bounds : List InterfaceBound}
    {signature : PackageSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.scoped part families bounds = signature.scoped whole families bounds := by
  have provides := provides_declared declared
  rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at declared
  obtain ⟨⟨⟨types, _⟩, uses⟩, holds⟩ := declared
  rw [List.all_map] at holds
  unfold PackageSignature.scoped
  rw [Vocabulary.formsAll_eq held types, Interface.scoped_over held uses,
    Vocabulary.declaresOperation_eq held provides,
    Check.all_congr fun kind member => congrArg Option.isSome
      (Vocabulary.kind?_eq held (List.all_eq_true.mp holds kind member))]

end

section

variable {part : Vocabulary}

theorem Header.rules_over {header : Header} (held : header.vocabulary.holds part = true)
    (declared : header.mentions.all part.declaresMention = true) :
    ({ header with vocabulary := part } : Header).rules = header.rules := by
  rw [Header.mentions, List.all_append, Bool.and_eq_true, List.all_flatMap, List.all_flatMap,
    List.all_eq_true, List.all_eq_true] at declared
  unfold Header.rules
  dsimp only
  rw [Check.all_congr fun signature member =>
      Signature.scoped_over held (declared.1 signature member),
    Check.all_congr fun signature member =>
      PackageSignature.scoped_over held (declared.2 signature member),
    Vocabulary.refusal_over held (List.all_flatMap.trans (List.all_eq_true.mpr
      fun signature member => Signature.keys_declared (declared.1 signature member))),
    Vocabulary.refusal_over held (List.all_flatMap.trans (List.all_eq_true.mpr
      fun signature member => PackageSignature.listed_declared (declared.2 signature member)))]

theorem Header.provides_declared {header : Header}
    (declared : header.mentions.all part.declaresMention = true) :
    ∀ signature ∈ header.packages, signature.provides.all part.declaresOperation = true := by
  rw [Header.mentions, List.all_append, Bool.and_eq_true, List.all_flatMap, List.all_flatMap,
    List.all_eq_true, List.all_eq_true] at declared
  exact fun signature member => PackageSignature.provides_declared (declared.2 signature member)

/-- **What the check asks of the vocabulary in a header**: a definition that passes its check passes
it with a vocabulary that its own holds exactly where that vocabulary passes the check of
vocabularies and declares what the definition mentions. -/
theorem Def.check_iff {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ())
    (held : definition.vocabulary.holds part = true) :
    ({ definition with vocabulary := part } : Def).check statement = .ok () ↔
      part.check = .ok () ∧ definition.mentions.all part.declaresMention = true := by
  constructor
  · intro passes
    obtain ⟨_, well, _⟩ := Check.of_bind passes
    exact ⟨well, Def.mentions_declared passes⟩
  · rintro ⟨well, declared⟩
    obtain ⟨_, _, checked⟩ := Check.of_bind checked
    rw [Def.mentions, List.all_append, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true] at declared
    obtain ⟨⟨header, signature⟩, body⟩ := declared
    have performs := signature
    rw [Signature.mentions, List.all_append, Bool.and_eq_true, Interface.mentions,
      part.declaresMention_all] at performs
    have rules : ({ definition with vocabulary := part } : Def).toHeader.rules =
        definition.toHeader.rules := Header.rules_over held header
    have typed := Place.checkBody_over (place := definition.place statement) held
      (Header.provides_declared header) performs.2 (indices := 0)
      (context := definition.signature.parameters.reverse) definition.body body
    unfold Def.check
    rw [well, rules]
    dsimp only
    rw [Signature.scoped_over held signature,
      Vocabulary.refusal_over held (Signature.keys_declared signature),
      show ({ definition with vocabulary := part } :
        Def).place statement = (definition.place statement).over part from rfl, typed]
    exact checked

/-- What the bodies of a list mention is what each of them mentions. -/
theorem Body.mentions_of_all {declared : Mention → Bool} : {bodies : List Body} →
    (Body.mentionsAll bodies).all declared = true →
      ∀ body ∈ bodies, body.mentions.all declared = true
  | [], _ => fun _ none => nomatch none
  | _ :: _, all => by
    rw [Body.mentionsAll, List.all_append, Bool.and_eq_true] at all
    exact List.forall_mem_cons.mpr ⟨all.1, Body.mentions_of_all all.2⟩

/-- **What the check asks of the vocabulary in a header**, of a package. -/
theorem Package.check_iff {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ())
    (held : package.vocabulary.holds part = true) :
    ({ package with vocabulary := part } : Package).check statement = .ok () ↔
      part.check = .ok () ∧ package.mentions.all part.declaresMention = true := by
  constructor
  · intro passes
    obtain ⟨_, well, _⟩ := Check.of_bind passes
    exact ⟨well, Package.mentions_declared passes⟩
  · rintro ⟨well, declared⟩
    obtain ⟨_, _, checked⟩ := Check.of_bind checked
    rw [Package.mentions, List.all_append, List.all_append, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at declared
    obtain ⟨⟨⟨header, signature⟩, bodies⟩, values⟩ := declared
    have provides : ∀ entry ∈ package.operations, part.declaresOperation entry.1 = true :=
      fun entry member => List.all_eq_true.mp (PackageSignature.provides_declared signature) _
        (List.mem_map_of_mem member)
    have performs := signature
    rw [PackageSignature.mentions, List.all_append, List.all_append, List.all_append,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Interface.mentions,
      part.declaresMention_all, part.declaresMention_all] at performs
    obtain ⟨⟨_, performs⟩, kinds⟩ := performs
    rw [List.all_map, List.all_eq_true] at kinds
    have rules : ({ package with vocabulary := part } : Package).toHeader.rules =
        package.toHeader.rules := Header.rules_over held header
    have written : ({ package with vocabulary := part } : Package).signature.written part
        package.families package.interfaces = package.signature.written package.vocabulary
          package.families package.interfaces := PackageSignature.written_over held signature
    have entries : ∀ entry ∈ package.holds,
        ({ package with vocabulary := part } : Package).heldScoped entry =
          package.heldScoped entry := by
      intro entry member
      unfold Package.heldScoped
      dsimp only
      rw [Vocabulary.kind?_eq held (kinds entry.1 (List.mem_map_of_mem member))]
      split
      · rfl
      · rw [Vocabulary.forms_eq held (Ty.mentions_of_all values _ (List.mem_map_of_mem member))]
    have holding : ({ package with vocabulary := part } : Package).heldRules =
        package.heldRules := by
      unfold Package.heldRules
      dsimp only
      rw [List.map_congr_left entries, Check.all_congr fun entry member =>
        Vocabulary.takesNone_eq held (provides entry member)]
    have operations : ∀ entry ∈ package.operations,
        ({ package with vocabulary := part } : Package).checkOperation statement entry =
          package.checkOperation statement entry := by
      intro entry member
      unfold Package.checkOperation
      dsimp only
      rw [Vocabulary.operationInScope?_eq held (provides entry member)]
      split
      · rfl
      next declaration _ =>
        have typed := Place.checkBody_over (place := package.place declaration statement) held
          (Header.provides_declared header) performs (indices := 0)
          (context := (package.parameters ++ package.state ::
            (package.shape declaration).arguments).reverse) entry.2
          (Body.mentions_of_all bodies _ (List.mem_map_of_mem member))
        rw [show ({ package with vocabulary := part } : Package).place declaration statement =
          (package.place declaration statement).over part from rfl]
        exact congrArg (· >>= _) typed
    unfold Package.check
    rw [well, rules, holding, Check.forM_congr operations]
    dsimp only
    rw [written, Vocabulary.refusal_over (listed := package.uses.keys) held performs]
    exact checked

end

end

end Quod.Datum
