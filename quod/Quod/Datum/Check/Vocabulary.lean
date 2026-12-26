module

public import Quod.Datum.Check.Static

/-!
# What the printer relies on

A checked datum has every position in scope, every binder's type equal as data to the type
that its statement gives at the types of its arguments, and every key declared in scope.
Nothing here is about security: the rules that a route's premise needs hold by the type of the
readable definition on the formal side.

This module holds what every check shares, and the check of a vocabulary: each list in
increasing order of keys, and no key of the core declarations; the types of each declaration
written over the declaration's own static parameters; what a kind of oracle message holds,
is asked at and answers is data; the read of a kind is a function in scope, from the kind's
payload and index to its answer as the kind writes them, with no domain condition; no
function's result is written with a handle. A function is computed in place, with no world:
a handle that it returned would name a message that nothing sent. A function may return a
value of a type parameter, which is a handle where the caller's argument held one.

The check of a definition and of a package is `Quod.Datum.Check.Code`, and the check of a
description `Quod.Description.Check`.
-/

namespace Quod.Datum

@[expose] public section

/-- Whether a check passed. -/
def passed : Except CheckError Unit → Bool
  | .ok _ => true
  | .error _ => false

/-- Whether keys are in increasing order: each is below the next, so none is there twice. -/
def increasing : List Key → Bool
  | first :: second :: rest => decide (first.code < second.code) && increasing (second :: rest)
  | _ => true

/-- The key of an operation that a vocabulary lists; an operation of a kind is not listed: it
is the kind's. -/
def OperationKey.listed? : OperationKey → Option Key
  | .declared key => some key
  | .ofKind _ _ => none

/-- The first refusal among rules that are to hold, in order. A check is its rules as data,
so that a rule of a checked datum is read off the check with no proof about its order. -/
def firstRefused : List (Bool × CheckError) → Except CheckError Unit
  | [] => .ok ()
  | (holds, refusal) :: rest => if holds then firstRefused rest else .error refusal

/-- Every rule of a check that passed holds. -/
theorem holds_of_firstRefused :
    (rules : List (Bool × CheckError)) → firstRefused rules = .ok () →
      ∀ rule ∈ rules, rule.1 = true
  | [], _, _, member => nomatch member
  | (holds, _) :: rest, passed, rule, member => by
    cases holds with
    | false => simp [firstRefused] at passed
    | true =>
      cases member with
      | head => rfl
      | tail _ inside =>
        exact holds_of_firstRefused rest (by simpa [firstRefused] using passed) rule inside

/-- What a rule of a check that passed asks holds, whatever the reason that stands beside it. -/
theorem holds_of_rule {rules : List (Bool × CheckError)} (passed : firstRefused rules = .ok ())
    {holds : Bool} (rule : holds ∈ rules.map (·.1)) : holds = true := by
  obtain ⟨one, member, rfl⟩ := List.mem_map.mp rule
  exact holds_of_firstRefused rules passed one member

/-- Where a call can return. A guarded function can decline. An unguarded one must have
a result type with a value at every checked call. It may rely on the classes of its
static parameters and the values the caller must supply. -/
def FunctionDecl.canReturn (declaration : FunctionDecl) : Bool :=
  declaration.guarded ||
    declaration.result.inhabitedGiven (fun i => declaration.statics.families[i]?.isSome)
      declaration.parameters

/-- The static application must accept exactly the payload and index and return
the answer. Every admitted query needs a value, even in executable code. -/
def FunctionDecl.readsAs (declaration : FunctionDecl) (vocabulary : Vocabulary)
    (kind : KindDecl) : Bool :=
  let place : Place := ⟨vocabulary, kind.statics.naturals, kind.statics.signature.families,
    [], [], [], false, none⟩
  let instantiate := Ty.instantiate kind.readArgs.naturals kind.readArgs.families
  !declaration.guarded && !declaration.statementOnly &&
    (place.staticRules 0 declaration.statics kind.readArgs).all Prod.fst &&
    declaration.parameters.map instantiate == [kind.payload, kind.index] &&
    instantiate declaration.result == kind.answer

/-- The kind names a reader in scope at the indicated static arguments. -/
def Vocabulary.reads (vocabulary : Vocabulary) (kind : KindDecl) : Bool :=
  match vocabulary.functionInScope? kind.read with
  | some declaration => declaration.readsAs vocabulary kind
  | none => false

/-- The rules of a vocabulary whatever its keys: each list in increasing order of keys, each
declaration's types well formed over its own static parameters (in scope, with sizes in
normal form, naming types and kinds that the vocabulary declares), each reply and each answer
of a query with a value by its form (a world answers every node), no function's result written
with a handle, each operation's reply of data at the classes of its type parameters, each
kind of data, and each kind read by a function in scope. The core vocabulary passes them.

A handle is the reply of the send and of the receipt of a kind, which are no declarations of
a vocabulary, and of nothing else: a world that answered a declared operation with a handle
would name a message that nothing sent. -/
def Vocabulary.formRules (vocabulary : Vocabulary) : List (Bool × CheckError) :=
  [(increasing (vocabulary.types.map (·.key)), .order "types"),
   (increasing (vocabulary.functions.map (·.key)), .order "functions"),
   (((vocabulary.operations.mapM fun (declaration : OperationDecl) =>
      declaration.key.listed?).map increasing).getD false,
     .order "operations"),
   (increasing (vocabulary.kinds.map (·.key)), .order "kinds"),
   (vocabulary.functions.all fun declaration =>
      (declaration.result :: declaration.parameters).all
        (vocabulary.forms declaration.statics.naturals declaration.statics.families 0),
     vocabulary.refusal (vocabulary.functions.flatMap (·.mentions)) "function"),
   (vocabulary.functions.all fun declaration => declaration.result.isData fun _ => true,
     .type "function"),
   (vocabulary.operations.all fun declaration =>
      (declaration.reply :: declaration.parameters).all
        (vocabulary.forms declaration.statics.naturals declaration.statics.signature.families 0),
     vocabulary.refusal (vocabulary.operations.flatMap (·.mentions)) "operation"),
   (vocabulary.operations.all fun declaration => declaration.reply.isData fun position =>
      (declaration.statics.types[position]?.map (·.isData)).getD false, .type "operation"),
   (vocabulary.operations.all fun declaration => declaration.reply.inhabited fun position =>
      declaration.statics.types[position]?.isSome, .type "reply"),
   (vocabulary.kinds.all fun kind =>
      [kind.payload, kind.index, kind.answer].all
        (vocabulary.forms kind.statics.naturals kind.statics.signature.families 0),
     vocabulary.refusal (vocabulary.kinds.flatMap fun kind =>
       Ty.mentionsAll [kind.payload, kind.index, kind.answer]) "kind"),
   (vocabulary.kinds.all (·.isData), .type "kind"),
   (vocabulary.kinds.all fun kind => kind.answer.inhabited fun position =>
      kind.statics.types[position]?.isSome, .type "answer"),
   (vocabulary.kinds.all vocabulary.reads,
     vocabulary.refusal (vocabulary.kinds.flatMap (·.mentions)) "read" (.type "read"))]

/-- The rule that a vocabulary declares no key of the core declarations: one rule for each of
its declarations. -/
def Vocabulary.coreRules (vocabulary : Vocabulary) : List (Bool × CheckError) :=
  vocabulary.types.map (fun declaration =>
    ((Core.vocabulary.type? declaration.key).isNone, .core declaration.key)) ++
  vocabulary.functions.map (fun declaration =>
    ((Core.vocabulary.function? declaration.key).isNone, .core declaration.key)) ++
  vocabulary.operations.map (fun declaration =>
    ((Core.vocabulary.operation? declaration.key).isNone,
      .core (declaration.key.listed?.getD ⟨0⟩))) ++
  vocabulary.kinds.map fun kind => ((Core.vocabulary.kind? kind.key).isNone, .core kind.key)

/-- Whether the declarations of a vocabulary are well formed, whatever their keys. -/
def Vocabulary.wellFormed (vocabulary : Vocabulary) : Except CheckError Unit :=
  firstRefused vocabulary.formRules

/-- The rules of the functions of a unit, which the core's functions answer by theorems about
their meanings.

Each function that cannot decline has a result type with a value by its form
(`FunctionDecl.canReturn`). The meaning of a unit's function is what an interpretation gives,
and nothing but the form of its types says that it has a result to give. A core function's
meaning is fixed by the formal side and returns at every typed argument, also where the form of
its result type shows no value: a position below a sum of two bounds has a value because a
position below one of them was given.

The result and every parameter of each function are of data at the classes of its families.
Nothing says that a unit's function treats a handle as a name: it could return a handle that it
was not given, tell two handles apart, or give a name as a number. So a unit's function returns
no handle and takes none, and one over handles is written as a definition. The core functions
on sequences take and return an item at any type: they do not read the item. -/
def Vocabulary.unitRules (vocabulary : Vocabulary) : List (Bool × CheckError) :=
  [(vocabulary.functions.all (·.canReturn), .type "function result"),
   (vocabulary.functions.all fun declaration =>
      Ty.isDataAll (fun position =>
        (declaration.statics.families[position]?.map (·.bound.isData)).getD false)
        (declaration.result :: declaration.parameters),
     .type "function")]

/-- Whether a vocabulary is one of a unit: well formed, with a result for each function that
cannot decline, with no function that could return or read a handle, and with no key of the
core declarations. -/
def Vocabulary.check (vocabulary : Vocabulary) : Except CheckError Unit :=
  firstRefused (vocabulary.formRules ++ (vocabulary.unitRules ++ vocabulary.coreRules))

/-- The read of a kind of a checked vocabulary is a function in scope that reads as the kind
says. -/
theorem Vocabulary.reads_of_check {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    {key : Key} {kind : KindDecl} (found : vocabulary.kind? key = some kind) :
    vocabulary.reads kind = true := by
  have rule := holds_of_rule checked (holds := vocabulary.kinds.all vocabulary.reads)
    (by simp [Vocabulary.formRules])
  exact List.all_eq_true.mp rule kind (List.mem_of_find?_eq_some found)

/-- A kind of oracle message of a checked vocabulary is of data. -/
theorem Vocabulary.isData_of_check {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    {key : Key} {kind : KindDecl} (found : vocabulary.kind? key = some kind) :
    kind.isData = true := by
  have rule := holds_of_firstRefused _ checked (vocabulary.kinds.all (·.isData), .type "kind")
    (by simp [Vocabulary.formRules])
  exact List.all_eq_true.mp rule kind (List.mem_of_find?_eq_some found)

/-- A declared operation of a part that a checked vocabulary holds is the one in scope of the
vocabulary for its key: the vocabulary lists it under its key, and no core declaration has that
key. -/
theorem Vocabulary.operationInScope?_of_check {vocabulary part : Vocabulary}
    (checked : vocabulary.check = .ok ()) (held : vocabulary.holds part = true) {key : Key}
    {declaration : OperationDecl} (member : declaration ∈ part.operations)
    (declared : declaration.key = .declared key) :
    vocabulary.operationInScope? declaration.key = some declaration := by
  have own : vocabulary.operations.find? (·.key = declaration.key) = some declaration := by
    simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
    exact held.1.2 declaration member
  have listed : declaration ∈ vocabulary.operations := List.mem_of_find?_eq_some own
  have core : (Core.vocabulary.operation? declaration.key).isNone = true :=
    holds_of_firstRefused _ checked
      ((Core.vocabulary.operation? declaration.key).isNone,
        .core (declaration.key.listed?.getD ⟨0⟩))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨declaration, listed, rfl⟩)))))
  unfold Vocabulary.operationInScope?
  rw [Option.isNone_iff_eq_none.mp core, Option.none_or, declared]
  rw [declared] at own
  exact own

end

end Quod.Datum
