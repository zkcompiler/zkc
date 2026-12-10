module

public import Quod.Datum.Protocol
public import Quod.Datum.Core

/-!
# What the printer relies on

A checked definition has every position in scope, every binder's type equal as data to the
type that its statement gives at the types of its arguments, and every key declared in scope.
Nothing here is about security: the rules that a route's premise needs hold by the type of the
readable definition on the formal side.

The rules, by what is checked:

- A vocabulary: each list in increasing order of keys, and no key of the core declarations;
  the types of each declaration written over the declaration's own static parameters; what a
  kind of oracle message holds, is asked at and answers is data; the read of a kind is a
  function in scope, from the kind's payload and index to its answer as the kind writes
  them, with no domain condition; no function's result is written with a handle. A function is computed in place, with no world: a handle that it
  returned would name a message that nothing sent. A function may return a value of a type
  parameter, which is a handle where the caller's argument held one.
- A definition: every position in scope; every type in scope of the static parameters and of
  the public naturals of its place; each binder's type equal to the type of its statement; a
  function, an operation and a kind in scope (the core's, then the vocabulary's), at static
  arguments of the declared number and arities; an operation in the definition's interface; a
  recast from the type of the value that it names, between two types of one shape
  (`Ty.sameShape`); a call at the slot's signature; no
  call of a function that only a statement may read (`statementOnly`).
- A package: the same of each operation's body, and each provided operation declared.
- A description: the program of each role alone and the decision exist (`project`,
  `decision`), which is the shape of the description (the roles and holders of each block,
  and how many values each block yields) and that a value is used by a role that holds it;
  those rules are the projection's, and are not stated a second time here.
  Beyond them: the same of each action of a step as of a statement of a definition; an
  operation of a step is no operation of an interaction (`Core.isInteraction`), which is
  written as steps; a computation of every role that calls a slot calls one with an empty
  interface, since each role and the decision compute it again and it has to be one value;
  each role's record lists what its steps perform, say and tell; the transcript, the claim
  and the results have the declared types; a call at the called description's signature.

SKELETON: the check of a vocabulary is real; the other three bodies are holes. Owed with
them: the class of a type at each use (a coin of a coin type, a plain message of data), and
the law that the meaning of checked code is not ended by the interpreter's own refusals.
-/

namespace Quod.Datum

@[expose] public section

/-- Why a datum is refused. -/
inductive CheckError where
  | scope (what : String)
  | type (what : String)
  | undeclared (key : Key)
  | order (what : String)
  /-- A role may not do this here. -/
  | role (what : String)
  /-- A key of the core declarations is declared again. -/
  | core (key : Key)
  deriving DecidableEq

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

/-- The rules of a vocabulary whatever its keys: each list in increasing order of keys, each
declaration's types written over its own static parameters, no function's result written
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
        (·.wellScoped declaration.statics.naturals
          (declaration.statics.families.map (·.arity)) 0), .scope "function"),
   (vocabulary.functions.all fun declaration => declaration.result.isData fun _ => true,
     .type "function"),
   (vocabulary.operations.all fun declaration =>
      (declaration.reply :: declaration.parameters).all
        (·.wellScoped declaration.statics.naturals (declaration.statics.types.map fun _ => 0) 0),
     .scope "operation"),
   (vocabulary.operations.all fun declaration => declaration.reply.isData fun position =>
      (declaration.statics.types[position]?.map (·.isData)).getD false, .type "operation"),
   (vocabulary.kinds.all fun kind =>
      [kind.payload, kind.index, kind.answer].all
        (·.wellScoped kind.statics.naturals (kind.statics.types.map fun _ => 0) 0),
     .scope "kind"),
   (vocabulary.kinds.all (·.isData), .type "kind"),
   (vocabulary.kinds.all vocabulary.reads, .type "read")]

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

/-- The rule of the functions of a unit: the result of each is of data at the classes of its
families. The meaning of a unit's function is what an interpretation gives, type by type, and
nothing says that at a type with a handle it returns a handle that it was given; so a unit's
function returns no handle, and one over handles is written as a definition. The core
functions on sequences return an item at any type: their meaning is fixed by the formal side,
and they are under no rule of a unit. -/
def Vocabulary.dataRules (vocabulary : Vocabulary) : List (Bool × CheckError) :=
  [(vocabulary.functions.all fun declaration => declaration.result.isData fun position =>
      (declaration.statics.families[position]?.map (·.bound.isData)).getD false,
     .type "function")]

/-- Whether a vocabulary is one of a unit: well formed, with no function that could return a
handle, and with no key of the core declarations. -/
def Vocabulary.check (vocabulary : Vocabulary) : Except CheckError Unit :=
  firstRefused (vocabulary.formRules ++ (vocabulary.dataRules ++ vocabulary.coreRules))

/-- The read of a kind of a checked vocabulary is a function in scope that reads as the kind
says. -/
theorem Vocabulary.reads_of_check {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    {key : Key} {kind : KindDecl} (found : vocabulary.kind? key = some kind) :
    vocabulary.reads kind = true := by
  have rule := holds_of_firstRefused _ checked (vocabulary.kinds.all vocabulary.reads, .type "read")
    (by simp [Vocabulary.formRules])
  exact List.all_eq_true.mp rule kind (List.mem_of_find?_eq_some found)

/-- A kind of oracle message of a checked vocabulary is of data. -/
theorem Vocabulary.isData_of_check {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    {key : Key} {kind : KindDecl} (found : vocabulary.kind? key = some kind) :
    kind.isData = true := by
  have rule := holds_of_firstRefused _ checked (vocabulary.kinds.all (·.isData), .type "kind")
    (by simp [Vocabulary.formRules])
  exact List.all_eq_true.mp rule kind (List.mem_of_find?_eq_some found)

set_option warn.sorry false in
/-- Whether a definition is one that the printer prints.

HOLE(datum.check.definition): the body. -/
@[no_expose] def Def.check (definition : Def) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a package is one that the printer prints.

HOLE(datum.check.package): the body. -/
@[no_expose] def Package.check (package : Package) : Except CheckError Unit := sorry

set_option warn.sorry false in
/-- Whether a description is one whose programs and decision are checked definitions.

HOLE(datum.check.description): the body. -/
@[no_expose] def Description.check (description : Description) : Except CheckError Unit := sorry

end

end Quod.Datum
