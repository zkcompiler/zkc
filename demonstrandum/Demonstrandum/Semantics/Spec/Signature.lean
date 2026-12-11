module

public import Demonstrandum.Substrate
public import Demonstrandum.Semantics.Spec.Format
public import Quod.Datum.Check.Vocabulary
public import Quod.Datum.Core
public import Quod.Datum.Def

/-!
# The interpretation of a vocabulary and the one signature

A library unit declares a vocabulary. Its interpretation gives each primitive type of the
vocabulary a carrier and each function a typed meaning, in the order of the vocabulary's own
list: there is a meaning for every declared function and no second copy of a declaration. A
function that is declared without a domain condition has a total meaning. Whether a primitive
type is a coin type is read from the vocabulary.

There is one signature for all code: the operations, and the two exits. An operation is first
order. A node of a process that is an operation holds the operation's declaration, its
naturals, its types as ground types, and a value of each declared parameter, with one
decidable fact: the node is admitted. The declaration is the one in scope of the vocabulary
for its key; the static values are as many as declared, with a coin type where the
declaration asks for one; the reply type has a value. So a key names one declaration in every
node, every node has an answer, the type of a process does not depend on a static parameter
or on a loop index, and what answers an operation reads it by its key.

The signature of an interface is the one signature at the keys of the interface.

The vocabulary of a statement holds declarations of several units of a library. Each unit
gives the meanings of its own functions over one assignment of carriers, and the
meanings of the vocabulary's functions are found among them (`FunctionMeanings.ofUnits`). No function
here joins two vocabularies: a vocabulary is data, and that it holds a unit's declarations is
a fact computed on it (`Vocabulary.holds`). The core functions (the formats, a coin from
bytes, the item of a sequence) mean the same in every model: no interpretation gives them and
none can replace them. Each has a typed meaning here, as a unit's functions have: those of
the formats and of a coin are made from the interpretation's formats of its primitive types
(`Demonstrandum.Semantics.Spec.Format`), and a coin of a primitive type is read only where the
vocabulary declares a coin type. A call finds a typed meaning in one way
(`Interpretation.typed?`), and a key with none is a fault. Where the formats of the primitive
types at a profile read back what they write (`Formats.readsBack`, a hypothesis that an
interpretation does not carry), so does the format of every type of data
(`Demonstrandum.Semantics.Format`).

SKELETON: real. Owed: that the meaning of checked code has no operation outside its interface
(with `eval`); that a kind of data as it is written holds, is asked at and answers data at
every ground instance whose types are of its classes; the class of a function's family, which
is declared and which nothing reads yet (a format is of data, and no check of a use says so:
at a type that holds a handle a format writes nothing for the handle and reads nothing).
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-! ## Static values -/

/-- The values of the static parameters of a declaration at a use: its naturals, and each
family as the ground type at each list of arguments. -/
structure Statics where
  naturals : List Nat
  families : List (List Nat → GroundTy)

/-- The static values of an operation: naturals and types. A type is a family that takes no
argument. -/
def Statics.ofTypes (naturals : List Nat) (types : List GroundTy) : Statics :=
  ⟨naturals, types.map fun type _ => type⟩

/-- The ground type of a type written over the static parameters of a declaration. -/
abbrev Statics.ground (statics : Statics) (type : Ty) : GroundTy :=
  type.eval statics.naturals statics.families []

/-- The values of the declared parameters at static values: a tuple. -/
abbrev Arguments (carrier : Carriers) (statics : Statics) (parameters : List Ty) : Type :=
  ElAll carrier (Ty.evalAll statics.naturals statics.families [] parameters)

/-- The values of a declared result or reply at static values. -/
abbrev Result (carrier : Carriers) (statics : Statics) (result : Ty) : Type :=
  El carrier (statics.ground result)

/-! ## Coin types -/

mutual

/-- Whether the values of a ground type can be drawn uniformly, given which primitive types
can: a Boolean, a natural below a positive bound, a declared coin type, and sequences and
tuples of such. -/
def isCoin (coin : Key → Bool) : GroundTy → Bool
  | .bool => true
  | .bounded bound => decide (0 < bound)
  | .primitive key => coin key
  | .sequence length item =>
    everyPosition length fun position => isCoin coin (item position)
  | .tuple items => isCoinAll coin items
  | .nat | .bytes | .variant _ | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list is a coin type. -/
def isCoinAll (coin : Key → Bool) : List GroundTy → Bool
  | [] => true
  | type :: rest => isCoin coin type && isCoinAll coin rest
termination_by structural types => types

end

mutual

/-- Whether a ground type has the form of a coin type: a coin type but for its bounds, which
may be zero. The form is what a written type has at every natural (`Ty.coinForm`); whether a
bound is positive is a fact of the naturals of a run. -/
def isCoinForm (coin : Key → Bool) : GroundTy → Bool
  | .bool | .bounded _ => true
  | .primitive key => coin key
  | .sequence length item =>
    everyPosition length fun position => isCoinForm coin (item position)
  | .tuple items => isCoinFormAll coin items
  | .nat | .bytes | .variant _ | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list has the form of a coin type. -/
def isCoinFormAll (coin : Key → Bool) : List GroundTy → Bool
  | [] => true
  | type :: rest => isCoinForm coin type && isCoinFormAll coin rest
termination_by structural types => types

end

mutual

/-- Whether a ground type is data: it holds no handle of an oracle message. -/
def isData : GroundTy → Bool
  | .bool | .nat | .bytes | .bounded _ | .primitive _ => true
  | .sequence length item => everyPosition length fun position => isData (item position)
  | .tuple items | .variant items => isDataAll items
  | .handle _ _ _ => false
termination_by structural type => type

/-- Whether every ground type of a list is data. -/
def isDataAll : List GroundTy → Bool
  | [] => true
  | type :: rest => isData type && isDataAll rest
termination_by structural types => types

end

/-- No value of a list holds a handle exactly where none of them does. -/
theorem Val.anyHoldsHandle_eq_false {carrier : Carriers} :
    (values : List (Val carrier)) →
      (Val.anyHoldsHandle values = false ↔ ∀ value ∈ values, value.holdsHandle = false)
  | [] => by simp [Val.anyHoldsHandle]
  | _ :: rest => by simp [Val.anyHoldsHandle, Val.anyHoldsHandle_eq_false rest]

mutual

/-- A value of a type of data holds no handle. -/
theorem holdsHandle_encode (carrier : Carriers) :
    (type : GroundTy) → isData type = true → (value : El carrier type) →
      (encode carrier type value).holdsHandle = false
  | .bool, _, _ => by simp [encode, Val.holdsHandle]
  | .nat, _, _ => by simp [encode, Val.holdsHandle]
  | .bounded _, _, _ => by simp [encode, Val.holdsHandle]
  | .bytes, _, _ => by simp [encode, Val.holdsHandle]
  | .primitive _, _, _ => by simp [encode, Val.holdsHandle]
  | .sequence length item, data, value => by
    have each : ∀ position, isData (item position) = true := by
      rw [isData] at data
      exact everyPosition_eq_true.mp data
    rw [encode, Val.holdsHandle, Val.anyHoldsHandle_eq_false]
    intro found member
    obtain ⟨position, rfl⟩ := by simpa [Array.mem_ofFn] using member
    exact holdsHandle_encode carrier (item position) (each position) (value position)
  | .tuple items, data, value => by
    rw [encode, Val.holdsHandle]
    exact anyHoldsHandle_encodeAll carrier items (by rw [isData] at data; exact data) value
  | .variant cases, data, value => by
    rw [encode, Val.holdsHandle]
    exact holdsHandle_encodeAny carrier cases (by rw [isData] at data; exact data) value
  | .handle _ _ _, data, _ => absurd data (by simp [isData])
termination_by structural type => type

/-- The values of a tuple of types of data hold no handle. -/
theorem anyHoldsHandle_encodeAll (carrier : Carriers) :
    (types : List GroundTy) → isDataAll types = true → (values : ElAll carrier types) →
      Val.anyHoldsHandle (encodeAll carrier types values) = false
  | [], _, _ => by simp [encodeAll, Val.anyHoldsHandle]
  | type :: rest, data, (first, others) => by
    rw [isDataAll, Bool.and_eq_true] at data
    rw [encodeAll, Val.anyHoldsHandle, holdsHandle_encode carrier type data.1 first,
      anyHoldsHandle_encodeAll carrier rest data.2 others]
    rfl
termination_by structural types => types

/-- The payload of a value of a variant of types of data holds no handle. -/
theorem holdsHandle_encodeAny (carrier : Carriers) :
    (types : List GroundTy) → isDataAll types = true → (value : ElAny carrier types) →
      (encodeAny carrier types value).2.holdsHandle = false
  | [], _, value => nomatch value
  | type :: _, data, .inl value => by
    rw [isDataAll, Bool.and_eq_true] at data
    rw [encodeAny]
    exact holdsHandle_encode carrier type data.1 value
  | _ :: rest, data, .inr value => by
    rw [isDataAll, Bool.and_eq_true] at data
    rw [encodeAny]
    exact holdsHandle_encodeAny carrier rest data.2 value
termination_by structural types => types

end

/-! ## Types with a value -/

mutual

/-- Whether a ground type has a value: a natural below zero has none, a variant has one where
a case has, and a sequence or a tuple where each part has. -/
def hasValue : GroundTy → Bool
  | .bool | .nat | .bytes | .primitive _ | .handle _ _ _ => true
  | .bounded bound => decide (0 < bound)
  | .sequence length item =>
    everyPosition length fun position => hasValue (item position)
  | .tuple items => hasValueAll items
  | .variant cases => hasValueAny cases
termination_by structural type => type

/-- Whether every ground type of a list has a value. -/
def hasValueAll : List GroundTy → Bool
  | [] => true
  | type :: rest => hasValue type && hasValueAll rest
termination_by structural types => types

/-- Whether a ground type of a list has a value. -/
def hasValueAny : List GroundTy → Bool
  | [] => false
  | type :: rest => hasValue type || hasValueAny rest
termination_by structural types => types

end

/-! ## How a run ends with no value -/

/-- The three ends of a run that has no value. Code asks for two of them, the exits of the
datum: a rejection, which is the verdict false, and a stop, where a domain condition of the
run failed (a guarded function outside its domain, a subtraction below zero, a recast between
types that are not one type at these naturals, a coin type with no value). The third is the
interpreter's own: a *fault*, where the code or what it was given is not what a check of the
written code and of its instance accepts (a position out of scope, a value of another form, a
key with no declaration, an operation outside the interface, a count of naturals or of values
that is not the declared one). No code asks for a fault, and a fault is what a check is to
exclude at every natural and every typed value: where it is not known that a check can, the
end is a stop. Both are no verdict. -/
inductive Ending where
  | reject
  | stop
  | fault
  deriving DecidableEq

/-- The end that an exit of the datum asks for. -/
def Ending.ofExit : Exit → Ending
  | .reject => .reject
  | .stop => .stop

/-- What is in scope, or a fault. -/
def inScope {α : Type} : Option α → Except Ending α
  | some value => .ok value
  | none => .error .fault

/-- What is in a domain, or a stop. -/
def inDomain {α : Type} : Option α → Except Ending α
  | some value => .ok value
  | none => .error .stop

/-! ## The interpretation of a vocabulary -/

/-- What a function gives: a value; where it has a domain condition, perhaps none. -/
def Outcome : Bool → Type → Type
  | true, α => Option α
  | false, α => α

/-- An outcome as a value that may be none. -/
def Outcome.toOption : {guarded : Bool} → {α : Type} → Outcome guarded α → Option α
  | true, _, outcome => outcome
  | false, _, outcome => some outcome

/-- The typed meaning of a declared function: at static values, from the values of its
parameters to its result. -/
abbrev FunctionMeaning (carrier : Carriers) (declaration : FunctionDecl) : Type :=
  (statics : Statics) → Arguments carrier statics declaration.parameters →
    Outcome declaration.guarded (Result carrier statics declaration.result)

/-- A meaning for each declaration of a list, in order. -/
def FunctionMeanings (carrier : Carriers) : List FunctionDecl → Type
  | [] => Unit
  | declaration :: rest => FunctionMeaning carrier declaration × FunctionMeanings carrier rest

/-- The declaration of a key in a list, with its meaning. -/
def FunctionMeanings.find {carrier : Carriers} :
    (declarations : List FunctionDecl) → FunctionMeanings carrier declarations → Key →
      Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)
  | [], _, _ => none
  | declaration :: rest, (meaning, others), key =>
    if declaration.key = key then some ⟨declaration, meaning⟩
    else FunctionMeanings.find rest others key

/-- What gives the primitives of a vocabulary their meaning. The vocabulary is a checked one:
what the check of a vocabulary decides is decided there and nowhere at a node. -/
structure Interpretation (vocabulary : Vocabulary) where
  /-- The vocabulary is one of a unit. -/
  checked : vocabulary.check = .ok ()
  carrier : Carriers
  /-- Each primitive type has a value. -/
  inhabited : ∀ key, Nonempty (carrier key)
  /-- The meaning of each function of the vocabulary, in the vocabulary's order. -/
  functions : FunctionMeanings carrier vocabulary.functions
  /-- The primitive types as bytes. -/
  formats : Formats carrier

/-- The function of a key: its declaration in the vocabulary, with its meaning. -/
def Interpretation.function? {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) : Option ((declaration : FunctionDecl) × FunctionMeaning I.carrier declaration) :=
  FunctionMeanings.find vocabulary.functions I.functions key

/-! ## The interpretation of a vocabulary from what the units give

The vocabulary of a statement holds declarations of several units. Each unit gives the
meanings of its own functions, over the one assignment of carriers. The meanings of the
vocabulary's functions are found among them, declaration by declaration: nothing joins two
vocabularies, and a declaration has a meaning only from the one unit that declares its key,
as that declaration. -/

/-- What a unit gives its functions: its declarations, and a meaning of each. -/
structure Meanings (carrier : Carriers) where
  declarations : List FunctionDecl
  meanings : FunctionMeanings carrier declarations

/-- The meaning that units give a declaration: that of the one unit that declares its key,
where that unit declares it as this declaration. None where no unit declares the key, where
two do, or where the one declares it otherwise. -/
def Meanings.provide {carrier : Carriers} (units : List (Meanings carrier))
    (declaration : FunctionDecl) : Option (FunctionMeaning carrier declaration) :=
  match units.filterMap fun unit =>
      FunctionMeanings.find unit.declarations unit.meanings declaration.key with
  | [⟨found, meaning⟩] =>
    if same : found = declaration then some (same ▸ meaning) else none
  | _ => none

/-- A meaning for each declaration of a list, from what the units give; none where a
declaration has none. -/
def FunctionMeanings.ofUnits {carrier : Carriers} (units : List (Meanings carrier)) :
    (declarations : List FunctionDecl) → Option (FunctionMeanings carrier declarations)
  | [] => some ()
  | declaration :: rest =>
    match Meanings.provide units declaration, FunctionMeanings.ofUnits units rest with
    | some meaning, some others => some (meaning, others)
    | _, _ => none

/-- What a list of typed meanings finds is what the list of declarations finds. -/
theorem FunctionMeanings.find_declaration {carrier : Carriers} :
    (declarations : List FunctionDecl) → (meanings : FunctionMeanings carrier declarations) →
    (key : Key) →
      (FunctionMeanings.find declarations meanings key).map (·.1) =
        declarations.find? (·.key = key)
  | [], _, _ => rfl
  | declaration :: rest, (_, others), key => by
    by_cases same : declaration.key = key
    · simp [FunctionMeanings.find, same]
    · simp [FunctionMeanings.find, same, FunctionMeanings.find_declaration rest others key]

/-! ## The core functions

The same at every interpretation, and typed as a unit's functions are: those of the formats
and of a coin from the interpretation's formats of the primitive types. -/

/-- The item of a sequence at a position that is a value of the run. -/
def sequenceItem (carrier : Carriers) : FunctionMeaning carrier Core.sequenceItem :=
  fun _ arguments => arguments.1 arguments.2.1

/-- The item of a sequence at a position that is known statically, where the item's type may
depend on the position; none where the position is not below the length. -/
def sequenceGet (carrier : Carriers) : FunctionMeaning carrier Core.sequenceGet :=
  fun statics arguments =>
    if below : (NatExpr.parameter 1).eval statics.naturals [] <
        (NatExpr.parameter 0).eval statics.naturals [] then
      some (arguments.1 ⟨(NatExpr.parameter 1).eval statics.naturals [], below⟩)
    else none

/-- The profile of a use of a format: its one natural, which says which format of each
primitive type is meant. -/
def Statics.profile (statics : Statics) : Nat :=
  (NatExpr.parameter 0).eval statics.naturals []

/-- A value as bytes, in the format of its type at the profile. A handle is written as
nothing. -/
def formatWrite (carrier : Carriers) (formats : Formats carrier) :
    FunctionMeaning carrier Core.formatWrite :=
  fun statics arguments => ⟨(writeValue formats statics.profile _ arguments.1).toArray⟩

/-- The value that a prefix of the bytes is the format of, with the bytes after it: the second
case. The first case where no prefix of the bytes is the format of a value. -/
def formatRead (carrier : Carriers) (formats : Formats carrier) :
    FunctionMeaning carrier Core.formatRead :=
  fun statics arguments =>
    match readValue formats statics.profile _ arguments.1.data.toList with
    | some (value, after) => .inr (.inl (value, ⟨after.toArray⟩, ()))
    | _ => .inl ()

/-- A coin of a coin type from the front of the bytes, given which primitive types are coin
types: the second case. The first case where the bytes are too few or give no value. The
bytes after the coin are not given. -/
def coinDecode (carrier : Carriers) (formats : Formats carrier) (coin : Key → Bool) :
    FunctionMeaning carrier Core.coinDecode :=
  fun _ arguments =>
    match readCoin formats coin _ arguments.1.data.toList with
    | some (value, _) => .inr (.inl value)
    | _ => .inl ()

/-- The core functions, each with a typed meaning: all of them, in the order of the core
vocabulary. -/
abbrev typedCore : List FunctionDecl :=
  [Core.coinDecode, Core.formatRead, Core.formatWrite, Core.sequenceGet, Core.sequenceItem]

/-- Every core function has a typed meaning. -/
theorem typedCore_eq_core : typedCore = Core.vocabulary.functions := rfl

/-- Their meanings, from the formats of the primitive types and which of them are coin
types. -/
def typedCoreMeanings (carrier : Carriers) (formats : Formats carrier) (coin : Key → Bool) :
    FunctionMeanings carrier typedCore :=
  (coinDecode carrier formats coin, formatRead carrier formats, formatWrite carrier formats,
    sequenceGet carrier, sequenceItem carrier, ())

/-- The function of a key with a typed meaning: a core function, or the function of the
vocabulary. A vocabulary declares no key of the core, so the order decides nothing. -/
def Interpretation.typed? {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) : Option ((declaration : FunctionDecl) × FunctionMeaning I.carrier declaration) :=
  (FunctionMeanings.find typedCore (typedCoreMeanings I.carrier I.formats vocabulary.coinType)
    key).or (I.function? key)

/-- A function on universal values, which is how the interpreter calls it. A function with a
typed meaning is that meaning: the arguments are read at the declared types and the result
is written back. A fault where the key has no typed meaning or an argument does not read; a
stop where a guarded function has no value there. -/
def Interpretation.apply {vocabulary : Vocabulary} (I : Interpretation vocabulary) (key : Key)
    (statics : Statics) (arguments : List (Val I.carrier)) : Except Ending (Val I.carrier) :=
  match I.typed? key with
  | some ⟨_, meaning⟩ =>
    (inScope (decodeAll I.carrier _ arguments)).bind fun typed =>
      (inDomain (meaning statics typed).toOption).map (encode I.carrier _)
  | none => .error .fault

/-- On arguments that were written from typed values, a function is its typed meaning: the
reading goes away. This is the one fact that an equation between the interpreter and a
readable definition needs of a primitive. -/
theorem Interpretation.apply_encodeAll {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) (declaration : FunctionDecl) (meaning : FunctionMeaning I.carrier declaration)
    (found : I.typed? key = some ⟨declaration, meaning⟩) (statics : Statics)
    (arguments : Arguments I.carrier statics declaration.parameters) :
    I.apply key statics (encodeAll I.carrier _ arguments) =
      (inDomain (meaning statics arguments).toOption).map (encode I.carrier _) := by
  unfold Interpretation.apply
  simp only [found]
  rw [decodeAll_encodeAll]
  rfl

mutual

/-- A ground type that has a value has one at every interpretation. -/
theorem nonempty_of_hasValue {vocabulary : Vocabulary} (I : Interpretation vocabulary) :
    (type : GroundTy) → hasValue type = true → Nonempty (El I.carrier type)
  | .bool, _ => ⟨true⟩
  | .nat, _ => ⟨(0 : Nat)⟩
  | .bytes, _ => ⟨ByteArray.empty⟩
  | .primitive key, _ => I.inhabited key
  | .handle _ _ _, _ => ⟨⟨0⟩⟩
  | .bounded bound, positive =>
    ⟨(⟨0, of_decide_eq_true (by simpa [hasValue] using positive)⟩ : Fin bound)⟩
  | .sequence length item, all =>
    Classical.nonempty_pi.mpr fun position =>
      nonempty_of_hasValue I (item position)
        (everyPosition_eq_true.mp (by simpa [hasValue] using all) position)
  | .tuple items, all => nonempty_of_hasValueAll I items (by simpa [hasValue] using all)
  | .variant cases, any => nonempty_of_hasValueAny I cases (by simpa [hasValue] using any)
termination_by structural type => type

theorem nonempty_of_hasValueAll {vocabulary : Vocabulary} (I : Interpretation vocabulary) :
    (types : List GroundTy) → hasValueAll types = true → Nonempty (ElAll I.carrier types)
  | [], _ => ⟨()⟩
  | type :: rest, all =>
    have both := Bool.and_eq_true_iff.mp (by simpa [hasValueAll] using all)
    let ⟨first⟩ := nonempty_of_hasValue I type both.1
    let ⟨others⟩ := nonempty_of_hasValueAll I rest both.2
    ⟨(first, others)⟩
termination_by structural types => types

theorem nonempty_of_hasValueAny {vocabulary : Vocabulary} (I : Interpretation vocabulary) :
    (types : List GroundTy) → hasValueAny types = true → Nonempty (ElAny I.carrier types)
  | [], any => absurd any (by simp [hasValueAny])
  | type :: rest, any =>
    match Bool.or_eq_true_iff.mp (by simpa [hasValueAny] using any) with
    | .inl first => let ⟨value⟩ := nonempty_of_hasValue I type first; ⟨.inl value⟩
    | .inr other => let ⟨value⟩ := nonempty_of_hasValueAny I rest other; ⟨.inr value⟩
termination_by structural types => types

end

/-! ## The one signature -/

/-- Whether a ground type is of a class. -/
def ofClass (coin : Key → Bool) : TypeClass → GroundTy → Bool
  | .any, _ => true
  | .data, type => isData type
  | .coin, type => isCoin coin type

/-- Whether ground types are admitted as the type parameters of an operation: as many as
declared, each of the class that is asked for. -/
def admitsTypes (coin : Key → Bool) : List TypeClass → List GroundTy → Bool
  | [], [] => true
  | bound :: bounds, type :: types => ofClass coin bound type && admitsTypes coin bounds types
  | _, _ => false

/-- Whether ground types have the form of the type parameters of an operation: as many as
declared, each of the class that is asked for but for the bounds of a coin type. -/
def admitsTypesForm (coin : Key → Bool) : List TypeClass → List GroundTy → Bool
  | [], [] => true
  | .coin :: bounds, type :: types => isCoinForm coin type && admitsTypesForm coin bounds types
  | bound :: bounds, type :: types => ofClass coin bound type && admitsTypesForm coin bounds types
  | _, _ => false

/-- Whether a declaration at static values has the form of a node over a vocabulary: the
declaration is the one in scope for its key, the naturals are as many as declared, and the
types are of their classes but for the bounds of a coin type. These are facts of the written
code and its instance. That a coin type's bounds are positive and that the reply type has a
value are facts of the naturals of a run as well. -/
def admitsForm (vocabulary : Vocabulary) (declaration : OperationDecl) (naturals : List Nat)
    (types : List GroundTy) : Bool :=
  vocabulary.operationInScope? declaration.key == some declaration &&
    naturals.length == declaration.statics.naturals &&
    admitsTypesForm vocabulary.coinType declaration.statics.types types

/-- Whether a declaration at static values is a node over a vocabulary: the declaration is
the one in scope for its key, the naturals are as many as declared, the types are admitted,
and the reply type has a value. What answers an operation has no way to fail, so a
declaration at static values where its reply has no value is no operation. That what a kind
holds is data is no fact of a node: the check of the vocabulary decides it, and an
interpretation is of a checked vocabulary. -/
def admits (vocabulary : Vocabulary) (declaration : OperationDecl) (naturals : List Nat)
    (types : List GroundTy) : Bool :=
  vocabulary.operationInScope? declaration.key == some declaration &&
    naturals.length == declaration.statics.naturals &&
    admitsTypes vocabulary.coinType declaration.statics.types types &&
    hasValue ((Statics.ofTypes naturals types).ground declaration.reply)

variable {vocabulary : Vocabulary}

/-- A kind of oracle message of an interpretation's vocabulary is of data: the vocabulary is
a checked one. -/
theorem Interpretation.kind_isData (I : Interpretation vocabulary) {key : Key} {kind : KindDecl}
    (found : vocabulary.kind? key = some kind) : kind.isData = true :=
  Vocabulary.isData_of_check I.checked found

/-- An operation: a node of a process. -/
structure Operation (I : Interpretation vocabulary) where
  declaration : OperationDecl
  naturals : List Nat
  types : List GroundTy
  admitted : admits vocabulary declaration naturals types = true
  arguments : Arguments I.carrier (Statics.ofTypes naturals types) declaration.parameters

/-- The static values of an operation. -/
abbrev Operation.statics {I : Interpretation vocabulary} (operation : Operation I) : Statics :=
  Statics.ofTypes operation.naturals operation.types

/-- The ground type of the reply of an operation. -/
abbrev Operation.reply {I : Interpretation vocabulary} (operation : Operation I) : GroundTy :=
  operation.statics.ground operation.declaration.reply

/-- The reply type of an operation has a value. -/
theorem Operation.hasReply {I : Interpretation vocabulary} (operation : Operation I) :
    hasValue operation.reply = true :=
  (Bool.and_eq_true_iff.mp operation.admitted).2

/-- The node of a key at static values and universal values, which is how the interpreter
builds one. A fault where the key is not in scope, the static values have not the form of a
node, or a value does not read at its declared type; a stop where the form is a node's and
a coin type's bound is zero or the reply type has no value at these naturals. -/
def Operation.ofValues (I : Interpretation vocabulary) (key : OperationKey)
    (naturals : List Nat) (types : List GroundTy) (values : List (Val I.carrier)) :
    Except Ending (Operation I) :=
  match vocabulary.operationInScope? key with
  | none => .error .fault
  | some declaration =>
    if admitted : admits vocabulary declaration naturals types = true then
      match decodeAll I.carrier _ values with
      | some arguments => .ok ⟨declaration, naturals, types, admitted, arguments⟩
      | none => .error .fault
    else if admitsForm vocabulary declaration naturals types then .error .stop
    else .error .fault

/-- The operations, each with the type of its reply. -/
def operations (I : Interpretation vocabulary) : OracleSpec (Operation I) :=
  fun operation => El I.carrier operation.reply

/-- The ends of a run as operations. None has a reply: a run ends there, and the code after
it needs no value from it, whatever its type. -/
def control : OracleSpec Ending := fun _ => Empty

/-- The one signature. -/
abbrev signature (I : Interpretation vocabulary) := operations I + control

/-- A process: a term of the free monad on the one signature. -/
abbrev Process (I : Interpretation vocabulary) := OracleComp (signature I)

/-- An operation, performed. -/
def perform {I : Interpretation vocabulary} (operation : Operation I) :
    Process I (El I.carrier operation.reply) :=
  liftM ((signature I).query (.inl operation))

/-- An end with no value: the run ends here, at any type. -/
def exit {I : Interpretation vocabulary} (which : Ending) {α : Type} : Process I α :=
  (liftM ((signature I).query (.inr which)) : Process I Empty) >>= fun impossible =>
    nomatch impossible

/-- At an exit a process ends, whatever follows. Nothing is to be said of what follows: no
value of the empty type reaches it. -/
@[simp] theorem exit_bind {I : Interpretation vocabulary} (which : Ending) {α β : Type}
    (rest : α → Process I β) : (exit which : Process I α) >>= rest = exit which := by
  simp only [exit, bind_assoc]
  exact congrArg _ (funext fun impossible => nomatch impossible)

/-- The exit at which a process stands: the one that is its first node, if an exit is. -/
def exitAt {I : Interpretation vocabulary} {α : Type} (process : Process I α) : Option Ending :=
  OracleComp.construct (C := fun _ => Option Ending) (fun _ => none)
    (fun node _ _ =>
      match node with
      | .inl _ => none
      | .inr which => some which) process

/-- A process that stands at an exit is that exit: what its node says would follow is of no
value of the empty type. -/
theorem eq_exit_of_exitAt {I : Interpretation vocabulary} {α : Type} {process : Process I α}
    {which : Ending} (stands : exitAt process = some which) : process = exit which := by
  induction process using OracleComp.inductionOn with
  | pure value => simp [exitAt] at stands
  | query_bind node rest _ =>
    cases node with
    | inl operation => simp [exitAt] at stands
    | inr found =>
      simp only [exitAt, OracleComp.construct_query_bind, Option.some.injEq] at stands
      subst stands
      exact congrArg _ (funext fun impossible => nomatch (impossible : Empty))

/-! ## The signature of an interface -/

/-- Whether an operation is of an interface. An interface is keys, as it crosses from the
frontend; the declaration of a key is the vocabulary's. -/
def within {I : Interpretation vocabulary} (interface : List OperationKey)
    (operation : Operation I) : Bool :=
  interface.contains operation.declaration.key

/-- The operations that `allowed` holds of. -/
def restrict (I : Interpretation vocabulary) (allowed : Operation I → Bool) :
    OracleSpec { operation : Operation I // allowed operation = true } :=
  fun operation => operations I operation.val

/-- The signature of an interface: its operations, and the exits. -/
abbrev precise (I : Interpretation vocabulary) (interface : List OperationKey) :=
  restrict I (within interface) + control

/-- A process over an interface. -/
abbrev ProcessOver (I : Interpretation vocabulary) (interface : List OperationKey) :=
  OracleComp (precise I interface)

/-- The handler that keeps a process to the operations that `allowed` holds of: any other
operation is a fault, since which operations code performs is read off the code. -/
def confineTo (I : Interpretation vocabulary) (allowed : Operation I → Bool) :
    QueryImpl (signature I) (OracleComp (restrict I allowed + control)) :=
  ⟨fun
    | .inl operation =>
      if inside : allowed operation = true then
        liftM ((restrict I allowed + control).query (.inl ⟨operation, inside⟩))
      else
        (liftM ((restrict I allowed + control).query (.inr Ending.fault)) :
          OracleComp (restrict I allowed + control) Empty) >>= fun impossible => nomatch impossible
    | .inr exit => liftM ((restrict I allowed + control).query (.inr exit))⟩

/-- A process kept to an interface. The meaning of checked code at its own interface has no
operation outside it, and is kept as it is. -/
def confine (I : Interpretation vocabulary) (interface : List OperationKey) {α : Type}
    (process : Process I α) : ProcessOver I interface α :=
  simulateQ (confineTo I (within interface)) process

end

end Demonstrandum
