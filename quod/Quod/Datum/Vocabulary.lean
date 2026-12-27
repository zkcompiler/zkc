module

public import Quod.Datum.Ty.Facts

/-!
# Declarations

A library declares primitive types, primitive functions, operations and kinds of oracle
message by key. A declaration is data. A definition holds the declarations of what it
mentions, so that it is read, checked and given a meaning with nothing beside it.

What a library declares is named by key; what a definition binds is named by position.

SKELETON: the data is real, and so are its canonical bytes and their reader
(`Quod.Codec.Vocabulary`).
-/

namespace Quod.Datum

@[expose] public section

/-- What a type parameter must be. *Data* is a type that holds no handle of an oracle
message: what is said in plain or sent in private, what a format reads and writes, and what
a kind of oracle message holds, is asked at and answers are data. So a handle is opaque: it
enters a run by the send of an oracle message or in a claim, and nothing that is said can
hold one. A *coin* type is data whose values can be drawn uniformly: an operation that is
answered by drawing (a coin, a sample) has such a parameter. The functions on sequences and
tuples are at any type, so a sequence of handles is indexed. A type of any class has a value:
a type with none is no argument, so a reply that is written over type parameters has a value
where the writing says so. -/
inductive TypeClass where
  | any
  | data
  | coin
  deriving DecidableEq

/-- Whether every type of a class is data. -/
def TypeClass.isData : TypeClass → Bool
  | .any => false
  | .data | .coin => true

/-- Whether a written type is of a class: it has a value, data holds no handle, and a coin
type is one. `coin` says which primitive types are coin types, and `parameters` the class of
each family parameter in scope of the writing. A parameter has a value, is data where its
class is data or coin, and a coin type where its class is coin. -/
def TypeClass.admitsWritten (coin : Key → Bool) (parameters : Nat → Option TypeClass)
    (bound : TypeClass) (type : Ty) : Bool :=
  type.inhabited (fun position => (parameters position).isSome) &&
    match bound with
    | .any => true
    | .data => type.isData fun position => ((parameters position).map (·.isData)).getD false
    | .coin => type.isCoin coin fun position => parameters position == some .coin

/-- A family of types among the static parameters of a declaration. -/
structure FamilySignature where
  /-- How many naturals the family takes. -/
  arity : Nat
  /-- What each of its types must be. -/
  bound : TypeClass
  deriving DecidableEq

/-- The static parameters of a declaration: how many naturals, and each family of types. -/
structure StaticSignature where
  naturals : Nat
  families : List FamilySignature
  deriving DecidableEq

/-- The static parameters of an operation or of a kind of oracle message: how many naturals,
and its type parameters. An operation has no family that takes arguments, so a node of a
process is first order: a name, naturals, types and values. A function may have such
families; a function is computed in place and is no node. -/
structure OperationStatics where
  naturals : Nat
  types : List TypeClass
  deriving DecidableEq

/-- The static parameters of an operation as those of a declaration in general: a type
parameter is a family that takes no argument. -/
def OperationStatics.signature (statics : OperationStatics) : StaticSignature :=
  ⟨statics.naturals, statics.types.map fun bound => ⟨0, bound⟩⟩

/-- Static arguments at a use, written in the scope of the use. A family is a written type in
which the family's arguments are the innermost public naturals. -/
structure StaticArgs where
  naturals : List Size
  families : List Ty
  deriving DecidableEq

/-- A primitive type. `coin` says that its values can be drawn uniformly. Its formats by profile
are an interpretation's (`Demonstrandum.Formats`), and so is the number of its values and the
value at each natural below it, from which a coin of the type is reduced from bytes
(`Demonstrandum.Ranks`): a declaration says nothing of either. -/
structure TypeDecl where
  key : Key
  coin : Bool
  deriving DecidableEq

/-- A primitive function. Its parameter and result types are written over its own static
parameters. `guarded` says that it has a domain condition: outside it the run stops. A domain
condition is for what the caller's own code establishes, such as a position that it computed.
A function of data that another party chose has none and returns a case, so the caller
branches and a verifier rejects: nothing that the other side says stops a run.
`statementOnly` says that nothing implements it: it may be used in a relation or in another
definition that only a statement reads, and never in code that runs or in the code part of a
constructed algorithm. -/
structure FunctionDecl where
  key : Key
  statics : StaticSignature
  parameters : List Ty
  result : Ty
  guarded : Bool
  statementOnly : Bool := false
  deriving DecidableEq

/-- The three operations that a kind of oracle message gives. -/
inductive KindOperation where
  /-- The sender gives the payload and gets the handle. -/
  | send
  /-- Another role gets the handle. -/
  | receive
  /-- A check asks at an index. -/
  | query
  deriving DecidableEq

/-- The name of an operation: a declared one, or one of the three of a declared kind. The two
cannot meet, whatever the keys are. -/
inductive OperationKey where
  | declared (key : Key)
  | ofKind (kind : Key) (operation : KindOperation)
  deriving DecidableEq

instance : Coe Key OperationKey := ⟨.declared⟩

/-- An operation. Its parameter and reply types are written over its own static parameters. A
node of a process holds the declaration, its naturals and its types as ground types, and the
types of what it carries and of its reply are computed from them. -/
structure OperationDecl where
  key : OperationKey
  statics : OperationStatics
  parameters : List Ty
  reply : Ty
  deriving DecidableEq

/-- A kind describes the payload, index and answer in its own static scope.
The reader is a total function applied to explicit static arguments in that scope.
Both code and the ideal interaction use this function. The handle retains all the
kind's parameters, including any the reader ignores. -/
structure KindDecl where
  key : Key
  statics : OperationStatics
  payload : Ty
  index : Ty
  answer : Ty
  read : Key
  readArgs : StaticArgs
  deriving DecidableEq

/-- Declarations, each list in increasing order of keys. A key is declared once in a vocabulary. -/
structure Vocabulary where
  types : List TypeDecl
  functions : List FunctionDecl
  operations : List OperationDecl
  kinds : List KindDecl
  deriving DecidableEq

/-- Whether what a kind holds, is asked at and answers are data, at every type parameter of
its classes: each is written with no handle, over type parameters that are data. A message
whose payload held a handle would hide an oracle inside an oracle, and what is behind a
handle would then not be what was committed. -/
def KindDecl.isData (kind : KindDecl) : Bool :=
  let parameters := fun position => (kind.statics.types[position]?.map (·.isData)).getD false
  kind.payload.isData parameters && kind.index.isData parameters &&
    kind.answer.isData parameters

/-- Pass each static parameter unchanged. -/
def OperationStatics.own (statics : OperationStatics) : StaticArgs :=
  ⟨(List.range statics.naturals).map Size.parameter,
   (List.range statics.types.length).map (.parameter · [])⟩

/-- The static arguments of the kind's own operations. -/
def KindDecl.own (kind : KindDecl) : StaticArgs := kind.statics.own

/-- The type of a handle of the kind, written over the kind's static parameters. -/
def KindDecl.handle (kind : KindDecl) : Ty :=
  .handle kind.key kind.own.naturals kind.own.families

/-- The declaration of one of the three operations of a kind. Its static parameters are the
kind's. -/
def KindDecl.operation (kind : KindDecl) : KindOperation → OperationDecl
  | .send => ⟨.ofKind kind.key .send, kind.statics, [kind.payload], kind.handle⟩
  | .receive => ⟨.ofKind kind.key .receive, kind.statics, [], kind.handle⟩
  | .query => ⟨.ofKind kind.key .query, kind.statics, [kind.handle, kind.index], kind.answer⟩

/-- The declaration of a primitive type of the vocabulary. -/
def Vocabulary.type? (vocabulary : Vocabulary) (key : Key) : Option TypeDecl :=
  vocabulary.types.find? (·.key = key)

/-- Whether a primitive type of the vocabulary is a coin type: what its declaration says. -/
def Vocabulary.coinType (vocabulary : Vocabulary) (key : Key) : Bool :=
  match vocabulary.type? key with
  | some declaration => declaration.coin
  | none => false

/-- The declaration of a kind of oracle message of the vocabulary. -/
def Vocabulary.kind? (vocabulary : Vocabulary) (key : Key) : Option KindDecl :=
  vocabulary.kinds.find? (·.key = key)

mutual

/-- Whether a written type names what the vocabulary declares: each primitive type is one of
its types, and each handle is of one of its kinds, at as many naturals and types as the kind
has, each type of the class that the kind asks. `classes` gives the class of each family
parameter in scope of the writing. -/
def Vocabulary.declares (vocabulary : Vocabulary) (classes : Nat → Option TypeClass) :
    Ty → Bool
  | .bool | .nat | .bytes | .bounded _ | .parameter _ _ => true
  | .primitive key => (vocabulary.type? key).isSome
  | .sequence item _ => vocabulary.declares classes item
  | .tuple items | .variant items => vocabulary.declaresAll classes items
  | .handle kind naturals types =>
    match vocabulary.kind? kind with
    | some declaration =>
      naturals.length == declaration.statics.naturals &&
        types.length == declaration.statics.types.length &&
        (declaration.statics.types.zip types).all (fun entry =>
          entry.1.admitsWritten vocabulary.coinType classes entry.2) &&
        vocabulary.declaresAll classes types
    | none => false
termination_by structural type => type

/-- Whether every type of a list names what the vocabulary declares. -/
def Vocabulary.declaresAll (vocabulary : Vocabulary) (classes : Nat → Option TypeClass) :
    List Ty → Bool
  | [] => true
  | type :: rest => vocabulary.declares classes type && vocabulary.declaresAll classes rest
termination_by structural types => types

end

/-- Whether a written type is well formed in a vocabulary, at `naturals` natural parameters,
families of the signatures `families` and `indices` public naturals: its positions are in
scope, its sizes are in normal form, and it names what the vocabulary declares. -/
def Vocabulary.forms (vocabulary : Vocabulary) (naturals : Nat) (families : List FamilySignature)
    (indices : Nat) (type : Ty) : Bool :=
  type.wellScoped naturals (families.map (·.arity)) indices && type.normal &&
    vocabulary.declares (fun position => families[position]?.map (·.bound)) type

/-- The declaration of an operation of the vocabulary. -/
def Vocabulary.operation? (vocabulary : Vocabulary) : OperationKey → Option OperationDecl
  | .declared key => vocabulary.operations.find? (·.key = .declared key)
  | .ofKind kind operation => (vocabulary.kind? kind).map (·.operation operation)

/-- The declaration of a function of the vocabulary. -/
def Vocabulary.function? (vocabulary : Vocabulary) (key : Key) : Option FunctionDecl :=
  vocabulary.functions.find? (·.key = key)

/-! ## One vocabulary holds another

The code of a scheme mentions declarations of several units, and each of its definitions
holds the declarations that it mentions. A statement about the code is made at one
vocabulary. What a unit gives (a meaning of its functions, a world of its operations, a
lemma) and what a definition means are stated once, at every vocabulary that holds the
unit's or the definition's own: that is one fact, and it is computed. Nothing joins two
vocabularies into a third: the one vocabulary of a statement is data, as every vocabulary
is, and this fact is checked of it. -/

/-- Whether `whole` holds the declarations of `part`: each declaration of `part` is the
declaration of its key in `whole`. It is false where `whole` declares a key of `part`
otherwise, or not at all. -/
def Vocabulary.holds (whole part : Vocabulary) : Bool :=
  part.types.all (fun declaration => whole.type? declaration.key == some declaration) &&
    part.functions.all (fun declaration =>
      whole.function? declaration.key == some declaration) &&
    part.operations.all (fun declaration =>
      whole.operations.find? (·.key = declaration.key) == some declaration) &&
    part.kinds.all (fun declaration => whole.kind? declaration.key == some declaration)

/-- A declaration that is found in a list by its key is in the list, under that key. -/
theorem find?_key {α κ : Type} [DecidableEq κ] (key : α → κ) (items : List α) (wanted : κ)
    (item : α) (found : items.find? (key · = wanted) = some item) :
    item ∈ items ∧ key item = wanted :=
  ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- A primitive type of the part is the same primitive type of the whole. -/
theorem Vocabulary.type?_of_holds {whole part : Vocabulary} (held : whole.holds part = true)
    {key : Key} {declaration : TypeDecl} (found : part.type? key = some declaration) :
    whole.type? key = some declaration := by
  obtain ⟨member, same⟩ := find?_key TypeDecl.key part.types key declaration found
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
  rw [← same]
  exact held.1.1.1 declaration member

/-- A function of the part is the same function of the whole. -/
theorem Vocabulary.function?_of_holds {whole part : Vocabulary}
    (held : whole.holds part = true) {key : Key} {declaration : FunctionDecl}
    (found : part.function? key = some declaration) :
    whole.function? key = some declaration := by
  obtain ⟨member, same⟩ := find?_key FunctionDecl.key part.functions key declaration found
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
  rw [← same]
  exact held.1.1.2 declaration member

/-- A kind that the part declares is the kind of its key in the whole. -/
theorem Vocabulary.kind?_of_holds {whole part : Vocabulary} (held : whole.holds part = true)
    {kind : KindDecl} (inside : kind ∈ part.kinds) : whole.kind? kind.key = some kind := by
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
  exact held.2 kind inside

/-- An operation of the part, declared or of a kind, is the same operation of the whole. -/
theorem Vocabulary.operation?_of_holds {whole part : Vocabulary}
    (held : whole.holds part = true) {key : OperationKey} {declaration : OperationDecl}
    (found : part.operation? key = some declaration) :
    whole.operation? key = some declaration := by
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held
  cases key with
  | declared key =>
    obtain ⟨member, same⟩ :=
      find?_key OperationDecl.key part.operations (.declared key) declaration found
    show whole.operations.find? (·.key = .declared key) = some declaration
    rw [← same]
    exact held.1.2 declaration member
  | ofKind kind operation =>
    simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found ⊢
    obtain ⟨declared, inPart, rfl⟩ := found
    obtain ⟨member, same⟩ := find?_key KindDecl.key part.kinds kind declared inPart
    refine ⟨declared, ?_, rfl⟩
    rw [← same]
    exact held.2 declared member

/-- What a part of the whole holds, the whole holds. -/
theorem Vocabulary.holds_trans {whole middle part : Vocabulary}
    (first : whole.holds middle = true) (second : middle.holds part = true) :
    whole.holds part = true := by
  have types := fun key declaration => Vocabulary.type?_of_holds first (key := key)
    (declaration := declaration)
  have functions := fun key declaration => Vocabulary.function?_of_holds first (key := key)
    (declaration := declaration)
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at first second ⊢
  refine ⟨⟨⟨fun one member => types _ _ (second.1.1.1 one member),
    fun one member => functions _ _ (second.1.1.2 one member)⟩, fun one member => ?_⟩,
    fun one member => ?_⟩
  · obtain ⟨inside, same⟩ := find?_key OperationDecl.key middle.operations one.key one
      (second.1.2 one member)
    exact first.1.2 one inside
  · obtain ⟨inside, same⟩ := find?_key KindDecl.key middle.kinds one.key one
      (second.2 one member)
    exact first.2 one inside

/-- An operation of a vocabulary, declared or of a kind, is declared under the key that
finds it. -/
theorem Vocabulary.operation?_key {vocabulary : Vocabulary} {key : OperationKey}
    {declaration : OperationDecl} (found : vocabulary.operation? key = some declaration) :
    declaration.key = key := by
  cases key with
  | declared key => exact (find?_key OperationDecl.key _ _ _ found).2
  | ofKind kind operation =>
    simp only [Vocabulary.operation?, Option.map_eq_some_iff] at found
    obtain ⟨declared, inVocabulary, rfl⟩ := found
    have keyIs := (find?_key KindDecl.key _ _ _ inVocabulary).2
    cases operation <;> simp only [KindDecl.operation, keyIs]

end

end Quod.Datum
