module

public import Demonstrandum.Semantics.Spec.Signature

/-!
# The read of a kind of oracle message

A kind of oracle message says what is sent, what a query asks and what it answers, and names
the function by which an answer is read from what was sent. Here that function is the kind's
typed read at an interpretation: from a payload and a position to an answer, with no option
and no default.

The vocabulary check finds the reader by key and requires an unguarded function from the
declared payload and index to the answer. The function's written types must agree
after applying the static arguments in the declaration. The read is total at an admitted query.

The message table and the theory's ideal interaction (`idealInteraction`)
use this same read. A call on the payload and position at the corresponding written
arguments computes that answer (`Interpretation.apply_written_reader`).

A label is a kind with the naturals and the types that a message is at. It decides the types
of a payload, a position and an answer by looking up the kind. A query also carries the
proof that the operation was admitted. This keeps admission out of the computation of types.

A caller can supply the arguments under its own binders. Allowing a reader with a
different static signature would also require a map from the kind's arguments to the
reader's arguments and a proof about the instantiated types.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary}

/-! ## Labels -/

/-- The label of an oracle message: its kind, and the naturals and the types that it is at.
A label decides the types of a payload, a position and an answer. -/
structure OracleLabel where
  kind : Key
  naturals : List Nat
  types : List GroundTy
  deriving DecidableEq

/-- The static values of a label. -/
abbrev OracleLabel.statics (label : OracleLabel) : Statics :=
  Statics.ofTypes label.naturals label.types

/-- A label can be queried precisely when it names a kind and its query is admitted.
In particular the answer type then has a value. -/
def OracleLabel.admitted (vocabulary : Vocabulary) (label : OracleLabel) : Bool :=
  (vocabulary.kind? label.kind).any fun kind =>
    admits vocabulary (kind.operation .query) label.naturals label.types

/-- A type of a kind at static values, where there is a kind; another type where there is
none. -/
def typeAt (kind? : Option KindDecl) (statics : Statics) (which : KindDecl → Ty)
    (otherwise : GroundTy) : GroundTy :=
  match kind? with
  | some kind => statics.ground (which kind)
  | none => otherwise

/-- The ground type of a payload of a message with a label. -/
def OracleLabel.payload (vocabulary : Vocabulary) (label : OracleLabel) : GroundTy :=
  typeAt (vocabulary.kind? label.kind) label.statics (·.payload) (.variant [])

/-- The ground type of a position of a message with a label: the index of its kind at the
label's static values. An unknown kind has no position. -/
def OracleLabel.index (vocabulary : Vocabulary) (label : OracleLabel) : GroundTy :=
  typeAt (vocabulary.kind? label.kind) label.statics (·.index) (.variant [])

/-- The ground type of an answer of a message with a label. -/
def OracleLabel.answer (vocabulary : Vocabulary) (label : OracleLabel) : GroundTy :=
  typeAt (vocabulary.kind? label.kind) label.statics (·.answer) (.tuple [])

/-- The payloads of a message with a label. -/
abbrev PayloadOf (I : Interpretation vocabulary) (label : OracleLabel) : Type :=
  El I.carrier (label.payload vocabulary)

/-- The positions of a message with a label. -/
abbrev PositionOf (I : Interpretation vocabulary) (label : OracleLabel) : Type :=
  El I.carrier (label.index vocabulary)

/-- The answers of a message with a label. -/
abbrev AnswerOf (I : Interpretation vocabulary) (label : OracleLabel) : Type :=
  El I.carrier (label.answer vocabulary)

/-- The positions that can actually be queried. The label alone determines the type of
the index. Admission is evidence on a use, so reducing the type never checks a whole
sequence of ground types. -/
abbrev QueryPosition (I : Interpretation vocabulary) (label : OracleLabel) : Type :=
  { _index : PositionOf I label // label.admitted vocabulary = true }

/-- A typed request shared by the store and the decision of an interaction. -/
abbrev OracleQuery (I : Interpretation vocabulary) : Type :=
  (label : OracleLabel) × Nat × QueryPosition I label

/-- Recover the kind of a message operation from the node's occurrence in the vocabulary. -/
theorem Operation.declared_kind {I : Interpretation vocabulary} (operation : Operation I)
    {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) :
    ∃ kind, vocabulary.kind? key = some kind ∧ operation.declaration = kind.operation action := by
  have found := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp operation.admitted).1).1).1
  rw [beq_iff_eq, ofKind, Vocabulary.operationInScope?] at found
  have core : Core.vocabulary.operation? (.ofKind key action) = none := rfl
  rw [core, Option.none_or, Vocabulary.operation?, Option.map_eq_some_iff] at found
  obtain ⟨kind, here, same⟩ := found
  exact ⟨kind, here, same.symm⟩

/-- The label at a message operation. -/
abbrev Operation.label {I : Interpretation vocabulary} (operation : Operation I)
    (key : Key) : OracleLabel :=
  ⟨key, operation.naturals, operation.types⟩

/-- Reuse the admission of the node itself. -/
theorem Operation.admitted_query {I : Interpretation vocabulary} (operation : Operation I)
    {key : Key} (query : operation.declaration.key = .ofKind key .query) :
    (operation.label key).admitted vocabulary = true := by
  obtain ⟨kind, here, same⟩ := operation.declared_kind query
  change (vocabulary.kind? key).any _ = true
  rw [here]
  change admits vocabulary (kind.operation .query) operation.naturals operation.types = true
  rw [← same]
  exact operation.admitted

/-- Read a position at the type selected by the label. -/
def OracleQuery.ofValue (I : Interpretation vocabulary) (label : OracleLabel)
    (admitted : label.admitted vocabulary = true) (name : Nat) (position : Val I.carrier) :
    Option (OracleQuery I) :=
  (decode I.carrier (label.index vocabulary) position).map fun index =>
    ⟨label, name, index, admitted⟩

/-- A query takes its label and admission from the operation and its name from the
handle. The operation's argument types already fix the handle's label. -/
def Operation.query? {I : Interpretation vocabulary} (operation : Operation I) :
    Option (OracleQuery I) :=
  match h : operation.declaration.key with
  | .ofKind key .query =>
    match encodeAll I.carrier _ operation.arguments with
    | [.handle _ _ _ name, position] =>
      OracleQuery.ofValue I (operation.label key) (operation.admitted_query h) name position
    | _ => none
  | _ => none

/-! ## The read of an admitted query -/

/-- The facts about an instance needed to read it. -/
structure Readable (kind : KindDecl) (naturals : List Nat) (types : List GroundTy) : Prop where
  count : naturals.length = kind.statics.naturals
  length : types.length = kind.statics.types.length
  has : ((Statics.ofTypes naturals types).ground kind.answer).hasValue = true

theorem readable_of_admits {kind : KindDecl} {naturals : List Nat} {types : List GroundTy}
    (admitted : admits vocabulary (kind.operation .query) naturals types = true) :
    Readable kind naturals types := by
  simp only [admits, Bool.and_eq_true] at admitted
  exact ⟨beq_iff_eq.mp admitted.1.1.2, length_of_admitsTypes _ _ admitted.1.2, admitted.2⟩

variable {kind : KindDecl} {naturals : List Nat} {types : List GroundTy}

/-- Use the function at its declared arities. Both casts change only the typing
of values that the vocabulary check identifies. -/
def ReaderAlignment.call {carrier : Carriers} {declaration : FunctionDecl}
    (aligned : ReaderAlignment kind declaration) (meaning : FunctionMeaning carrier declaration)
    (context : Statics) (has : (context.ground kind.answer).hasValue = true)
    (payload : El carrier (context.ground kind.payload))
    (index : El carrier (context.ground kind.index)) : El carrier (context.ground kind.answer) :=
  let inputs := (context.reader kind).declared declaration.statics (aligned.count context)
  let args := cast (congrArg (ElAll carrier) (aligned.parameters context).symm)
    (payload, index, ())
  let result := meaning.answer inputs args aligned.total (by rw [← aligned.result context] at has; exact has)
  cast (congrArg (El carrier) (aligned.result context)) result

/-- The function at a checked kind's key has the required type at every instance. -/
theorem Interpretation.typed_reader (I : Interpretation vocabulary) {key : Key}
    (here : vocabulary.kind? key = some kind) :
    ∃ declaration meaning, I.typed? kind.read = some ⟨declaration, meaning⟩ ∧
      ReaderAlignment kind declaration := by
  have reads := Vocabulary.reads_of_check I.checked here
  unfold Vocabulary.reads at reads
  cases found : vocabulary.functionInScope? kind.read with
  | none => simp [found] at reads
  | some declaration =>
    obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? found
    exact ⟨declaration, meaning, typed, I.readers here found⟩

/-- Read with the meaning obtained by lookup. No second check of the reader is needed. -/
def readFrom {carrier : Carriers} (kind : KindDecl) (instanceAt : Readable kind naturals types) :
    (typed : Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)) →
    (∃ declaration meaning, typed = some ⟨declaration, meaning⟩ ∧
      ReaderAlignment kind declaration) →
    El carrier ((Statics.ofTypes naturals types).ground kind.payload) →
    El carrier ((Statics.ofTypes naturals types).ground kind.index) →
      El carrier ((Statics.ofTypes naturals types).ground kind.answer)
  | some ⟨declaration, meaning⟩, held =>
    have aligned : ReaderAlignment kind declaration := by
      obtain ⟨_, _, same, reads⟩ := held
      cases same
      exact reads
    aligned.call meaning (.ofTypes naturals types) instanceAt.has
  | none, held => False.elim (by
      obtain ⟨_, _, same, _⟩ := held
      cases same)

/-- The read of a kind by the function its key names. -/
def Interpretation.readKind (I : Interpretation vocabulary) (kind : KindDecl)
    {key : Key} (here : vocabulary.kind? key = some kind) (instanceAt : Readable kind naturals types) :
    El I.carrier ((Statics.ofTypes naturals types).ground kind.payload) →
    El I.carrier ((Statics.ofTypes naturals types).ground kind.index) →
      El I.carrier ((Statics.ofTypes naturals types).ground kind.answer) :=
  readFrom kind instanceAt (I.typed? kind.read) (I.typed_reader here)

/-- The read of a label given the facts about the kind found there. -/
def Interpretation.readFound (I : Interpretation vocabulary) (label : OracleLabel) :
    (kind? : Option KindDecl) →
    (∀ kind, kind? = some kind → vocabulary.kind? label.kind = some kind ∧
      Readable kind label.naturals label.types) →
    El I.carrier (typeAt kind? label.statics (·.payload) (.variant [])) →
    El I.carrier (typeAt kind? label.statics (·.index) (.variant [])) →
      El I.carrier (typeAt kind? label.statics (·.answer) (.tuple []))
  | some kind, checked => I.readKind kind (checked kind rfl).1 (checked kind rfl).2
  | none, _ => fun _ position => nomatch position

/-- Read a message at an admitted position. -/
def Interpretation.read (I : Interpretation vocabulary) (label : OracleLabel)
    (payload : PayloadOf I label) (position : QueryPosition I label) : AnswerOf I label :=
  I.readFound label (vocabulary.kind? label.kind) (fun _ found => by
    have admitted := position.property
    rw [OracleLabel.admitted, found] at admitted
    exact ⟨found, readable_of_admits admitted⟩)
    payload position.val

end

end Demonstrandum
