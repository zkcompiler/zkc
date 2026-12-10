module

public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Datum.Check

/-!
# The read of a kind of oracle message

A kind of oracle message says what is sent, what a query asks and what it answers, and names
the function by which an answer is read from what was sent. Here that function is the kind's
typed read at an interpretation: from a payload and a position to an answer, with no option
and no default.

The read is found by the key alone, among the functions that have a typed meaning. That
there is one, and that it is from the kind's payload and index to its answer with no domain
condition, is a rule of the check of a vocabulary; an interpretation holds the check's
result, so the read is total at every interpretation. The rule compares the types as they
are written: the function is written over the kind's own static parameters.

So what a query answers has one holder. The store of the oracle messages answers by the read
(`World.store`), the theory's ideal interaction reads by it (`idealInteraction`), and code that calls the same key on a payload and a
position computes it (`Interpretation.apply_read`).

A label is a kind with the naturals and the types that a message is at. It decides the types
of a payload, a position and an answer; a label of no kind of the vocabulary has no position,
so nothing is read at it.

SKELETON: real. The law of a call is stated through `Interpretation.apply`, whose body names
the core functions that have no typed meaning yet, a hole; the read itself rests on none.
Owed: a read at other static arguments than the kind's own, which waits on the law of
instantiating a written type.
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

/-- A type of a kind at static values, where there is a kind; another type where there is
none. -/
def typeAt (kind? : Option KindDecl) (statics : Statics) (which : KindDecl → Ty)
    (otherwise : GroundTy) : GroundTy :=
  match kind? with
  | some kind => statics.ground (which kind)
  | none => otherwise

/-- The ground type of a payload of a message with a label. -/
def OracleLabel.payload (vocabulary : Vocabulary) (label : OracleLabel) : GroundTy :=
  typeAt (vocabulary.kind? label.kind) label.statics (·.payload) (.tuple [])

/-- The ground type of a position of a message with a label: the index of its kind at the
label's static values. A label of no kind of the vocabulary has no position. -/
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

/-! ## The read -/

/-- The typed read of a kind at static values, from the typed meaning of a function that
reads as the kind says. -/
def readOf {carrier : Carriers} (kind : KindDecl) :
    (declaration : FunctionDecl) → FunctionMeaning carrier declaration →
    declaration.readsAs kind = true → (statics : Statics) →
    El carrier (statics.ground kind.payload) → El carrier (statics.ground kind.index) →
      El carrier (statics.ground kind.answer)
  | ⟨_, _, parameters, result, guarded, _⟩, meaning, reads, statics, payload, index =>
    have shape : parameters = [kind.payload, kind.index] ∧ result = kind.answer ∧
        guarded = false := by
      simpa [FunctionDecl.readsAs, and_assoc] using reads
    match parameters, result, guarded, shape, meaning with
    | _, _, _, ⟨rfl, rfl, rfl⟩, meaning => meaning statics (payload, index, ())

/-- A core function that reads as a kind says is the item of a sequence: the others take one
value. -/
theorem Core.sequenceItem_of_readsAs {key : Key} {declaration : FunctionDecl} {kind : KindDecl}
    (found : Core.vocabulary.function? key = some declaration)
    (reads : declaration.readsAs kind = true) : declaration = Core.sequenceItem := by
  have member := List.mem_of_find?_eq_some found
  simp only [Core.vocabulary, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simp [FunctionDecl.readsAs, Core.coinDecode] at reads
  · simp [FunctionDecl.readsAs, Core.formatRead] at reads
  · simp [FunctionDecl.readsAs, Core.formatWrite] at reads
  · simp [FunctionDecl.readsAs, Core.sequenceGet] at reads
  · rfl

/-- The read of a kind that the vocabulary reads has a typed meaning, of a function that
reads as the kind says. -/
theorem Interpretation.typed_of_reads (I : Interpretation vocabulary) {kind : KindDecl}
    (reads : vocabulary.reads kind = true) :
    ∃ declaration meaning, I.typed? kind.read = some ⟨declaration, meaning⟩ ∧
      declaration.readsAs kind = true := by
  unfold Vocabulary.reads Vocabulary.functionInScope? at reads
  cases core : Core.vocabulary.function? kind.read with
  | some declaration =>
    rw [core] at reads
    simp only [Option.or] at reads
    have item := Core.sequenceItem_of_readsAs core reads
    subst item
    have key : Core.sequenceItem.key = kind.read := by
      simpa using List.find?_some core
    refine ⟨Core.sequenceItem, sequenceItem I.carrier, ?_, reads⟩
    rw [← key]
    rfl
  | none =>
    rw [core] at reads
    simp only [Option.or] at reads
    cases own : vocabulary.function? kind.read with
    | none => rw [own] at reads; exact absurd reads (by simp)
    | some declaration =>
      rw [own] at reads
      have typed : FunctionMeanings.find typedCore (typedCoreMeanings I.carrier) kind.read =
          none := by
        have declared :=
          FunctionMeanings.find_declaration typedCore (typedCoreMeanings I.carrier) kind.read
        have absent : typedCore.find? (·.key = kind.read) = none := by
          rw [List.find?_eq_none]
          intro other member
          have inCore : other ∈ Core.vocabulary.functions := by
            simp only [typedCore, List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> simp [Core.vocabulary]
          exact List.find?_eq_none.mp core other inCore
        rw [absent] at declared
        simpa using declared
      have declared := FunctionMeanings.find_declaration vocabulary.functions I.functions kind.read
      unfold Vocabulary.function? at own
      rw [own] at declared
      cases found : FunctionMeanings.find vocabulary.functions I.functions kind.read with
      | none => rw [found] at declared; exact absurd declared (by simp)
      | some pair =>
        rw [found] at declared
        obtain ⟨actual, meaning⟩ := pair
        have same : actual = declaration := by simpa using declared
        subst same
        exact ⟨actual, meaning, by simp [Interpretation.typed?, Interpretation.function?, typed, found],
          reads⟩

/-- The read of a kind from what a key finds, given that it finds a function that reads as
the kind says. It is found by computing; the fact is used where nothing is found or what is
found does not read so, which the fact excludes. -/
def readFrom {carrier : Carriers} (kind : KindDecl) (statics : Statics) :
    (typed : Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)) →
    (∃ declaration meaning, typed = some ⟨declaration, meaning⟩ ∧
      declaration.readsAs kind = true) →
    El carrier (statics.ground kind.payload) → El carrier (statics.ground kind.index) →
      El carrier (statics.ground kind.answer)
  | some ⟨declaration, meaning⟩, held =>
    if shape : declaration.readsAs kind = true then readOf kind declaration meaning shape statics
    else absurd (by
      obtain ⟨_, _, same, reads⟩ := held
      cases same
      exact reads) shape
  | none, held => False.elim (by
      obtain ⟨_, _, same, _⟩ := held
      cases same)

/-- From a function that reads as the kind says, the read is that function's. -/
theorem readFrom_some {carrier : Carriers} (kind : KindDecl) (statics : Statics)
    (declaration : FunctionDecl) (meaning : FunctionMeaning carrier declaration)
    (reads : declaration.readsAs kind = true)
    (held : ∃ (other : FunctionDecl) (typed : FunctionMeaning carrier other),
      (some ⟨declaration, meaning⟩ :
        Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)) =
          some ⟨other, typed⟩ ∧ other.readsAs kind = true) :
    readFrom kind statics (some ⟨declaration, meaning⟩) held =
      readOf kind declaration meaning reads statics := by
  show (if shape : declaration.readsAs kind = true then
      readOf kind declaration meaning shape statics else _) = _
  rw [dite_eq_left_of_eq_true (eq_true reads)]

/-- The read of a kind of the vocabulary at static values: that of the function that its
key finds, which the rule of the check says is there. -/
def Interpretation.readKind (I : Interpretation vocabulary) (kind : KindDecl)
    (reads : vocabulary.reads kind = true) (statics : Statics) :
    El I.carrier (statics.ground kind.payload) → El I.carrier (statics.ground kind.index) →
      El I.carrier (statics.ground kind.answer) :=
  readFrom kind statics (I.typed? kind.read) (I.typed_of_reads reads)

/-- The read at whatever kind a key finds: where it finds none there is no position. -/
def Interpretation.readFound (I : Interpretation vocabulary) (statics : Statics) :
    (kind? : Option KindDecl) → (∀ kind, kind? = some kind → vocabulary.reads kind = true) →
    El I.carrier (typeAt kind? statics (·.payload) (.tuple [])) →
    El I.carrier (typeAt kind? statics (·.index) (.variant [])) →
      El I.carrier (typeAt kind? statics (·.answer) (.tuple []))
  | some kind, reads => I.readKind kind (reads kind rfl) statics
  | none, _ => fun _ position => nomatch position

/-- The read of a message with a label: from its payload and a position, the answer. -/
def Interpretation.read (I : Interpretation vocabulary) (label : OracleLabel) :
    PayloadOf I label → PositionOf I label → AnswerOf I label :=
  I.readFound label.statics (vocabulary.kind? label.kind) fun _ found =>
    Vocabulary.reads_of_check I.checked found

/-- What code computes by the key of a kind's read, on a payload and a position as they are
written, is the read written: one function, and no law between two holders. -/
theorem Interpretation.apply_read (I : Interpretation vocabulary) (kind : KindDecl)
    (reads : vocabulary.reads kind = true) (statics : Statics)
    (payload : El I.carrier (statics.ground kind.payload))
    (index : El I.carrier (statics.ground kind.index)) :
    I.apply kind.read statics [encode I.carrier _ payload, encode I.carrier _ index] =
      .ok (encode I.carrier _ (I.readKind kind reads statics payload index)) := by
  obtain ⟨declaration, meaning, typed, held⟩ := I.typed_of_reads reads
  have computed : I.readKind kind reads statics =
      readOf kind declaration meaning held statics := by
    unfold Interpretation.readKind
    generalize I.typed_of_reads reads = found
    revert found
    rw [typed]
    intro found
    exact readFrom_some kind statics declaration meaning held found
  rw [computed]
  obtain ⟨name, signature, parameters, result, guarded, only⟩ := declaration
  have shape : parameters = [kind.payload, kind.index] ∧ result = kind.answer ∧
      guarded = false := by
    simpa [FunctionDecl.readsAs, and_assoc] using held
  obtain ⟨same, answers, total⟩ := shape
  subst same answers total
  exact I.apply_encodeAll kind.read _ meaning typed statics (payload, index, ())

end

end Demonstrandum
