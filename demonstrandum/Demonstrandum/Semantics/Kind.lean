module

public import Demonstrandum.Semantics.Spec.Kind
public import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Types.Instantiate

/-!
# Laws of the read of a kind

The read of a kind of oracle message is the function that the kind's key names: what code
computes by that key, on a payload and a position as they are written, is the read written.
-/

namespace Demonstrandum

open Quod.Datum

variable {vocabulary : Vocabulary}

public section

variable {naturals : List Nat} {types : List GroundTy}

/-- Writing the inputs and the result of the computation at equal static values. -/
private theorem finish_answerAt {carrier : Carriers} {declaration : FunctionDecl}
    (meaning : FunctionMeaning carrier declaration) (inputs : DeclaredStatics declaration.statics)
    {statics : Statics} (same : inputs.values = statics) (total : declaration.guarded = false)
    (has : (statics.ground declaration.result).hasValue = true)
    (arguments : Arguments carrier statics declaration.parameters) :
    (inScope (decodeAll carrier _
      (encodeAll carrier _ arguments))).bind (meaning.finish inputs) =
      .ok (encode carrier _ (meaning.answerAt inputs same total has arguments)) := by
  subst statics
  rw [decodeAll_encodeAll]
  change meaning.finish inputs arguments = .ok (encode carrier _ (meaning.answer inputs
    arguments total has))
  unfold FunctionMeaning.finish
  rw [← Option.some_get (meaning.defined inputs arguments total has)]
  rfl

/-- A kind's own static arguments carry exactly the label of the message into the type
of the handle. In particular no default for an out-of-bounds position is used. -/
theorem Readable.ground_handle {kind : KindDecl}
    (readable : Readable kind naturals types) :
    (Statics.ofTypes naturals types).ground kind.handle =
      .handle kind.key naturals types := by
  simp only [Statics.ground, Statics.ofTypes, KindDecl.handle, KindDecl.own, Ty.eval,
    Ty.evalAll_eq_map, List.map_map, Function.comp_def, ← readable.count, ← readable.length,
    Size.eval_parameter, GroundTy.handle.injEq, true_and]
  constructor
  · apply List.ext_getElem
    · simp
    · intro i _ below
      simp [List.getD_eq_getElem?_getD, below]
  · apply List.ext_getElem
    · simp
    · intro i _ below
      simp [List.getD_eq_getElem?_getD, below]

/-- A position at an admitted label provides the reader's domain facts. -/
theorem OracleLabel.readable {label : OracleLabel} {kind : KindDecl}
    (found : vocabulary.kind? label.kind = some kind)
    (admitted : label.admitted vocabulary = true) : Readable kind label.naturals label.types := by
  rw [OracleLabel.admitted, found] at admitted
  exact readable_of_admits admitted

/-- At the label of an operation the representation of the handle records the key of the
operation, its naturals and its ground types. -/
theorem OracleLabel.ground_handle {label : OracleLabel} {kind : KindDecl}
    (found : vocabulary.kind? label.kind = some kind)
    (admitted : label.admitted vocabulary = true) :
    label.statics.ground kind.handle = .handle label.kind label.naturals label.types := by
  have name := (find?_key KindDecl.key _ _ _ found).2
  exact (readable found admitted).ground_handle.trans (by rw [name])

/-- A call with the ground types of a query returns the reader's answer. -/
theorem Interpretation.apply_read (I : Interpretation vocabulary) (kind : KindDecl)
    (reads : vocabulary.reads kind = true) (instanceAt : Readable kind naturals types)
    (payload : El I.carrier ((Statics.ofTypes naturals types).ground kind.payload))
    (index : El I.carrier ((Statics.ofTypes naturals types).ground kind.index)) :
    I.apply kind.read (Statics.ofTypes naturals types)
        [encode I.carrier _ payload, encode I.carrier _ index] =
      .ok (encode I.carrier _ (I.readKind kind reads instanceAt payload index)) := by
  obtain ⟨declaration, meaning, typed, held⟩ := I.typed_of_reads reads
  have computed : I.readKind kind reads instanceAt =
      readOf kind instanceAt declaration meaning held := by
    unfold Interpretation.readKind
    generalize I.typed_of_reads reads = found
    revert found
    rw [typed]
    intro found
    rfl
  rw [computed]
  obtain ⟨name, signature, parameters, result, guarded, only⟩ := declaration
  have shape := held
  simp only [FunctionDecl.readsAs, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true] at shape
  obtain ⟨⟨⟨⟨⟨⟨same, answers⟩, total⟩, -⟩, -⟩, -⟩, -⟩ := shape
  subst same answers total
  simp only [Interpretation.apply, typed, FunctionMeaning.call, dite_eq_left (instanceAt.fits held)]
  exact finish_answerAt meaning _ (instanceAt.values held) rfl instanceAt.has (payload, index, ())

/-- All three operations of a kind are admitted together at the same static values. A
query has an answer by the checked rule for the kind, including at ground types supplied
by a player. -/
theorem admits_kind (checked : vocabulary.check = .ok ()) {kind : KindDecl}
    (found : vocabulary.kind? kind.key = some kind) {action : KindOperation}
    (admitted : admits vocabulary (kind.operation action) naturals types = true)
    (other : KindOperation) : admits vocabulary (kind.operation other) naturals types = true := by
  have declared : vocabulary.operationInScope? (kind.operation other).key =
      some (kind.operation other) := by
    have key : (kind.operation other).key = .ofKind kind.key other := by cases other <;> rfl
    have core : Core.vocabulary.operation? (.ofKind kind.key other) = none := rfl
    rw [key, Vocabulary.operationInScope?, core, Option.none_or, Vocabulary.operation?, found]
    rfl
  have statics : ∀ what, (kind.operation what).statics = kind.statics := by
    intro what
    cases what <;> rfl
  simp only [admits, Bool.and_eq_true, statics, beq_iff_eq] at admitted ⊢
  refine ⟨⟨⟨declared, admitted.1.1.2⟩, admitted.1.2⟩, ?_⟩
  exact hasValue_reply naturals (operationInScope?_inhabited checked declared)
    (coin := vocabulary.coinType) (by rw [statics]; exact admitted.1.2)

/-- A send, receipt or query of a process always has a label at which the reader is
available. In particular an admitted send can store its payload at the query label. -/
theorem Operation.label_admitted {I : Interpretation vocabulary} (operation : Operation I)
    {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) :
    (operation.label key).admitted vocabulary = true := by
  obtain ⟨kind, here, same⟩ := operation.declared_kind ofKind
  have name := (find?_key KindDecl.key _ _ _ here).2
  have admitted := operation.admitted
  rw [same] at admitted
  change (vocabulary.kind? key).any _ = true
  rw [here]
  exact admits_kind I.checked (by rw [name]; exact here) admitted .query

/-- A call with the ground types of a label returns exactly what the oracle reads. -/
theorem Interpretation.apply_label (I : Interpretation vocabulary) (label : OracleLabel)
    (kind : KindDecl) (found : vocabulary.kind? label.kind = some kind)
    (payload : PayloadOf I label) (index : QueryPosition I label) :
    I.apply kind.read label.statics [encode I.carrier _ payload, encode I.carrier _ index.val] =
      .ok (encode I.carrier _ (I.read label payload index)) := by
  suffices ∀ (chosen : Option KindDecl) (checked : ∀ k, chosen = some k →
        vocabulary.reads k = true ∧ Readable k label.naturals label.types),
      chosen = some kind →
      ∀ (body : El I.carrier (typeAt chosen label.statics (·.payload) (.variant [])))
        (position : El I.carrier (typeAt chosen label.statics (·.index) (.variant []))),
        I.apply kind.read label.statics [encode I.carrier _ body, encode I.carrier _ position] =
          .ok (encode I.carrier _ (I.readFound label chosen checked body position)) by
    exact this _ (fun _ held =>
      ⟨Vocabulary.reads_of_check I.checked held, OracleLabel.readable held index.property⟩)
      found payload index.val
  intro _ checked same body position
  subst same
  exact I.apply_read kind (checked kind rfl).1 (checked kind rfl).2 body position

/-- When a written family is passed to a reader, its only observation is at the empty
list of arguments. All the caller's surrounding indices stay in scope. -/
theorem Statics.agree_reader {kind : KindDecl} {declaration : FunctionDecl}
    (reads : declaration.readsAs kind = true)
    (sizes : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (written : List Ty) (givenSizes : List Nat) :
    Statics.Agree declaration.statics
      ⟨givenSizes, written.map (Ty.family sizes families indices)⟩
      (.ofTypes givenSizes (written.map (·.eval sizes families indices))) := by
  refine ⟨rfl, ?_⟩
  intro position arity there arguments right
  rw [List.getElem?_map, Option.map_eq_some_iff] at there
  obtain ⟨signature, here, rfl⟩ := there
  obtain ⟨below, rfl⟩ := List.getElem?_eq_some_iff.mp here
  have zero := nullary_of_readsAs reads ⟨position, below⟩
  obtain rfl := List.length_eq_zero_iff.mp (right.trans zero)
  simp only [Statics.ofTypes, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases written[position]? <;> rfl

/-- The static arguments used by the expression interpreter need no special treatment
at a reader. A call under arbitrary indices agrees with the query at the resulting label. -/
theorem Interpretation.apply_written_reader (I : Interpretation vocabulary)
    (sizes : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat)
    (key : Key) (givenSizes : List Nat) (written : List Ty)
    (kind : KindDecl)
    (found : vocabulary.kind? key = some kind)
    (payload : PayloadOf I ⟨key, givenSizes, written.map (·.eval sizes families indices)⟩)
    (index : QueryPosition I ⟨key, givenSizes, written.map (·.eval sizes families indices)⟩) :
    I.apply kind.read ⟨givenSizes, written.map (Ty.family sizes families indices)⟩
        [encode I.carrier _ payload, encode I.carrier _ index.val] =
      .ok (encode I.carrier _ (I.read ⟨key, givenSizes,
        written.map (·.eval sizes families indices)⟩ payload index)) := by
  have reads := Vocabulary.reads_of_check I.checked found
  obtain ⟨declaration, meaning, typed, reader⟩ := I.typed_of_reads reads
  have inScope : vocabulary.functionInScope? kind.read = some declaration := by
    rw [← I.typed?_declaration, typed]
    rfl
  have counts := (OracleLabel.readable (label := ⟨key, givenSizes,
    written.map (·.eval sizes families indices)⟩) found index.property).fits reader
  have actual : Statics.fits ⟨givenSizes, written.map (Ty.family sizes families indices)⟩
      declaration.statics = true := by
    simpa [Statics.fits, Statics.ofTypes] using counts
  rw [I.apply_congr inScope actual counts
    (Statics.agree_reader reader sizes families indices written givenSizes)]
  exact I.apply_label _ kind found payload index

variable {I : Interpretation vocabulary}

/-- The send has precisely the payload of its label. Its reply is a handle of that label. -/
theorem Operation.send_shape (operation : Operation I) {key : Key}
    (send : operation.declaration.key = .ofKind key .send) :
    operation.reply = .handle key operation.naturals operation.types ∧
      ∃ payload : PayloadOf I (operation.label key),
        encodeAll I.carrier _ operation.arguments = [encode I.carrier _ payload] := by
  obtain ⟨kind, found, declared⟩ := operation.declared_kind send
  constructor
  · rw [Operation.reply, declared]
    exact OracleLabel.ground_handle found (operation.label_admitted send)
  · suffices ∀ types (values : ElAll I.carrier types),
        types = [(operation.label key).payload vocabulary] →
        ∃ payload : PayloadOf I (operation.label key),
          encodeAll I.carrier _ values = [encode I.carrier _ payload] by
      refine this _ operation.arguments ?_
      rw [declared, OracleLabel.payload, show (operation.label key).kind = key from rfl, found]
      rfl
    rintro _ values rfl
    exact ⟨values.1, rfl⟩

/-- A receipt expects exactly the handle that a send with these static arguments returns. -/
theorem Operation.receive_shape (operation : Operation I) {key : Key}
    (receive : operation.declaration.key = .ofKind key .receive) :
    operation.reply = .handle key operation.naturals operation.types := by
  obtain ⟨_, found, declared⟩ := operation.declared_kind receive
  rw [Operation.reply, declared]
  exact OracleLabel.ground_handle found (operation.label_admitted receive)

/-- The name and index carried by an admitted query agree with its own label. -/
theorem Operation.query_shape (operation : Operation I) {key : Key}
    (query : operation.declaration.key = .ofKind key .query) :
    operation.reply = (operation.label key).answer vocabulary ∧
      ∃ (name : Nat) (index : PositionOf I (operation.label key)),
        encodeAll I.carrier _ operation.arguments =
          [.handle key operation.naturals operation.types name, encode I.carrier _ index] := by
  obtain ⟨kind, found, declared⟩ := operation.declared_kind query
  constructor
  · rw [Operation.reply, declared, OracleLabel.answer, show (operation.label key).kind = key from rfl, found]
    rfl
  · suffices ∀ types (values : ElAll I.carrier types),
        types = [.handle key operation.naturals operation.types,
          (operation.label key).index vocabulary] →
        ∃ (name : Nat) (index : PositionOf I (operation.label key)),
          encodeAll I.carrier _ values =
            [.handle key operation.naturals operation.types name, encode I.carrier _ index] by
      refine this _ operation.arguments ?_
      rw [declared, OracleLabel.index, show (operation.label key).kind = key from rfl, found]
      have handle := OracleLabel.ground_handle found (operation.admitted_query query)
      exact congrArg (fun type => [type, (operation.label key).statics.ground kind.index]) handle
    rintro _ values rfl
    exact ⟨values.1.name, values.2.1, rfl⟩

/-- Extracting a typed request from a query node keeps its name and position. -/
theorem Operation.query_of_arguments (operation : Operation I) {key : Key}
    (query : operation.declaration.key = .ofKind key .query) (name : Nat)
    (index : PositionOf I (operation.label key))
    (encoded : encodeAll I.carrier _ operation.arguments =
      [.handle key operation.naturals operation.types name, encode I.carrier _ index]) :
    operation.query? = some ⟨operation.label key, name, index, operation.admitted_query query⟩ := by
  unfold Operation.query?
  split
  · rename_i other h
    rw [query] at h
    cases h
    rw [encoded]
    simp only [OracleQuery.ofValue, decode_encode, Option.map_some]
  · grind

/-- Every admitted query produces a typed request with exactly the right answer type. -/
theorem Operation.query_exists (operation : Operation I) {key : Key}
    (query : operation.declaration.key = .ofKind key .query) :
    ∃ request : OracleQuery I, operation.query? = some request ∧
      operation.reply = request.1.answer vocabulary := by
  obtain ⟨reply, name, index, encoded⟩ := operation.query_shape query
  exact ⟨_, operation.query_of_arguments query name index encoded, reply⟩

/-- A typed request comes only from a query node. -/
theorem Operation.key_of_query (operation : Operation I) {request : OracleQuery I}
    (asked : operation.query? = some request) :
    ∃ key, operation.declaration.key = .ofKind key .query := by
  unfold Operation.query? at asked
  split at asked
  · exact ⟨_, by assumption⟩
  · contradiction

/-- The answer to the extracted request is of the node's reply type. -/
theorem Operation.reply_of_query (operation : Operation I) {request : OracleQuery I}
    (asked : operation.query? = some request) :
    operation.reply = request.1.answer vocabulary := by
  obtain ⟨_, query⟩ := operation.key_of_query asked
  obtain ⟨_, found, same⟩ := operation.query_exists query
  rw [asked, Option.some.injEq] at found
  subst found
  exact same

end

end Demonstrandum
