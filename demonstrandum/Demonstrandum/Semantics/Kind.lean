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

An operation of a kind has the shape that the kind says (`Operation.send_shape`,
`Operation.receive_shape`, `Operation.query_shape`). A `receive` and a `send` make a handle: the
handle that a name makes there is a reply of the operation (`Operation.made`), and as it is written
it reads at the operation's reply type (`Operation.decode_made`).
-/

namespace Demonstrandum

open Quod.Datum

variable {vocabulary : Vocabulary}

public section

variable {naturals : List Nat} {types : List GroundTy}

/-- A value moved along an equation of ground types is written as itself. -/
theorem encode_cast {carrier : Carriers} {first second : GroundTy}
    (same : first = second) (value : El carrier first) :
    encode carrier second (cast (congrArg (El carrier) same) value) =
      encode carrier first value := by subst second; rfl

private theorem encodeAll_cast {carrier : Carriers} {first second : List GroundTy}
    (same : first = second) (value : ElAll carrier first) :
    encodeAll carrier second (cast (congrArg (ElAll carrier) same) value) =
      encodeAll carrier first value := by subst second; rfl

/-- The typed application at the checked reader has exactly the value returned
by the expression interpreter. -/
theorem ReaderAlignment.apply {I : Interpretation vocabulary} {kind : KindDecl}
    {declaration : FunctionDecl} (aligned : ReaderAlignment kind declaration)
    (meaning : FunctionMeaning I.carrier declaration)
    (found : I.typed? kind.read = some ⟨declaration, meaning⟩) (context : Statics)
    (has : (context.ground kind.answer).hasValue = true)
    (payload : El I.carrier (context.ground kind.payload))
    (index : El I.carrier (context.ground kind.index)) :
    I.apply kind.read (context.reader kind) [encode I.carrier _ payload, encode I.carrier _ index] =
      .ok (encode I.carrier _ (aligned.call meaning context has payload index)) := by
  let inputs := (context.reader kind).declared declaration.statics (aligned.count context)
  let args := cast (congrArg (ElAll I.carrier) (aligned.parameters context).symm)
    (payload, index, ())
  have ok : (inputs.values.ground declaration.result).hasValue = true := by
    rw [← aligned.result context] at has
    exact has
  have applied := I.apply_encodeAll kind.read declaration meaning found (context.reader kind)
    (aligned.count context) args
  unfold args at applied
  erw [encodeAll_cast (carrier := I.carrier) (aligned.parameters context).symm
    (payload, index, ())] at applied
  unfold call
  dsimp only
  erw [encode_cast (carrier := I.carrier) (aligned.result context)
    (meaning.answer inputs args aligned.total ok)]
  refine applied.trans ?_
  change meaning.finish inputs args =
    .ok (encode I.carrier _ (meaning.answer inputs args aligned.total ok))
  unfold FunctionMeaning.finish
  rw [← Option.some_get (meaning.defined inputs args aligned.total ok)]
  rfl

/-- A kind's own static arguments carry exactly the label of the message into the type
of the handle. In particular no default for an out-of-bounds position is used. -/
theorem Readable.ground_handle {kind : KindDecl}
    (readable : Readable kind naturals types) :
    (Statics.ofTypes naturals types).ground kind.handle =
      .handle kind.key naturals types := by
  simp only [Statics.ground, Statics.ofTypes, KindDecl.handle, KindDecl.own, OperationStatics.own, Ty.eval,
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
    {key : Key} (here : vocabulary.kind? key = some kind)
    (instanceAt : Readable kind naturals types)
    (payload : El I.carrier ((Statics.ofTypes naturals types).ground kind.payload))
    (index : El I.carrier ((Statics.ofTypes naturals types).ground kind.index)) :
    I.apply kind.read ((Statics.ofTypes naturals types).reader kind)
        [encode I.carrier _ payload, encode I.carrier _ index] =
      .ok (encode I.carrier _ (I.readKind kind here instanceAt payload index)) := by
  obtain ⟨declaration, meaning, typed, aligned⟩ := I.typed_reader here
  have computed : I.readKind kind here instanceAt =
      aligned.call meaning (.ofTypes naturals types) instanceAt.has := by
    unfold Interpretation.readKind
    generalize I.typed_reader here = found
    revert found
    rw [typed]
    intro found
    rfl
  rw [computed]
  exact aligned.apply meaning typed _ instanceAt.has payload index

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
    I.apply kind.read (label.statics.reader kind) [encode I.carrier _ payload, encode I.carrier _ index.val] =
      .ok (encode I.carrier _ (I.read label payload index)) := by
  suffices ∀ (chosen : Option KindDecl) (checked : ∀ k, chosen = some k →
        vocabulary.kind? label.kind = some k ∧ Readable k label.naturals label.types),
      chosen = some kind →
      ∀ (body : El I.carrier (typeAt chosen label.statics (·.payload) (.variant [])))
        (position : El I.carrier (typeAt chosen label.statics (·.index) (.variant []))),
        I.apply kind.read (label.statics.reader kind) [encode I.carrier _ body, encode I.carrier _ position] =
          .ok (encode I.carrier _ (I.readFound label chosen checked body position)) by
    exact this _ (fun _ held =>
      ⟨held, OracleLabel.readable held index.property⟩)
      found payload index.val
  intro _ checked same body position
  subst same
  exact I.apply_read kind (checked kind rfl).1 (checked kind rfl).2 body position

/-- A kind observes each of its type parameters at the empty argument list.
All surrounding indices in the written family stay in scope. -/
theorem Statics.agree_kind (kind : KindDecl)
    (sizes : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (written : List Ty) (givenSizes : List Nat) :
    Statics.Agree kind.statics.signature
      ⟨givenSizes, written.map (Ty.family sizes families indices)⟩
      (.ofTypes givenSizes (written.map (·.eval sizes families indices))) := by
  refine ⟨rfl, ?_⟩
  intro position arity there arguments right
  rw [List.getElem?_map, Option.map_eq_some_iff] at there
  obtain ⟨signature, here, rfl⟩ := there
  simp only [OperationStatics.signature, List.getElem?_map, Option.map_eq_some_iff] at here
  obtain ⟨_, _, rfl⟩ := here
  obtain rfl := List.length_eq_zero_iff.mp right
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
    I.apply kind.read (Statics.reader ⟨givenSizes, written.map (Ty.family sizes families indices)⟩ kind)
        [encode I.carrier _ payload, encode I.carrier _ index.val] =
      .ok (encode I.carrier _ (I.read ⟨key, givenSizes,
        written.map (·.eval sizes families indices)⟩ payload index)) := by
  obtain ⟨declaration, meaning, typed, aligned⟩ := I.typed_reader found
  have inScope : vocabulary.functionInScope? kind.read = some declaration := by
    rw [← I.typed?_declaration, typed]
    rfl
  have reads := Vocabulary.reads_of_check I.checked found
  simp only [Vocabulary.reads, inScope, FunctionDecl.readsAs, Bool.and_eq_true, Place.staticRules,
    List.all_cons, beq_iff_eq] at reads
  have rules := reads.1.1.2
  have agree := Statics.agree_kind kind sizes families indices written givenSizes
  let place : Place := ⟨vocabulary, kind.statics.naturals, kind.statics.signature.families,
    [], [], [], false, none⟩
  have same := Statics.agree_application (place := place) (signature := declaration.statics)
    (indices := 0) (types := kind.readArgs.families) agree.2 rules.2.2.2.1 rules.2.2.1
    givenSizes [] (kind.readArgs.naturals.map (·.eval givenSizes []))
  rw [I.apply_congr inScope (aligned.count
    ⟨givenSizes, written.map (Ty.family sizes families indices)⟩)
    (aligned.count (.ofTypes givenSizes (written.map (Ty.eval sizes families indices)))) same]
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

/-- The reply type of a `receive` or a `send`, which are the operations of a kind that make a
handle, is that of a handle of the operation's own label. -/
theorem Operation.maker_shape (operation : Operation I) {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) (maker : action ≠ .query) :
    operation.reply = .handle key operation.naturals operation.types := by
  cases action with
  | query => exact absurd rfl maker
  | send => exact (operation.send_shape ofKind).1
  | receive => exact operation.receive_shape ofKind

/-- The handle that a name makes at a `receive` or a `send`, as a reply of the operation. -/
@[expose] def Operation.made (operation : Operation I) {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) (maker : action ≠ .query)
    (name : Nat) : El I.carrier operation.reply :=
  cast (congrArg (El I.carrier) (operation.maker_shape ofKind maker).symm)
    (⟨name⟩ : Handle key operation.naturals operation.types)

/-- The handle made is written as the handle of that name at the operation's own label. -/
theorem Operation.encode_made (operation : Operation I) {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) (maker : action ≠ .query)
    (name : Nat) :
    encode I.carrier operation.reply (operation.made ofKind maker name) =
      .handle key operation.naturals operation.types name :=
  encode_cast (operation.maker_shape ofKind maker).symm _

/-- **The handle of a name at a maker's own label reads at its reply type**, as the handle made. -/
theorem Operation.decode_made (operation : Operation I) {key : Key} {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind key action) (maker : action ≠ .query)
    (name : Nat) :
    decode I.carrier operation.reply (.handle key operation.naturals operation.types name) =
      some (operation.made ofKind maker name) := by
  rw [← operation.encode_made ofKind maker, decode_encode]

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
