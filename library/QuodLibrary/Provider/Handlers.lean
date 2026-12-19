module

public import QuodLibrary.Provider.Receipt
public import Demonstrandum.Bridge.World.PackageLaw
import Demonstrandum.Semantics.Types.Size

/-!
# The provider's receipt and answers as handlers on typed states

The receipt and the answers of a provider are packages of code: each keeps a state as a value
and answers one operation of a kind by a body. This module gives each package the handler that
it is on typed states, so that a program run under the package, from a typed state written, is
read as the program run under a handler that hears, counts and looks up, with no value of code
in between.

**The nodes of a kind of fixed vectors.** Where the interpretation's vocabulary declares a kind
of fixed vectors, a node of the kind has no static value (`vectorNode_plain`): its receipt
replies a handle of the kind's one label (`vectorReceive_reply`), its query replies an item
(`vectorQuery_reply`), and its query asks at a handle of that label and a natural below the
length, read as the typed request at that name (`vectorQuery_asked`). So a handle of that label
reads at the receipt's reply type (`vectorReceive_reads`), and an item written reads at the
query's, where the item of the kind evaluates to the type of the item (`vectorQuery_reads`).

**The handlers.** Each replies what it found read at the node's reply type, as a package of
code does and as the theory's hearing and decision do at the same node; at a kind of fixed
vectors that read has a value, by the two facts above. The receipt on typed states
(`typedReceipt`) answers the kind's receipt: it hears a commitment, and at a count below the
bound replies the handle that the count names from the state after the receipt
(`stateReceived`), and rejects at a count past it. Its states are the typed states that count
their handles (`Counted`), which a receipt keeps: a commitment is held exactly at the handles
below the count, in every state that a run under the receipt reaches. The answers on
typed states (`typedAnswers`) answer the kind's query by the typed lookup (`stateAnswer`) at the
name and the position of the typed request, and reject where it finds nothing (`answered`); at a
kind of fixed vectors that position is the natural asked (`typedAnswers_query`). Each passes every other
operation and every end on, with the state as it was.

**The law** (`receiptSimulates`, `answersSimulates`): each handler simulates its package
installed, through the writing of a typed state (`Demonstrandum.Simulates`), from the law of the
package's one body (`receiveBody_receives`, `queryBody_answers`) and the step of a package of
code (`Demonstrandum.Simulates.ofPackage`). So a program run under the receipt's package from
the value that the hearing starts from is the program run under the typed receipt from the
state of no handle, written at the end (`receipt_fromStart`): every state that such a run
reaches is a typed state that counts its handles, written.

At a share of a commitment (`CommitmentShare.receiptSimulates`,
`CommitmentShare.answersSimulates`) the packages are the ones that the verifier in hand is
built over (`receiptOf`, `answersOf`), installed as its meaning installs them; each is installed
where the interpretation's vocabulary holds the provider's (`receiptOf_installed`,
`answersOf_installed`). No law here takes a premise of admission: the typed receipt hears by
`hearAt`, which is a fault where the node that hears a commitment is not admitted at the
commitment's ground type, as the package's body is.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The nodes of a kind of fixed vectors -/

section Nodes

variable {v : Vocabulary} {I : Interpretation v} {kind : KindDecl} {item : Ty} {length : Nat}
  (shape : VectorShape kind item length) (declared : v.kind? kind.key = some kind)

include shape declared

/-- A node of a kind of fixed vectors has no static value. -/
theorem vectorNode_plain (operation : Operation I) {action : KindOperation}
    (ofKind : operation.declaration.key = .ofKind kind.key action) :
    operation.naturals = [] ∧ operation.types = [] := by
  obtain ⟨found, here, same⟩ := operation.declared_kind ofKind
  rw [Option.some.inj (here.symm.trans declared)] at same
  have admitted := operation.admitted
  rw [same] at admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
  have statics : (kind.operation action).statics = ⟨0, []⟩ := by
    cases action <;> exact shape.statics
  rw [statics] at admitted
  exact ⟨List.eq_nil_of_length_eq_zero admitted.1.1.2,
    List.eq_nil_of_length_eq_zero (length_of_admitsTypes _ _ admitted.1.2)⟩

/-- The receipt of a kind of fixed vectors replies a handle of the kind's one label. -/
theorem vectorReceive_reply (operation : Operation I)
    (receives : operation.declaration.key = .ofKind kind.key .receive) :
    operation.reply = .handle kind.key [] [] := by
  obtain ⟨noNaturals, noTypes⟩ := vectorNode_plain shape declared operation receives
  rw [operation.receive_shape receives, noNaturals, noTypes]

/-- The query of a kind of fixed vectors replies an item. -/
theorem vectorQuery_reply (operation : Operation I)
    (asks : operation.declaration.key = .ofKind kind.key .query) :
    operation.reply = item.eval [] [] [] := by
  obtain ⟨noNaturals, noTypes⟩ := vectorNode_plain shape declared operation asks
  rw [(operation.query_shape asks).1, Operation.label, noNaturals, noTypes]
  exact (shape.types declared).1

/-- The query of a kind of fixed vectors asks at a handle of the kind's one label and a natural
below the length, and it reads as the typed request at that name and a position written as that
natural. -/
theorem vectorQuery_asked (operation : Operation I)
    (asks : operation.declaration.key = .ofKind kind.key .query) :
    ∃ (name asked : Nat) (position : QueryPosition I (operation.label kind.key)),
      asked < length ∧
      encode I.carrier _ position.val = .nat asked ∧
      operation.query? = some ⟨operation.label kind.key, name, position⟩ ∧
      encodeAll I.carrier _ operation.arguments = [.handle kind.key [] [] name, .nat asked] := by
  obtain ⟨noNaturals, noTypes⟩ := vectorNode_plain shape declared operation asks
  obtain ⟨-, name, index, encoded⟩ := operation.query_shape asks
  have typed : (operation.label kind.key).index v = .bounded length := by
    simp only [OracleLabel.index, Operation.label, declared, typeAt, Statics.ground,
      shape.index, Ty.eval, Size.eval_literal]
  have natural : ∀ (type : GroundTy) (value : El I.carrier type), type = .bounded length →
      ∃ asked, asked < length ∧ encode I.carrier type value = .nat asked := by
    rintro _ value rfl
    exact ⟨value.val, value.isLt, rfl⟩
  obtain ⟨asked, below, written⟩ := natural _ index typed
  refine ⟨name, asked, ⟨index, operation.admitted_query asks⟩, below, written,
    operation.query_of_arguments asks name index encoded, ?_⟩
  rw [encoded, written, noNaturals, noTypes]

/-- At the receipt of a kind of fixed vectors, a handle of the kind's one label reads at the
node's reply type, as a value written as that handle. -/
theorem vectorReceive_reads (operation : Operation I)
    (receives : operation.declaration.key = .ofKind kind.key .receive) (name : Nat) :
    ∃ handle, decode I.carrier operation.reply (.handle kind.key [] [] name) = some handle ∧
      encode I.carrier operation.reply handle = .handle kind.key [] [] name := by
  have reads : ∀ type : GroundTy, type = .handle kind.key [] [] →
      ∃ handle, decode I.carrier type (.handle kind.key [] [] name) = some handle ∧
        encode I.carrier type handle = .handle kind.key [] [] name := by
    rintro _ rfl
    exact ⟨⟨name⟩, decode_encode I.carrier (.handle kind.key [] []) ⟨name⟩, rfl⟩
  exact reads _ (vectorReceive_reply shape declared operation receives)

/-- At the query of a kind of fixed vectors, an item written reads at the node's reply type, as
a value written as that item, where the item of the kind evaluates to the type of the item. -/
theorem vectorQuery_reads {itemG : GroundTy} (itemIs : item.eval [] [] [] = itemG)
    (operation : Operation I) (asks : operation.declaration.key = .ofKind kind.key .query)
    (answer : El I.carrier itemG) :
    ∃ reply, decode I.carrier operation.reply (encode I.carrier itemG answer) = some reply ∧
      encode I.carrier operation.reply reply = encode I.carrier itemG answer := by
  have reads : ∀ type : GroundTy, type = itemG →
      ∃ reply, decode I.carrier type (encode I.carrier itemG answer) = some reply ∧
        encode I.carrier type reply = encode I.carrier itemG answer := by
    rintro _ rfl
    exact ⟨answer, decode_encode I.carrier _ answer, rfl⟩
  exact reads _ ((vectorQuery_reply shape declared operation asks).trans itemIs)

end Nodes

end

/-! ## The handlers on typed states -/

@[expose] public section

section Typed

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- The natural that a position asked is written as; zero at a value that is no natural. -/
def askedOf : Val I.carrier → Nat
  | .nat asked => asked
  | _ => 0

/-- **The receipt on typed states**, at a kind, over the typed states that count their
handles: at the kind's receipt it hears a commitment, and at a count below the bound replies
the handle that the count names, read at the node's reply type, from the state after the
receipt, which counts its handles; at a count past the bound it rejects. Every other operation
and every end is passed on. -/
def typedReceipt (key : Key) :
    QueryImpl (signature I)
      (StateT {state : El I.carrier (stateG comG itemG more handles openings) // Counted state}
        (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun state =>
      if operation.declaration.key = .ofKind key .receive then
        hearAt I comG fun heard =>
          if below : natOf (firstOf (itemsOf state.val)) < handles then
            (·, (⟨stateReceived state.val heard, state.property.received below heard⟩ :
                {state : El I.carrier (stateG comG itemG more handles openings) //
                  Counted state})) <$>
              orEnd (inScope (decode I.carrier operation.reply
                (.handle key [] [] (natOf (firstOf (itemsOf state.val))))))
          else exit .reject
      else (·, state) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- What the typed answers reply at a node: the answer found, read at the node's reply type,
with the state kept; a rejection where none is found. -/
def answered (operation : Operation I)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    Option (El I.carrier itemG) →
      Process I ((signature I).Range (.inl operation) ×
        El I.carrier (stateG comG itemG more handles openings))
  | none => exit .reject
  | some answer =>
    (·, state) <$> orEnd (inScope (decode I.carrier operation.reply
      (encode I.carrier itemG answer)))

/-- **The answers on typed states**, at a kind: at the kind's query it replies the typed lookup
of the state at the name and the position of the typed request, read at the node's reply type,
and rejects where the lookup finds nothing; the state is kept. Every other operation and every
end is passed on. -/
def typedAnswers (agree : El I.carrier comG → El I.carrier comG → Bool) (key : Key) :
    QueryImpl (signature I)
      (StateT (El I.carrier (stateG comG itemG more handles openings)) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun state =>
      if operation.declaration.key = .ofKind key .query then
        match operation.query? with
        | none => exit .fault
        | some request =>
          answered operation state (stateAnswer agree state request.2.1
            (askedOf (encode I.carrier _ request.2.2.val)))
      else (·, state) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

end Typed

end

/-! ## The law of the two packages -/

public section

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}

/-- **The typed answers at a query of a kind of fixed vectors**: the lookup at the name of the
handle and the natural asked. -/
theorem typedAnswers_query (agree : El I.carrier comG → El I.carrier comG → Bool)
    {kind : KindDecl} {item : Ty} {length : Nat} (shape : VectorShape kind item length)
    (declared : v.kind? kind.key = some kind) (operation : Operation I)
    (asks : operation.declaration.key = .ofKind kind.key .query)
    (state : El I.carrier (stateG comG itemG more handles openings)) :
    ∃ name asked : Nat, asked < length ∧
      encodeAll I.carrier _ operation.arguments = [.handle kind.key [] [] name, .nat asked] ∧
      (typedAnswers agree kind.key (.inl operation)).run state =
        answered operation state (stateAnswer agree state name asked) := by
  obtain ⟨name, asked, position, below, written, typed, arguments⟩ :=
    vectorQuery_asked shape declared operation asks
  refine ⟨name, asked, below, arguments, ?_⟩
  simp only [typedAnswers, StateT.run_mk, asks, ↓reduceIte, typed, written, askedOf]

variable (environment : Environment I) (com : Ty)
  (evaluated : ∀ naturals families indices, com.eval naturals families indices = comG)

include evaluated

/-- **The receipt's package is the receipt on typed states**: the typed receipt simulates the
package installed, through the writing of a typed state that counts its handles. -/
theorem receiptSimulates (types : List TypeDecl) (functions : List FunctionDecl)
    (operations : List OperationDecl) (kind : KindDecl) (opening : Ty)
    {handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (Val I.carrier)}
    (installed : evalPackage I environment
      (receiptPackage types functions operations handles openings kind com opening) [] [] =
        .ok handler) :
    Simulates (underPackage I handler) (typedReceipt (comG := comG) kind.key)
      (fun state => encode I.carrier (stateG comG itemG more handles openings) state.val) :=
  Simulates.ofPackage installed (fun _ => rfl) fun operation state => by
    by_cases receives : operation.declaration.key = .ofKind kind.key .receive
    · have found : (receiptPackage types functions operations handles openings kind com
          opening).body? operation.declaration.key =
          some (receiveBody com opening handles openings kind) := by
        simp [Package.body?, receiptPackage, receives]
      have noArguments : encodeAll I.carrier _ operation.arguments = [] := by
        obtain ⟨declared, -, shape⟩ := operation.declared_kind receives
        obtain ⟨declaration, naturals, types', holds, arguments⟩ := operation
        subst shape
        rfl
      rw [packageStep_body found, noArguments]
      have run := receiveBody_receives (I := I)
        ⟨environment.families ++ operation.statics.families, environment.slots,
          environment.packages⟩
        ([] ++ operation.naturals) [] com evaluated opening kind state.val
      refine Eq.trans ?_ (congrArg (· >>= _) run.symm)
      refine Eq.trans ?_ (hearAt_bind _ _ _).symm
      simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte]
      refine (map_hearAt _ _ _).trans (congrArg (hearAt I comG) (funext fun heard => ?_))
      unfold received
      by_cases below : natOf (firstOf (itemsOf state.val)) < handles
      · simp only [below, ↓reduceIte, ↓reduceDIte, Functor.map_map]
        exact (pure_bind _ _).symm
      · simp only [below, ↓reduceIte, ↓reduceDIte]
        rw [map_eq_bind_pure_comp, exit_bind]
        exact (exit_bind _ _).symm
    · have absent : (receiptPackage types functions operations handles openings kind com
          opening).body? operation.declaration.key = none := by
        simp only [Package.body?, receiptPackage]
        simp [Ne.symm receives]
      rw [packageStep_absent absent]
      simp only [typedReceipt, StateT.run_mk, receives, ↓reduceIte]
      rfl

/-- **A run under the receipt's package from the value that the hearing starts from** is the run
under the typed receipt from the state of no handle, with the state written at the end; the
state at the end counts its handles. -/
theorem receipt_fromStart (types : List TypeDecl) (functions : List FunctionDecl)
    (operations : List OperationDecl) (kind : KindDecl) (opening : Ty)
    {handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (Val I.carrier)}
    (installed : evalPackage I environment
      (receiptPackage types functions operations handles openings kind com opening) [] [] =
        .ok handler) {α : Type} (program : Process I α) :
    (simulateQ (underPackage I handler) program).run
        (.tuple [.nat 0, .sequence (List.replicate handles (.inject 0 (.tuple []))).toArray,
          .sequence (List.replicate handles (.inject 0 (.tuple []))).toArray]) =
      Prod.map id
          (fun state => encode I.carrier (stateG comG itemG more handles openings) state.val) <$>
        (simulateQ (typedReceipt (comG := comG) kind.key) program).run
          ⟨stateStart, counted_start⟩ := by
  rw [← encode_stateStart (I := I) (comG := comG) (itemG := itemG) (more := more)]
  exact ((receiptSimulates environment com evaluated types functions operations kind opening
    installed).run program ⟨stateStart, counted_start⟩).symm

/-- **The answers' package is the answers on typed states**, at a kind of fixed vectors: the
typed answers simulate the package installed, through the writing of a typed state, where the
function that compares two commitments decides as `agree` does. -/
theorem answersSimulates (agree : El I.carrier comG → El I.carrier comG → Bool) (same : Key)
    (compares : ∀ left right : El I.carrier comG,
      I.apply same ⟨[], []⟩ [encode I.carrier comG left, encode I.carrier comG right] =
        .ok (.bool (agree left right)))
    (types : List TypeDecl) (functions : List FunctionDecl) (operations : List OperationDecl)
    (kind : KindDecl) (opening item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length))
    {handler : QueryImpl.Stateful (signature I) (Demonstrandum.operations I) (Val I.carrier)}
    (installed : evalPackage I environment
      (answerPackage types functions operations handles openings kind com opening same item
        length) [] [] = .ok handler) :
    Simulates (underPackage I handler) (typedAnswers (itemG := itemG) agree kind.key)
      (encode I.carrier (stateG comG itemG more handles openings)) :=
  Simulates.ofPackage installed (fun _ => rfl) fun operation state => by
    have declared : v.kind? kind.key = some kind :=
      Vocabulary.kind?_of_holds (evalPackage_holds installed)
        (by simp [answerPackage, providerVocabulary])
    by_cases asks : operation.declaration.key = .ofKind kind.key .query
    · have found : (answerPackage types functions operations handles openings kind com opening
          same item length).body? operation.declaration.key =
          some (queryBody com opening same item length handles openings
            (providerState com opening handles openings)) := by
        simp [Package.body?, answerPackage, asks]
      obtain ⟨name, asked, position, below, written, typed, arguments⟩ :=
        vectorQuery_asked (vectorShape shaped) declared operation asks
      rw [packageStep_body found, arguments]
      have run := queryBody_answers (I := I) agree
        ⟨environment.families ++ operation.statics.families, environment.slots,
          environment.packages⟩
        ([] ++ operation.naturals) [] same compares com evaluated opening item length
        ⟨asked, below⟩ (providerState com opening handles openings) state kind.key [] [] name
      refine Eq.trans ?_ (congrArg (· >>= _) run.symm)
      simp only [typedAnswers, StateT.run_mk, asks, ↓reduceIte, typed, written, askedOf]
      cases stateAnswer agree state name asked with
      | none =>
        simp only [replied, answered]
        rw [map_eq_bind_pure_comp, exit_bind]
        exact (exit_bind _ _).symm
      | some answer =>
        simp only [replied, answered, Functor.map_map]
        exact (pure_bind _ _).symm
    · have absent : (answerPackage types functions operations handles openings kind com opening
          same item length).body? operation.declaration.key = none := by
        simp only [Package.body?, answerPackage]
        simp [Ne.symm asks]
      rw [packageStep_absent absent]
      simp only [typedAnswers, StateT.run_mk, asks, ↓reduceIte]
      rfl

end Law

/-! ## The packages of the verifier in hand -/

section Installed

variable {v : Vocabulary} (I : Interpretation v) (code : CommitmentCode)

/-- The receipt that the verifier in hand is built over is installed where the interpretation's
vocabulary holds the provider's. -/
theorem receiptOf_installed (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl)
    (held : v.holds (providerVocabulary vocabulary.types code.vocabulary.functions
      code.vocabulary.operations kind) = true) :
    ∃ handler, packageMeaning I (receiptOf code vocabulary handles openings kind) [] [] =
      .ok handler :=
  evalPackage_installed (package := receiptPackage vocabulary.types code.vocabulary.functions
    code.vocabulary.operations handles openings kind code.com code.opening) ⟨[], [], []⟩ held
    rfl rfl

/-- The answers that the verifier in hand is built over are installed where the
interpretation's vocabulary holds the provider's. -/
theorem answersOf_installed (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl)
    (item : Ty) (length : Nat)
    (held : v.holds (providerVocabulary vocabulary.types code.vocabulary.functions
      code.vocabulary.operations kind) = true) :
    ∃ handler, packageMeaning I (answersOf code vocabulary handles openings kind item length)
      [] [] = .ok handler :=
  evalPackage_installed (package := answerPackage vocabulary.types code.vocabulary.functions
    code.vocabulary.operations handles openings kind code.com code.opening code.same item
    length) ⟨[], [], []⟩ held rfl rfl

end Installed

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The receipt of the verifier in hand is the receipt on typed states**, at a share of a
commitment: the typed receipt simulates the package that the verifier in hand is built over,
installed as its meaning installs it. -/
theorem CommitmentShare.receiptSimulates (share : CommitmentShare a code C label)
    (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl)
    {handler : QueryImpl.Stateful (signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation) (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (receiptOf code vocabulary handles openings kind) [] [] = .ok handler) :
    Simulates (underPackage a.library.interpretation handler)
      (typedReceipt (comG := share.comG) kind.key)
      (fun state => encode a.library.interpretation.carrier
        (stateG share.comG share.itemG share.more handles openings) state.val) :=
  Provider.receiptSimulates ⟨[], [], []⟩ code.com share.com_eval vocabulary.types
    code.vocabulary.functions code.vocabulary.operations kind code.opening installed

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The answers of the verifier in hand are the answers on typed states**, at a share of a
commitment and a kind of fixed vectors: the typed answers, where two commitments agree as they
read as the same commitment of the theory, simulate the package that the verifier in hand is
built over, installed as its meaning installs it. -/
theorem CommitmentShare.answersSimulates (share : CommitmentShare a code C label)
    (vocabulary : Vocabulary) (handles openings : Nat) (kind : KindDecl) (item : Ty)
    (length : Nat) (shaped : vectorKind? kind = some (item, length))
    {handler : QueryImpl.Stateful (signature a.library.interpretation)
      (Demonstrandum.operations a.library.interpretation) (Val a.library.interpretation.carrier)}
    (installed : packageMeaning a.library.interpretation
      (answersOf code vocabulary handles openings kind item length) [] [] = .ok handler) :
    Simulates (underPackage a.library.interpretation handler)
      (typedAnswers (itemG := share.itemG) share.agree kind.key)
      (encode a.library.interpretation.carrier
        (stateG share.comG share.itemG share.more handles openings)) :=
  Provider.answersSimulates ⟨[], [], []⟩ code.com share.com_eval share.agree code.same
    share.same_law vocabulary.types code.vocabulary.functions code.vocabulary.operations kind
    code.opening item length shaped installed

end Share

end

end QuodLibrary.Provider
