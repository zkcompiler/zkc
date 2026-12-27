module

public import Quod.Datum.Commitment
public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Bridge.Line.HeardValues
public import Demonstrandum.Bridge.Program.Speaking
public import Demonstrandum.Bridge.World.Simulates
public import Demonstrandum.Theory.Opening.Acceptance
public import Demonstrandum.Theory.Opening.Prover

/-!
# The grounds of a deployment and the two handlers of the commitments

The theory speaks of commitments, evidence and what the prover keeps as types at each label. A
deployment's uses give the first two as ground types (`Grounds`, `groundsOf`), and what a prover
runs of each use gives the third (`keptOf`), which no law of the verifier's side names. The payloads
that the prover commits are those at a served label (`SentOf`), and the rules of the verifier's side
restrict to them (`sentRules`).
An occurrence's chunk is the pair of the answer and the evidence, in the format of the
repository (`occurrenceFormat`).

The verifier's side is a handler on the theory's table of commitments (`checking`): the
`receive` of a kind hears a commitment and makes the next handle, and the `query` of a kind
hears an occurrence at a handle and checks it with a test; the line's own operations are
performed, and the others are answered by fixed functions (`settling`): a process to which the
fixed functions give a value settles to it (`settling_of_fixed`), and settling reads no fixed
function at an operation of the interaction (`quieted`, `settling_quieted`). A commitment owes, at a
use, that its check is the test (`CheckShare`). The prover's side is a handler on a table of
what is held (`committing`): the `send` of a kind commits the payload and says the commitment,
and the `query` says the answer and the evidence; a commitment owes that its programs are those
of its code and of the theory's prover (`CommitShare`, `Commits`). The speaking group's program
at names says payloads as oracle messages (`speakingNames`).

Settling leaves an end, a result and the line's operations as they are
(`CheckedEffects.settles_line`), and a `receive` heard from chunks reads one value
(`Checking.receive_ends`). A process that performs only what a stage of kinds may perform settles,
after checking, to the line's operations alone (`CheckedEffects.remaining`).

SKELETON: real.
-/

@[expose] public section

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp


variable {v : Vocabulary} (I : Interpretation v)

/-! ## The types of the theory at a deployment -/

/-- The ground types of what the commitments give at each label, and the labels that a commitment
serves. -/
structure Grounds where
  /-- The ground type of a commitment at a label. -/
  com : OracleLabel → GroundTy
  /-- The ground type of the evidence at a label. -/
  evidence : OracleLabel → GroundTy
  /-- Whether a commitment serves a label. -/
  serves : OracleLabel → Bool

/-- A commitment at a label, a value of its ground type. -/
abbrev ComOf (g : Grounds) (label : OracleLabel) : Type := El I.carrier (g.com label)
/-- The evidence of an occurrence at a label, a value of its ground type. -/
abbrev EvidenceOf (g : Grounds) (label : OracleLabel) : Type := El I.carrier (g.evidence label)
/-- What the prover keeps of a payload at a label, a value of the ground type that is kept
there. -/
abbrev KeptOf (keeps : OracleLabel → GroundTy) (label : OracleLabel) : Type :=
  El I.carrier (keeps label)

/-- **The payloads that are committed**: those at a label that a commitment serves. The label alone
gives the type of a payload, and that it is served is evidence on the value, as admission is on a
`QueryPosition`. The prover's side is over these: a commit is total, and at a label that nothing
serves there is a payload of the kind and no commitment to give for it. -/
abbrev SentOf (g : Grounds) (label : OracleLabel) : Type :=
  { _payload : PayloadOf I label // g.serves label = true }

/-- The use that serves a label: of its kind, at no type and at as many naturals as the kind has. -/
def useAt? (uses : List Use) (label : OracleLabel) : Option Use :=
  uses.find? fun use => decide (use.kind.key = label.kind) && label.types.isEmpty &&
    label.naturals.length == use.kind.statics.naturals

/-- **The ground types that a list of uses gives.** At a label that no use serves, the commitment
and the evidence have the empty type: no such message is heard and no such occurrence exists. So the
theory is used at all labels, with no list of the served ones. -/
def groundsOf (uses : List Use) : Grounds :=
  let at_ (which : Use → Ty) (label : OracleLabel) : GroundTy :=
    match useAt? uses label with
    | some use => (which use).eval label.naturals [] []
    | none => .variant []
  ⟨at_ (·.code.com), at_ (·.code.evidence), fun label => (useAt? uses label).isSome⟩

/-- **The ground types of what a prover keeps**, given what it runs of the commitment of each use.
At a label that no use serves the type is empty, as that of a commitment is. -/
def keptOf (uses : List Use) (runs : Use → CommittingCode) (label : OracleLabel) : GroundTy :=
  match useAt? uses label with
  | some use => (runs use).kept.eval label.naturals [] []
  | none => .variant []

/-- Where there is a commitment, the label is served. -/
def Grounds.Only (g : Grounds) : Prop := ∀ label, ComOf I g label → g.serves label = true

/-- The ground types of a list of uses have a commitment only at a label that a use serves. -/
theorem groundsOf_only (uses : List Use) : (groundsOf uses).Only I := by
  intro label com
  unfold ComOf groundsOf at com
  unfold groundsOf
  dsimp only at com ⊢
  cases found : useAt? uses label with
  | some use => rfl
  | none => rw [found] at com; exact nomatch com

/-- **The rules of the verifier's side, at the payloads that are committed**: the same check and the
same reads. So one commitment has one record of rules, over all payloads for soundness and over the
committed ones for the prover. -/
def sentRules {ι : Type} {prim : OracleSpec.{0, 0} ι} {g : Grounds} (only : g.Only I)
    (P : Opening.Rules prim (ComOf I g) (PayloadOf I) (QueryPosition I) (AnswerOf I)
      (EvidenceOf I g)) :
    Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
      (EvidenceOf I g) where
  read label payload := P.read label payload.val
  holding label := match P.holding label with
    | .extracts extract => .extracts fun com log => ⟨extract com log, only label com⟩
    | .binds => .binds
  check := P.check

/-- The type of an occurrence's chunk: `Use.occurrence` at a label. -/
def Grounds.occurrence (g : Grounds) (label : OracleLabel) : GroundTy :=
  .tuple [label.answer v, g.evidence label]

/-- **The format of an occurrence is the repository's format of the pair.** -/
def occurrenceFormat (profile : Nat) (g : Grounds)
    (exact : ∀ label (value : El I.carrier (g.occurrence (v := v) label)),
      chunkReader I profile _ (writeValue I.formats profile _ value) = some value) :
    Opening.Format (List UInt8) (AnswerOf I) (EvidenceOf I g) where
  read label chunk := (chunkReader I profile (g.occurrence (v := v) label) chunk).map
    fun pair => (pair.1, pair.2.1)
  write label pair := writeValue I.formats profile (g.occurrence (v := v) label)
    (pair.1, pair.2, ())
  roundtrip label pair := congrArg (Option.map fun read => (read.1, read.2.1))
    (exact label (pair.1, pair.2, ()))

/-- One occurrence as the theory records it. -/
abbrev Occurrence (g : Grounds) :=
  Opening.Assertion (ComOf I g) (QueryPosition I) (AnswerOf I) (EvidenceOf I g)

/-- The chunk of a message heard. -/
def wireOf (profile : Nat) (g : Grounds) :
    Heard (List UInt8) OracleLabel (ComOf I g) → List UInt8
  | .plain chunk => chunk
  | .oracle label com => writeValue I.formats profile (g.com label) com

/-- What the line can say: a type that has a value is one of `send` and of `receive`. -/
def Sayable (type : GroundTy) : Prop :=
  Nonempty (El I.carrier type) →
    admits v Core.send [] [type] = true ∧ admits v Core.receive [] [type] = true

/-- **What the types of a deployment satisfy at a profile**, decided at a deployment: they are said
by the line, and a commitment is read back from its bytes. -/
structure Grounds.Said (g : Grounds) (profile : Nat) : Prop where
  /-- A commitment at every label is said by the line. -/
  com : ∀ label, Sayable I (g.com label)
  /-- An occurrence at every label is said by the line. -/
  occurrence : ∀ label, Sayable I (g.occurrence (v := v) label)
  /-- A commitment written at the profile is read back from its bytes. -/
  written : ∀ label (com : ComOf I g label),
    chunkReader I profile _ (writeValue I.formats profile _ com) = some com

/-! ## The operations of the line, at a type -/

/-- The line's `send` at a type: the value is said, and a type that `send` does not admit
ends the process. -/
def sendAt (type : GroundTy) (value : El I.carrier type) : Process I Unit :=
  match Operation.ofValues I Core.send.key [] [type] [encode I.carrier type value] with
  | .ok operation => (fun _ => ()) <$> perform operation
  | .error which => exit which

/-- The line's `receive` at a type: the value heard, decoded at the type; a type that
`receive` does not admit ends the process. -/
def receiveAt (type : GroundTy) : Process I (El I.carrier type) :=
  match Operation.ofValues I Core.receive.key [] [type] [] with
  | .ok operation => (encode I.carrier _ <$> perform operation) >>= fun value =>
      orEnd (inScope (decode I.carrier type value))
  | .error which => exit which

/-- The operations of the interaction kept, every other one answered by fixed functions. -/
def settling (fixed : (operation : Operation I) → Option (El I.carrier operation.reply)) :
    QueryImpl (signature I) (Process I) :=
  ⟨fun
    | .inl operation =>
      if Core.isInteraction operation.declaration.key then perform operation
      else match fixed operation with
        | some reply => pure reply
        | none => exit .fault
    | .inr which => (liftM ((signature I).query (.inr which)) : Process I (control.Range which))⟩

/-! ## The verifier's side, first layer: the handler that checks at the query -/

/-- **The handler that hears and checks**, on the theory's table of commitments. -/
def checking (g : Grounds) (test : Occurrence I g → Process I Bool) :
    QueryImpl (signature I) (StateT (Handles OracleLabel (ComOf I g)) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun table =>
      match operation.declaration.key with
      | .ofKind kind .receive => do
        let com ← receiveAt I (g.com (operation.label kind))
        let handle ← orEnd (inScope (decode I.carrier operation.reply
          (.handle kind operation.naturals operation.types table.length)))
        pure (handle, table ++ [⟨operation.label kind, com⟩])
      | .ofKind _ .query =>
        match operation.query? with
        | none => exit .fault
        | some (⟨label, name, index⟩ : OracleQuery I) =>
          match table[name]? with
          | none => exit .reject
          | some ⟨found, com⟩ =>
            if same : found = label then do
              let pair ← receiveAt I (g.occurrence (v := v) label)
              if ← test ⟨label, same ▸ com, index, pair.1, pair.2.1⟩ then
                let reply ← orEnd (inScope (decode I.carrier operation.reply
                  (encode I.carrier (label.answer v) pair.1)))
                pure (reply, table)
              else exit .reject
            else exit .reject
      | _ => (·, table) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- **The hearing of chunks of a program of the stage under that handler**, at fixed functions. -/
def checkedHearing (profile : Nat) (g : Grounds) (test : Occurrence I g → Process I Bool)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    {α : Type} (program : Process I α) (table : Handles OracleLabel (ComOf I g)) :
    Hearing (List UInt8) (CoinTypeOf v) (CoinOf I) (α × Handles OracleLabel (ComOf I g)) :=
  hearingOfBy I (chunkReader I profile)
    (simulateQ (settling I fixed) ((simulateQ (checking I g test) program).run table))

/-- The test at the fixed functions decides a condition: the law of a commitment's CHECK. -/
def Tests (g : Grounds) (test : Occurrence I g → Process I Bool)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (valid : Occurrence I g → Prop) [DecidablePred valid] : Prop :=
  ∀ occurrence, simulateQ (settling I fixed) (test occurrence) = pure (decide (valid occurrence))

/-! ## Second layer: the package of code is the handler -/

/-- The table of the interpreter that a table of the theory is. -/
def tableOf {held : OracleLabel → GroundTy}
    (table : Handles OracleLabel fun label => El I.carrier (held label)) : HeldTable I :=
  table.map fun entry => (entry.1, encode I.carrier _ entry.2)

/-- **The setup values of a list of uses**, one for each at the type that its code takes. A law of
the code is at one claim, so at one value of each setup; the rules, the test and the prover's
programs are those at these values. -/
abbrev SetupsOf (uses : List Use) : Type :=
  ElAll I.carrier (uses.map fun use => use.code.setup.eval [] [] [])

/-- The one parameter of the packages, as code has it. -/
def setupsValue {uses : List Use} (setups : SetupsOf I uses) : Val I.carrier :=
  .tuple (encodeAll I.carrier _ setups)

/-- Each use with its setup value. -/
def withSetups {uses : List Use} (setups : SetupsOf I uses) : List (Use × Val I.carrier) :=
  uses.zip (encodeAll I.carrier _ setups)

/-- **What a commitment owes at a use, the verifier's side**: its check at the setup and at values
is the test. Nothing here is about a package, a line, a program or a number of handles. -/
def CheckShare (g : Grounds) (test : Occurrence I g → Process I Bool) (use : Use)
    (setup : Val I.carrier) : Prop :=
  ∀ (occurrence : Occurrence I g), occurrence.1.kind = use.kind.key →
    meaning I use.code.check occurrence.1.naturals
        [setup, encode I.carrier _ occurrence.2.1, encode I.carrier _ occurrence.2.2.1.val,
          encode I.carrier _ occurrence.2.2.2.1, encode I.carrier _ occurrence.2.2.2.2] =
      Val.bool <$> test occurrence

/-! ## The prover's side, first layer -/

/-- What is held of a handle: the payload and what is kept of it. -/
abbrev SavedOf (g : Grounds) (keeps : OracleLabel → GroundTy) (label : OracleLabel) : Type :=
  SentOf I g label × KeptOf I keeps label

/-- The two programs of a commitment, on typed values, at the labels that are served. -/
structure Programs (g : Grounds) (keeps : OracleLabel → GroundTy) where
  /-- COMMIT: a payload gives a commitment and what is kept of it. -/
  commit : ∀ label, SentOf I g label → Process I (ComOf I g label × KeptOf I keeps label)
  /-- PRESENT: a payload, what was kept and a position give the evidence. -/
  present : ∀ label, SentOf I g label → KeptOf I keeps label → QueryPosition I label →
    Process I (EvidenceOf I g label)

/-- A value of the kind's payload at a label that is served. -/
def sent? (g : Grounds) (label : OracleLabel) (value : Val I.carrier) : Option (SentOf I g label) :=
  if served : g.serves label = true then
    (decode I.carrier (label.payload v) value).map (⟨·, served⟩)
  else none

/-- **The handler that commits and presents**, on a table of what is held. A message at a label that
nothing serves is a fault: under the checked package there is none. -/
def committing (g : Grounds) {keeps : OracleLabel → GroundTy} (programs : Programs I g keeps) :
    QueryImpl (signature I) (StateT (Handles OracleLabel (SavedOf I g keeps)) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun table =>
      match operation.declaration.key with
      | .ofKind kind .send => do
        let label := operation.label kind
        let payload ← match encodeAll I.carrier _ operation.arguments with
          | [value] => orEnd (inScope (sent? I g label value))
          | _ => exit .fault
        let made ← programs.commit label payload
        sendAt I (g.com label) made.1
        let handle ← orEnd (inScope (decode I.carrier operation.reply
          (.handle kind operation.naturals operation.types table.length)))
        pure (handle, table ++ [⟨label, payload, made.2⟩])
      | .ofKind _ .query =>
        match operation.query? with
        | none => exit .fault
        | some (⟨label, name, index⟩ : OracleQuery I) =>
          match table[name]? with
          | none => exit .reject
          | some ⟨found, held⟩ =>
            if same : found = label then do
              let held : SavedOf I g keeps label := same ▸ held
              let answer := I.read label held.1.val index
              let evidence ← programs.present label held.1 held.2 index
              sendAt I (g.occurrence (v := v) label) (answer, evidence, ())
              let reply ← orEnd (inScope (decode I.carrier operation.reply
                (encode I.carrier (label.answer v) answer)))
              pure (reply, table)
            else exit .reject
      | _ => (·, table) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- **The speaking group's program at names**, for every kind: `send` of a kind says the payload,
where the label is served, `send` and `getCoin` are the wire, every other operation is its own. The
state counts handles. -/
def speakingNames (g : Grounds) (profile : Nat) :
    QueryImpl (signature I) (StateT Nat (Speaking (signature I)
      (Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I g))) (CoinOf I))) :=
  ⟨fun
    | .inl operation => StateT.mk fun count =>
      match operation.declaration.key with
      | .ofKind kind .send =>
        match encodeAll I.carrier _ operation.arguments with
        | [value] =>
          match sent? I g (operation.label kind) value,
              decode I.carrier operation.reply
                (.handle kind operation.naturals operation.types count) with
          | some payload, some handle =>
            Speaking.say (.oracle (operation.label kind) ((), payload)) >>= fun _ =>
              pure (handle, count + 1)
          | _, _ => leave I .fault
        | _ => leave I .fault
      | _ =>
        if operation.declaration.key = Core.send.key then
          match sentChunk I profile operation, decode I.carrier operation.reply (.tuple []) with
          | some chunk, some reply => Speaking.say (.plain chunk) >>= fun _ => pure (reply, count)
          | _, _ => leave I .fault
        else if operation.declaration.key = Core.getCoin.key then
          if coin : GroundTy.isCoin v.coinType operation.reply = true then
            (·, count) <$> Speaking.await (⟨operation.reply, coin⟩ : CoinTypeOf v)
          else leave I .reject
        else (·, count) <$> Speaking.asking (perform operation)
    | .inr which => StateT.mk fun _ => leave I which⟩

/-- What a program under the line says, at chunks: the same reading with no kind. -/
def speakingChunks (profile : Nat) :
    QueryImpl (signature I) (Speaking (signature I) (List UInt8) (CoinOf I)) :=
  ⟨fun
    | .inl operation =>
      if operation.declaration.key = Core.send.key then
        match sentChunk I profile operation, decode I.carrier operation.reply (.tuple []) with
        | some chunk, some reply => Speaking.say chunk >>= fun _ => pure reply
        | _, _ => leave I .fault
      else if operation.declaration.key = Core.getCoin.key then
        if coin : GroundTy.isCoin v.coinType operation.reply = true then
          Speaking.await (⟨operation.reply, coin⟩ : CoinTypeOf v)
        else leave I .reject
      else Speaking.asking (perform operation)
    | .inr which => leave I which⟩

/-- An operation of the speaking group itself: no interaction, and no operation of a kind. -/
def Apart (key : OperationKey) : Bool :=
  !Core.isInteraction key && match key with | .ofKind _ _ => false | .declared _ => true

/-- Fixed functions on the whole signature, with no value at an end. -/
def fixedAll (fixed : (operation : Operation I) → Option (El I.carrier operation.reply)) :
    QueryImpl (signature I) Option :=
  ⟨fun | .inl operation => fixed operation | .inr _ => none⟩

section Settled

variable {I}
  {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}

/-- A process to which fixed functions give a value settles to the value, where they give nothing
at an operation of the interaction. -/
theorem settling_of_fixed {α : Type}
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none)
    (process : Process I α) (value : α)
    (given : simulateQ (fixedAll I fixed) process = some value) :
    simulateQ (settling I fixed) process = pure value := by
  induction process using OracleComp.inductionOn with
  | pure result =>
    rw [simulateQ_pure] at given ⊢
    exact congrArg pure (Option.some.inj given)
  | query_bind node next ih =>
    rw [simulateQ_query_bind] at given ⊢
    cases node with
    | inr which =>
      change Option.none.bind _ = some value at given
      cases given
    | inl operation =>
      change (fixed operation).bind (fun reply => simulateQ (fixedAll I fixed) (next reply)) =
        some value at given
      change (settling I fixed (.inl operation) >>= fun reply =>
        simulateQ (settling I fixed) (next reply)) = pure value
      cases answered : fixed operation with
      | none =>
        rw [answered] at given
        cases given
      | some reply =>
        rw [answered] at given
        have plain : Core.isInteraction operation.declaration.key = false := by
          by_contra interacts
          rw [quiet operation (Bool.eq_true_of_not_eq_false interacts)] at answered
          cases answered
        have here : settling I fixed (.inl operation) = pure reply := by
          simp only [settling, plain, answered]
          rfl
        rw [here]
        exact (pure_bind (m := Process I) reply fun reply =>
          simulateQ (settling I fixed) (next reply)).trans (ih reply given)

/-- Fixed functions with nothing at an operation of the interaction. -/
def quieted (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (operation : Operation I) : Option (El I.carrier operation.reply) :=
  if Core.isInteraction operation.declaration.key then none else fixed operation

/-- The handler that settles reads no fixed function at an operation of the interaction. -/
theorem settling_quieted
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply)) :
    settling I (quieted fixed) = settling I fixed := by
  apply QueryImpl.ext
  rintro (operation | which)
  · change (if Core.isInteraction operation.declaration.key then perform operation else _) =
      (if Core.isInteraction operation.declaration.key then perform operation else _)
    cases plain : Core.isInteraction operation.declaration.key with
    | true => rfl
    | false =>
      have unchanged : quieted fixed operation = fixed operation := by
        unfold quieted
        exact ite_eq_right (by rw [plain]; simp)
      rw [unchanged]
  · rfl

end Settled

/-- **The code's two programs are the theory's prover**: the laws of a commitment's COMMIT and
PRESENT, with what is kept in the code's own type. -/
structure Commits {ι : Type} {prim : OracleSpec.{0, 0} ι} (g : Grounds)
    {keeps : OracleLabel → GroundTy} (programs : Programs I g keeps)
    (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
    (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf I keeps label)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl prim Id) : Prop where
  /-- The fixed answers give nothing at an operation of the interaction. -/
  quiet : ∀ operation, Core.isInteraction operation.declaration.key = true → fixed operation = none
  /-- COMMIT under the fixed answers is the prover's commitment, with what it keeps in the code's
  type. -/
  commit : ∀ label payload, simulateQ (fixedAll I fixed) (programs.commit label payload) =
    let made := (simulateQ answers (A.commit label payload)).run
    some (made.1, keptAs label payload.property made.2)
  /-- PRESENT under the fixed answers is the prover's evidence. -/
  present : ∀ label payload kept index,
    simulateQ (fixedAll I fixed) (programs.present label payload
      (keptAs label payload.property kept) index) =
      some (simulateQ answers (A.present label payload kept index)).run

section Speak

variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {g : Grounds} {keeps : OracleLabel → GroundTy}
  (P : Opening.Rules prim (ComOf I g) (SentOf I g) (QueryPosition I) (AnswerOf I)
    (EvidenceOf I g))
  (A : Opening.Prover prim (ComOf I g) (SentOf I g) (QueryPosition I) (EvidenceOf I g))
  (keptAs : ∀ label, g.serves label = true → A.Kept label → KeptOf I keeps label)

/-- The table of the code that a table of the theory's prover is. -/
def heldOf (table : Handles OracleLabel A.Saved) : Handles OracleLabel (SavedOf I g keeps) :=
  Handles.mapHandle (fun label (saved : A.Saved label) =>
    (saved.2.1, keptAs label saved.2.1.property saved.2.2)) table

end Speak

/-- **What a commitment owes at a use, the prover's side**: of what a prover runs of it, at its
setup and at the labels that are served. -/
structure CommitShare (g : Grounds) {keeps : OracleLabel → GroundTy} (programs : Programs I g keeps)
    (use : CommittingUse) (setup : Val I.carrier) : Prop where
  /-- The use's COMMIT at a served label of its kind is the program's, on encoded values. -/
  commit : ∀ label (payload : SentOf I g label), label.kind = use.kind.key →
    meaning I use.committing.commit label.naturals
        [setup, encode I.carrier (label.payload v) payload.val] =
      (fun made => Val.tuple [encode I.carrier _ made.1, encode I.carrier _ made.2]) <$>
        programs.commit label payload
  /-- The use's PRESENT at a served label of its kind is the program's, on encoded values. -/
  present : ∀ label (payload : SentOf I g label) kept (index : QueryPosition I label),
    label.kind = use.kind.key →
    meaning I use.committing.present label.naturals
        [setup, encode I.carrier (label.payload v) payload.val,
          encode I.carrier _ kept, encode I.carrier _ index.val] =
      encode I.carrier _ <$> programs.present label payload kept index

/-- What the code holds of a handle, as the pair of code. -/
def heldTable {g : Grounds} {keeps : OracleLabel → GroundTy}
    (table : Handles OracleLabel (SavedOf I g keeps)) : HeldTable I :=
  table.map fun entry =>
    (entry.1, .tuple [encode I.carrier _ entry.2.1.val, encode I.carrier _ entry.2.2])


end Demonstrandum.Opening

/-! ## Which effects remain after checking and settling -/

namespace Demonstrandum.Opening.CheckedEffects

open Quod.Datum Demonstrandum OracleSpec OracleComp

/-- The operations of the interaction that the line performs: the coin and `receive`. -/
abbrev keys := [Core.coin.key, Core.receive.key]

/-- What a stage of kinds may perform: the line's operations, and the `receive` and the
`query` of each kind. -/
def allowed (ks : List Key) := keys ++ ks.map (.ofKind · .receive) ++ ks.map (.ofKind · .query)

variable {v : Vocabulary} {I : Interpretation v} {α : Type}
  (fixed : (op : Operation I) → Option (El I.carrier op.reply))

/-- Settling an end gives the same end. -/
theorem settles_end (which : Ending) :
    simulateQ (settling I fixed) (exit which : Process I α) = exit which := by
  simp only [exit, simulateQ_bind]
  congr 1
  funext x
  exact nomatch x

/-- Settling a result or an end gives the same. -/
theorem settles_result (out : Except Ending α) :
    simulateQ (settling I fixed) (orEnd out) = orEnd out := by
  cases out
  · exact settles_end _ _
  · exact simulateQ_pure _ _

/-- An operation of the line is performed as it is under settling. -/
theorem settles_line (op : Operation I) (mem : op.declaration.key ∈ keys) :
    simulateQ (settling I fixed) (perform op) = perform op := by
  have h : Core.isInteraction op.declaration.key = true := by
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h <;> rw [h] <;> rfl
  refine Eq.trans (simulateQ_spec_query (settling I fixed) (.inl op)) ?_
  simp only [settling]
  exact ite_eq_left h

/-- The line's `receive` at a type is unchanged by settling, and performs the line's
operations only. -/
theorem receives (t : GroundTy) :
    simulateQ (settling I fixed) (receiveAt I t) = receiveAt I t ∧
    Effects.Only keys (receiveAt I t) := by
  unfold receiveAt
  split
  next op eq =>
    have mem : op.declaration.key ∈ keys := by
      rw [Effects.actualKey eq]; exact .tail _ (.head _)
    constructor
    · simp only [simulateQ_bind, simulateQ_map, settles_line fixed op mem, settles_result]
    · apply Effects.Only.bind
      · apply Effects.Only.map; exact ⟨mem, fun _ => trivial⟩
      · exact fun _ => .orEnd
  next => exact ⟨settles_end fixed _, .exit⟩

variable {g : Grounds} {test : Occurrence I g → Process I Bool} {valid : Occurrence I g → Prop}
  [DecidablePred valid] (tests : Tests I g test fixed valid)
  {ks : List Key}

include tests in
/-- **A checked operation that a stage of kinds may perform settles to the line's operations**: at
a table, the checking handler's step at an operation of the line, or at the `receive` or the
`query` of a kind, performs under settling only the coin and the line's `receive`. -/
theorem response (op : Operation I) (mem : op.declaration.key ∈ allowed ks)
    (table : Handles OracleLabel (ComOf I g)) :
    Effects.Only keys (simulateQ (settling I fixed)
      ((checking I g test (.inl op)).run table)) := by
  simp only [checking, StateT.run_mk]
  simp only [allowed, List.mem_append, List.mem_map] at mem
  rcases mem with (h | ⟨k, _, h⟩) | ⟨k, _, h⟩
  · have eq : op.declaration.key = Core.coin.key ∨ op.declaration.key = Core.receive.key := by
      simpa only [keys, List.mem_cons, List.not_mem_nil, or_false] using h
    have bound : Effects.Only keys
        (simulateQ (settling I fixed) ((·,table) <$> perform op)) := by
      rw [simulateQ_map, settles_line fixed op h]
      apply Effects.Only.map
      exact ⟨h, fun _ => trivial⟩
    rcases eq with eq | eq <;> rw [eq] <;> exact bound
  · rw [← h]
    simp only [simulateQ_bind, (receives fixed _).1, settles_result, simulateQ_pure]
    exact (receives fixed _).2.bind fun _ => Effects.Only.orEnd.bind fun _ => .done
  · rw [← h]
    dsimp only
    split
    · rw [settles_end]; exact .exit
    · split
      · rw [settles_end]; exact .exit
      · split
        · simp only [simulateQ_bind, (receives fixed _).1, tests _, pure_bind]
          apply (receives fixed _).2.bind
          intro pair
          split
          · simp only [simulateQ_bind, settles_result, simulateQ_pure]
            exact Effects.Only.orEnd.bind fun _ => .done
          · rw [settles_end]; exact .exit
        · rw [settles_end]; exact .exit

include tests in
/-- **A process of a stage of kinds settles, after checking, to the line's operations**: where a
process performs only what a stage of the kinds may perform, its run through the checking handler
at any table performs under settling only the coin and the line's `receive`. -/
theorem remaining (p : Process I α) (only : Effects.Only (allowed ks) p)
    (table : Handles OracleLabel (ComOf I g)) :
    Effects.Only keys (simulateQ (settling I fixed)
      ((simulateQ (checking I g test) p).run table)) := by
  induction p using OracleComp.inductionOn generalizing table with
  | pure => simp only [simulateQ_pure, StateT.run_pure]; exact .done
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind]
    cases q with
    | inl op =>
      exact (response fixed tests op only.1 table).bind fun out =>
        ih out.1 (only.2 out.1) out.2
    | inr e =>
      change Effects.Only keys (simulateQ _ ((liftM (liftM ((signature I).query (.inr e)) :
        Process I (control.Range e)) : StateT _ (Process I) _).run table) >>= _)
      rw [StateT.run_monadLift, simulateQ_bind, bind_assoc]
      exact trivial

end Demonstrandum.Opening.CheckedEffects

/-! ## Reading one typed occurrence through the actual operation -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α β : Type}

/-- Where `receive` admits the type, the line's `receive` is the operation of the code that
hears at it. -/
theorem receive_known {t : GroundTy} (admitted : admits v Core.receive [] [t] = true) :
    receiveAt I t = perform (Binders.receiveAt I t admitted) := by
  have ok : Operation.ofValues I Core.receive.key [] [t] [] =
      .ok (Binders.receiveAt I t admitted) := by
    have found : v.operationInScope? Core.receive.key = some Core.receive := rfl
    unfold Operation.ofValues
    simp only [found, admitted, ↓reduceDIte]
    rfl
  unfold receiveAt
  rw [ok]
  simp only [bind_map_left]
  change (perform (Binders.receiveAt I t admitted) >>= fun x =>
    orEnd (inScope (decode I.carrier t (encode I.carrier t x)))) = _
  refine Eq.trans ?_ (bind_pure (perform (Binders.receiveAt I t admitted)))
  apply bind_congr
  intro x
  rw [decode_encode I.carrier t x]
  rfl

/-- Where `receive` does not admit the type, the line's `receive` is a fault. -/
theorem receive_missing {t : GroundTy} (no : admits v Core.receive [] [t] ≠ true) :
    receiveAt I t = exit .fault := by
  have found : v.operationInScope? Core.receive.key = some Core.receive := rfl
  unfold receiveAt Operation.ofValues
  simp only [found, no, Bool.false_eq_true, ↓reduceDIte]

/-- A `receive` at a type and the rest is the hearing of code at the type. -/
theorem receive_then {t : GroundTy} (k : El I.carrier t → Process I α) :
    receiveAt I t >>= k = Binders.hearAt I t k := by
  by_cases admitted : admits v Core.receive [] [t] = true
  · rw [receive_known admitted, Binders.hearAt_admitted admitted]
    rfl
  · rw [receive_missing admitted, Binders.hearAt_refused admitted, exit_bind]

/-- A hearing that rejects reaches no value on any path. -/
theorem never (path : Path β (CoinTypeOf v) (CoinOf I)) (out : α) :
    (Hearing.reject.advance path) ≠ some (.done out) := by
  cases path with
  | nil => simp [Hearing.advance]
  | cons a _ => cases a <;> simp [Hearing.advance]

/-- A hearing that is a value reaches a value on the empty path only, and that value. -/
theorem returned (x : α) (path : Path β (CoinTypeOf v) (CoinOf I)) (out : α) :
    (Hearing.done x).advance path = some (.done out) ↔ path = [] ∧ x = out := by
  cases path with
  | nil => simp [Hearing.advance]
  | cons a _ => cases a <;> simp [Hearing.advance]

/-- **A `receive` heard from chunks**: where the type is said by the line, the hearing
reaches a value exactly where the path starts with a chunk that reads as a value of the type
and the rest reaches it from that value. -/
theorem receive_ends (profile : Nat) (t : GroundTy) (said : Sayable I t)
    (k : El I.carrier t → Process I α)
    (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    (hearingOfBy I (chunkReader I profile) (receiveAt I t >>= k)).advance path =
        some (.done out) ↔
      ∃ chunk tail value, path = .heard chunk :: tail ∧
        chunkReader I profile t chunk = some value ∧
        (hearingOfBy I (chunkReader I profile) (k value)).advance tail = some (.done out) := by
  rw [receive_then]
  by_cases admitted : admits v Core.receive [] [t] = true
  · rw [hearingOfBy_hearAt _ _ admitted]
    cases path with
    | nil => simp [Hearing.advance]
    | cons a rest =>
      cases a with
      | coin => simp [Hearing.advance]
      | heard chunk =>
        cases read : chunkReader I profile t chunk <;>
          simp [Hearing.advance, read, never]
  · rw [Binders.hearAt_refused admitted, hearingOfBy_exit]
    exact iff_of_false (never _ _) fun ⟨_, _, x, _⟩ => admitted (said ⟨x⟩).2

end Demonstrandum.Opening.Checking

end
