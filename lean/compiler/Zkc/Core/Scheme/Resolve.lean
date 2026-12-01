module

public import Zkc.Core.Scheme.Checks
public import Zkc.Core.Scheme.Deploy.Lookup
public import Zkc.Core.Scheme.Statement

@[expose] public section

/-!
A scheme's declaration resolved against an admitted program, as data.

`Declaration.resolve` checks a declaration against its entry and finds, for every event of the
entry's shape that a line of the scheme reads, the definition of the program that the line
applies there: the suite's encoder of a message that is absorbed and its member for a coin's
law, the layout's members for a message that is written and for a coin that is carried, the
definition that recovers a message, the definition that derives a sample. The result holds them
in tables by slot, each a reference with the signature that was checked, with the order in
which a layout that is read whole reads its values. Nothing in it is a function: a second
reader of the record, such as a back end that writes a verifier, looks nothing up again.

A slot is the keys of the lines that added an event and the site of the program's event that
it was added at. Every entry that the resolution makes is at a slot of the program
(`Slot.ofSite`); what a line adds is at no such slot (`Occurrence.slot_under_line_ne`), so it
is in no table and is never read as the program's event at that site.

`Lines.Data.covers` says that the tables have an entry for every event of the shape that a
line reads, and a `Lines` is the data with that proposition and with the checks that it
passed. The resolution decides it where it makes the record. That a role under its lines then
finds every member that it looks for is not proved here.

The checks are those of the deployment's layers (`deploy`), with the same rules but for one
case that no vocabulary of the tests reaches (a law with operands bound to a definition of
another signature is refused as a missing member here, and for its operands there, where the
member bound to no law is taken), and each lookup is one that a builder of the layers makes. The order is the layers', except under a
layout that recovers a message: the equality of a carried coin is looked up here with its
write and its read, before the check that no type read whole is linear and before the
recoveries, so a declaration that fails two of these is refused here with another rule than
the layers'. Two conditions are
written in another form than the layers', and are not shown equal to theirs: that no type is
linear among the prover's held inputs and among what a layout that is read whole reads (a list
of types here, a tuple's type there), and the types that a recovery reads (the statement's
types by `statementOf` here, by the positions of the verifier's held inputs there). Four
checks are added, each for something that the layers accept and that no role of the scheme
would run or bind (`runsAndBinds`, `findSuiteDeriveBound`): a role that is not online; a guard
of the reason `abort` held by another role than the prover; an input of a derived scheme that
the verifier holds and the prover does not; and a suite that binds a coin's law to a definition
of another signature, where the layers take the member bound to no law in its place. The
first three are a field of the record (`Lines.closed`), checked where the record is given its
propositions. Since a scheme has exactly two online
roles, the first leaves a scheme with a proof no third role; one returns with the lines of an
offline role. Not checked: a computation of a role that calls a function which stops with the reason `abort`
(a function's header says that it can stop, not why).
-/

namespace Zkc.Core

open LayerBuild

section
variable {V : Vocabulary}

/-- A table of a scheme by slot: at a slot and a type, what the scheme holds for it. -/
abbrev SlotTable (V : Vocabulary) (β : V.Ty → Type) : Type :=
  List (Slot × ((τ : V.Ty) × β τ))

/-- The entry of a table at a slot and a type. -/
def SlotTable.find {β : V.Ty → Type} (slot : Slot) (τ : V.Ty) :
    SlotTable V β → Option (β τ)
  | [] => none
  | (s, ⟨σ, b⟩) :: rest =>
      if same : s = slot ∧ σ = τ then some (same.2 ▸ b) else SlotTable.find slot τ rest

/-- The transcript's part of a resolved declaration: the suite's module, the type of its state
and of its units, its start and its absorption, the bytes of the session, the encoder of each
input of the statement in order, the encoder of each message that is absorbed with the
message's kind, and the suite's member for each coin that is derived with the coin's law. -/
structure Lines.Derived (V : Vocabulary) (fns : List (FnHeader V)) where
  suite : ModuleRef
  stateTy : V.Ty
  unitTy : V.Ty
  start : TypedFnRef V fns [bytesTy] [stateTy]
  absorb : TypedFnRef V fns [stateTy, bytesTy, .seq unitTy none] [stateTy]
  session : List Nat
  sessionBytes : ∀ b, b ∈ session → b < 256
  statement : List ((τ : V.Ty) × TypedFnRef V fns [τ] [.seq unitTy none])
  absorbed : SlotTable V fun τ => FlowKind × TypedFnRef V fns [τ] [.seq unitTy none]
  derived : SlotTable V fun τ => V.LawKey × TypedFnRef V fns [stateTy, bytesTy] [τ, stateTy]

/-- **A declaration resolved against an admitted program, as data**: the entry, the prover and
the verifier, the transcript's part when the construction is derived, the layout with the type
of its units, and the tables of the transport and of the samples. `written` has the layout's
members for every message of the prover to the verifier that the proof holds and for every
coin that it carries, at the coin's slot; `compared` the layout's equality for a carried coin;
`wire` what a layout that is read whole reads, in order; `recovered` the definition that
computes a message that the proof omits, from the statement and the values of `wire`; `sampled`
the definition that derives a coin of the prover that nobody hears, from the prover's inputs,
two byte sequences and two naturals. -/
structure Lines.Data (V : Vocabulary) where
  admitted : Admitted V
  declaration : Declaration
  entry : ProtocolHeader V
  callee : Member admitted.program.headers.protocols entry
  prover : Role
  verifier : Role
  apart : prover ≠ verifier
  derived : Option (Lines.Derived V admitted.program.headers.fns)
  layout : Layout
  unitTy : V.Ty
  written : SlotTable V fun τ =>
    TypedFnRef V admitted.program.headers.fns [τ] [.seq unitTy none] ×
      SafeFnRef V admitted.program.headers.fns [.seq unitTy none, .nat] [τ, .nat]
  compared : SlotTable V fun τ => TypedFnRef V admitted.program.headers.fns [τ, τ] [.bool]
  wire : List (Slot × V.Ty)
  recovered : SlotTable V fun τ =>
    SafeFnRef V admitted.program.headers.fns
      (statementOf entry prover verifier ++ wire.map (·.2)) [τ]
  sampled : SlotTable V fun τ =>
    TypedFnRef V admitted.program.headers.fns
      (held prover entry.ins ++ [bytesTy, bytesTy, .nat, .nat]) [τ]

/-- What a proof holds when the layout recovers a message, in the order of the entry's events:
each message of the prover to the verifier that is not recovered, and each coin of the
verifier that the prover hears at a site that the layout carries, by its slot and its type. -/
def wireOf (entry : ProtocolHeader V) (prover verifier : Role) (layout : Layout) :
    List (Slot × V.Ty) :=
  (entry.shape.events [] id).filterMap fun e =>
    match e.cls with
    | .flow _ giver getters =>
        if giver = prover ∧ verifier ∈ getters ∧ (layout.recover.lookup e.site).isNone then
          some (Slot.ofSite e.site, e.τ)
        else none
    | .given (.coin _) owner hearers =>
        if owner = verifier ∧ prover ∈ hearers ∧ e.site ∈ layout.carry then
          some (Slot.ofSite e.site, e.τ)
        else none
    | _ => none

namespace Lines.Data

variable (D : Lines.Data V)

/-- The events of the entry's shape that the lines read, each with whether the transcript of a
derived scheme absorbs it. -/
def events : List (ShapeEvent V × Bool) :=
  match D.derived with
  | some _ => D.entry.shape.eventsWithAbsorb D.prover D.verifier [] id false
  | none => (D.entry.shape.events [] id).map fun e => (e, false)

/-- **The tables have an entry for every event that a line reads**: each message of the prover
to the verifier is written or recovered, and its encoder is there where the transcript absorbs
it; each coin of the verifier that the prover hears has the suite's member of its law, and the
layout's members where it is carried; each coin of the prover that nobody hears has the
definition that derives it, where the scheme declares one; the statement's encoders are at the
statement's types; and `wire` is the shape's order. -/
def covers : Bool :=
  (D.events.all fun e =>
    let slot := Slot.ofSite e.1.site
    match e.1.cls with
    | .flow kind giver getters =>
        if giver = D.prover ∧ D.verifier ∈ getters then
          (if (D.layout.recover.lookup e.1.site).isSome then
              (D.recovered.find slot e.1.τ).isSome
            else (D.written.find slot e.1.τ).isSome) &&
          (match D.derived with
            | some d =>
                !e.2 || (d.absorbed.find slot e.1.τ).any fun found => decide (found.1 = kind)
            | none => true)
        else true
    | .given (.coin law) owner hearers =>
        if owner = D.verifier ∧ D.prover ∈ hearers then
          (match D.derived with
            | some d => (d.derived.find slot e.1.τ).any fun found => decide (found.1 = law)
            | none => true) &&
          (if e.1.site ∈ D.layout.carry then
              (D.written.find slot e.1.τ).isSome && (D.compared.find slot e.1.τ).isSome
            else true)
        else if owner = D.prover ∧ hearers = [] then
          D.declaration.samples.isNone || (D.sampled.find slot e.1.τ).isSome
        else true
    | .given (.request _) _ _ => true) &&
  (match D.derived with
    | some d => decide (d.statement.map (·.1) = statementOf D.entry D.prover D.verifier)
    | none => true) &&
  decide (D.wire = wireOf D.entry D.prover D.verifier D.layout)

end Lines.Data

/-- The roles that hold a guard of the reason `abort` in a shape, through its applications,
each renamed as the events of the shape are. -/
def abortHolders : (rename : Role → Role) → Shape V → List Role
  | _, .nil => []
  | rename, .event _ _ _ rest => abortHolders rename rest
  | rename, .choice _ _ arms rest => armsAbortHolders rename arms ++ abortHolders rename rest
  | rename, .loop _ _ body rest => abortHolders rename body ++ abortHolders rename rest
  | rename, .apply _ _ roles inner rest =>
      abortHolders (fun j => rename (roles.getD j j)) inner ++ abortHolders rename rest
  | rename, .block _ _ body rest => abortHolders rename body ++ abortHolders rename rest
  | rename, .guard _ who why rest =>
      (if why = .abort then who.map rename else []) ++ abortHolders rename rest
  | rename, .attempt _ _ body rest => abortHolders rename body ++ abortHolders rename rest
where
  armsAbortHolders : (rename : Role → Role) → Shapes V → List Role
    | _, .nil => []
    | rename, .cons arm rest => abortHolders rename arm ++ armsAbortHolders rename rest

/-- **What a scheme with a proof runs and binds**, beyond the checks of the deployment's layers:
every role is online, so that the prover and the verifier are all the roles (a role that is
offline or a service would have a part of the protocol that no role of the scheme runs: its
guards, and its computations, which the shape does not show); every guard of the reason `abort`
is the prover's alone (the prover's attempt is what a retry runs again, and another role that
aborts in it stops while the prover goes on); and, with `bound`, no input is the verifier's
alone (the transcript absorbs what both hold, so such an input would decide the verdict and
bind no challenge). The rule of the first that fails, or none. -/
def runsAndBinds (entry : ProtocolHeader V) (declaration : Declaration) (prover verifier : Role)
    (bound : Bool) : Option Rule :=
  if !declaration.kinds.all (· == .online) then some .protocol
  else if (abortHolders id entry.shape).any (· ≠ prover) then some .attempt
  else if bound && entry.ins.any (fun a => decide (verifier ∈ a.holders ∧ prover ∉ a.holders)) then
    some .protocol
  else none

/-- **The lines of a scheme, as a resolved declaration**: the data, that its tables cover the
entry's events, and the checks that it passed: the scope of the retry and of the guards with
the reason `abort`, the sites that the layout carries and recovers, a unit of the layout that
is not linear, and what a scheme with a proof runs and binds (`runsAndBinds`: the two roles
are all the roles, only the prover aborts, and a derived scheme has no input of the verifier
alone). A record made by hand does not skip them. -/
structure Lines (V : Vocabulary) extends Lines.Data V where
  covered : toData.covers = true
  inScope : checkNonInteractiveScope entry prover declaration = true
  sites : checkLayoutSites entry (entry.shape.events [] id) prover verifier layout = true
  unitFree : Ty.isLinear V unitTy = false
  closed : runsAndBinds entry declaration prover verifier derived.isSome = none

/-! ## The resolution -/

/-- The suite's member for a law, by the law where the suite binds the law, and by the slot
alone where it does not. Where the suite binds the law and no binding of it is a definition of
the signature there is none: the member bound to no law is not taken in its place. A suite
may bind one law twice; the first binding with the signature is the member. -/
def findSuiteDeriveBound (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (stateTy : V.Ty) (law : V.LawKey) (drawIns : List V.Ty) (τ : V.Ty) :
    Option (TypedFnRef V a.program.headers.fns (stateTy :: bytesTy :: drawIns) [τ, stateTy]) :=
  if suite.lawMembers.any (fun entry => entry.1 = SuiteSlot.derive ∧ entry.2.1 = enc.lawKey law) then
    findLawSlotMember suite SuiteSlot.derive (enc.lawKey law) fun key =>
      findTypedFnRef a key (stateTy :: bytesTy :: drawIns) [τ, stateTy]
  else findSuiteDerive enc a suite stateTy law drawIns τ

/-- The transport's tables, from the layout's members: a message of the prover to the verifier
that the layout does not recover has its write and its read; a coin that it carries has them
and its equality. A member that the module lacks is the refusal that the deployment's layers
give. -/
def resolveTransport (a : Admitted V) (layout : Layout) (unitTy : V.Ty)
    (prover verifier : Role) (declKey : Key) :
    List (ShapeEvent V) →
    Except (List (ProgramRefusal V))
      ((SlotTable V fun τ =>
          TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none] ×
            SafeFnRef V a.program.headers.fns [.seq unitTy none, .nat] [τ, .nat]) ×
        (SlotTable V fun τ => TypedFnRef V a.program.headers.fns [τ, τ] [.bool]))
  | [] => .ok ([], [])
  | e :: rest => do
      let (written, compared) ← resolveTransport a layout unitTy prover verifier declKey rest
      match e.cls with
      | .flow _ giver getters =>
          if giver = prover ∧ verifier ∈ getters ∧ (layout.recover.lookup e.site).isNone then
            match findLayoutWrite a layout.module unitTy e.τ,
                findLayoutRead a layout.module unitTy e.τ with
            | some write, some read =>
                .ok ((Slot.ofSite e.site, ⟨e.τ, (write, read)⟩) :: written, compared)
            | _, _ => .error (deployErr declKey .callee)
          else .ok (written, compared)
      | .given (.coin _) owner hearers =>
          if owner = verifier ∧ prover ∈ hearers ∧ e.site ∈ layout.carry then
            match findLayoutWrite a layout.module unitTy e.τ,
                findLayoutRead a layout.module unitTy e.τ,
                findLayoutEqual a layout.module e.τ with
            | some write, some read, some equal =>
                .ok ((Slot.ofSite e.site, ⟨e.τ, (write, read)⟩) :: written,
                  (Slot.ofSite e.site, ⟨e.τ, equal⟩) :: compared)
            | _, _, _ => .error (deployErr declKey .callee)
          else .ok (written, compared)
      | .given (.request _) _ _ => .ok (written, compared)

/-- The definitions that recover a message, each at the statement's types and the types of
what the proof holds. -/
def resolveRecovered (a : Admitted V) (layout : Layout) (operands : List V.Ty)
    (prover verifier : Role) (declKey : Key) :
    List (ShapeEvent V) →
    Except (List (ProgramRefusal V))
      (SlotTable V fun τ => SafeFnRef V a.program.headers.fns operands [τ])
  | [] => .ok []
  | e :: rest => do
      let recovered ← resolveRecovered a layout operands prover verifier declKey rest
      match e.cls with
      | .flow _ giver getters =>
          if giver = prover ∧ verifier ∈ getters then
            match layout.recover.lookup e.site with
            | some key =>
                match findSafeFnRef a key operands [e.τ] with
                | some recover => .ok ((Slot.ofSite e.site, ⟨e.τ, recover⟩) :: recovered)
                | none => .error (deployErr declKey .callee)
            | none => .ok recovered
          else .ok recovered
      | _ => .ok recovered

/-- The definition that derives each coin of the prover that nobody hears. -/
def resolveSampled (a : Admitted V) (key : Key) (operands : List V.Ty) (prover : Role)
    (declKey : Key) :
    List (ShapeEvent V) →
    Except (List (ProgramRefusal V))
      (SlotTable V fun τ => TypedFnRef V a.program.headers.fns operands [τ])
  | [] => .ok []
  | e :: rest => do
      let sampled ← resolveSampled a key operands prover declKey rest
      match e.cls with
      | .given (.coin _) owner [] =>
          if owner = prover then
            match findTypedFnRef a key operands [e.τ] with
            | some derive => .ok ((Slot.ofSite e.site, ⟨e.τ, derive⟩) :: sampled)
            | none => .error (deployErr declKey .callee)
          else .ok sampled
      | _ => .ok sampled

/-- The suite's members for the events of a derived scheme: the encoder of each message that
is absorbed and the member for the law of each coin of the verifier that the prover hears.
The events that the deployment's layers refuse are refused alike: a message of the prover that
the verifier does not get or of another role to one of the two, a coin of another owner that a
role hears, a request that one of the two hears and does not own; a law with no signature, with
operands, or of another type than the coin's. -/
def resolveConstruction (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (stateTy unitTy : V.Ty) (prover verifier : Role) (declKey : Key) :
    List (ShapeEvent V × Bool) →
    Except (List (ProgramRefusal V))
      ((SlotTable V fun τ => FlowKind × TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none]) ×
        (SlotTable V fun τ =>
          V.LawKey × TypedFnRef V a.program.headers.fns [stateTy, bytesTy] [τ, stateTy]))
  | [] => .ok ([], [])
  | (e, absorb) :: rest => do
      let (absorbed, derived) ←
        resolveConstruction enc a suite stateTy unitTy prover verifier declKey rest
      match e.cls with
      | .flow kind giver getters =>
          if giver = prover ∧ verifier ∈ getters then
            if absorb then
              match findSuiteEncode a suite unitTy e.τ with
              | none => .error (deployErr declKey .callee)
              | some encode =>
                  .ok ((Slot.ofSite e.site, ⟨e.τ, (kind, encode)⟩) :: absorbed, derived)
            else .ok (absorbed, derived)
          else if giver ≠ prover ∧ giver ≠ verifier ∧ prover ∉ getters ∧ verifier ∉ getters then
            .ok (absorbed, derived)
          else .error (deployErr declKey .protocol)
      | .given (.coin law) owner hearers =>
          if owner = verifier ∧ prover ∈ hearers then
            match V.law law with
            | none => .error (deployErr declKey .row)
            | some signature =>
                if signature.out = e.τ then
                  match signature.ins with
                  | [] =>
                      match findSuiteDeriveBound enc a suite stateTy law [] e.τ with
                      | none => .error (deployErr declKey .callee)
                      | some derive =>
                          .ok (absorbed, (Slot.ofSite e.site, ⟨e.τ, (law, derive)⟩) :: derived)
                  | first :: more =>
                      match findSuiteDeriveBound enc a suite stateTy law (first :: more) e.τ with
                      | none => .error (deployErr declKey .callee)
                      | some _ => .error (deployErr declKey .operands)
                else .error (deployErr declKey .operands)
          else if hearers = [] then .ok (absorbed, derived)
          else .error (deployErr declKey .protocol)
      | .given (.request _) owner hearers =>
          if (owner = prover ∨ prover ∉ hearers) ∧ (owner = verifier ∨ verifier ∉ hearers) then
            .ok (absorbed, derived)
          else .error (deployErr declKey .protocol)

/-- The suite's encoder of each input of the statement, in order. -/
def resolveStatement (a : Admitted V) (suite : ModuleRef) (unitTy : V.Ty) (declKey : Key) :
    List V.Ty →
    Except (List (ProgramRefusal V))
      (List ((τ : V.Ty) × TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none]))
  | [] => .ok []
  | τ :: rest =>
      match findSuiteEncode a suite unitTy τ with
      | none => .error (deployErr declKey .callee)
      | some encode => do
          let more ← resolveStatement a suite unitTy declKey rest
          .ok (⟨τ, encode⟩ :: more)

/-- The data with the propositions of a `Lines`, where each holds; the refusal of the first
that does not. -/
def Lines.Data.checked (D : Lines.Data V) : Except (List (ProgramRefusal V)) (Lines V) :=
  if inScope : checkNonInteractiveScope D.entry D.prover D.declaration = true then
    if sites : checkLayoutSites D.entry (D.entry.shape.events [] id) D.prover D.verifier
        D.layout = true then
      if unitFree : Ty.isLinear V D.unitTy = false then
        match closed : runsAndBinds D.entry D.declaration D.prover D.verifier D.derived.isSome with
        | some rule => .error (deployErr D.declaration.key rule)
        | none =>
            if covered : D.covers = true then
              .ok { toData := D, covered, inScope, sites, unitFree, closed }
            else .error (deployErr D.declaration.key .callee)
      else .error (deployErr D.declaration.key .linear)
    else .error (deployErr D.declaration.key .protocol)
  else .error (deployErr D.declaration.key .attempt)

/-- The transport's part of a resolution, for an entry, its two roles and a layout: the checks
of the layout's sites and of its unit, the tables, and the types that a recovery reads; the
data, for the transcript's part given. A layout that is read whole is refused where one of
those types is linear. -/
def resolveLayout (a : Admitted V) (entry : ProtocolHeader V) (callee : Member
      a.program.headers.protocols entry) (declaration : Declaration) (prover verifier : Role)
    (apart : prover ≠ verifier) (layout : Layout)
    (sampled : SlotTable V fun τ =>
      TypedFnRef V a.program.headers.fns
        (held prover entry.ins ++ [bytesTy, bytesTy, .nat, .nat]) [τ]) :
    Except (List (ProgramRefusal V))
      (Option (Lines.Derived V a.program.headers.fns) → Lines.Data V) :=
  let events := entry.shape.events [] id
  if !checkLayoutSites entry events prover verifier layout then
    .error (deployErr declaration.key .protocol)
  else
    match findLayoutUnit a layout.module with
    | none => .error (deployErr declaration.key .linear)
    | some ⟨unitTy, _⟩ => do
        let (written, compared) ←
          resolveTransport a layout unitTy prover verifier declaration.key events
        let wire := wireOf entry prover verifier layout
        let operands := statementOf entry prover verifier ++ wire.map (·.2)
        if !layout.recover.isEmpty ∧ operands.any (Ty.isLinear V) then
          .error (deployErr declaration.key .linear)
        else do
          let recovered ←
            resolveRecovered a layout operands prover verifier declaration.key events
          .ok fun derived =>
            { admitted := a, declaration, entry, callee, prover, verifier, apart, derived,
              layout, unitTy, written, compared, wire, recovered, sampled }

/-- **The resolution of a declaration against an admitted program**: none for an interactive
scheme, whose roles run as they are. -/
def Declaration.resolve (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except (List (ProgramRefusal V)) (Option (Lines V)) :=
  match a.program.findProtocol declaration.entry with
  | none => .error (deployErr declaration.key .callee)
  | some ⟨entry, callee⟩ =>
      if !checkDeclarationSupported entry declaration then
        .error (deployErr declaration.key .protocol)
      else
        let events := entry.shape.events [] id
        match declaration.construction with
        | .interactive =>
            if !checkInteractive declaration then .error (deployErr declaration.key .protocol)
            else if !checkInteractiveScope entry declaration then
              .error (deployErr declaration.key .attempt)
            else .ok none
        | .authored =>
            if !declaration.samples.isNone then .error (deployErr declaration.key .protocol)
            else
              match proverAndVerifier entry declaration with
              | none => .error (deployErr declaration.key .protocol)
              | some (prover, verifier) =>
                  if same : prover = verifier then .error (deployErr declaration.key .protocol)
                  else if !checkNonInteractiveScope entry prover declaration then
                    .error (deployErr declaration.key .attempt)
                  else do
                    checkAuthoredEvents prover verifier declaration.key events
                    match declaration.layout with
                    | none => .error (deployErr declaration.key .callee)
                    | some layout => do
                        let data ← resolveLayout a entry callee declaration prover verifier same
                          layout []
                        let lines ← (data none).checked
                        .ok (some lines)
        | .derived suite tag =>
            match proverAndVerifier entry declaration with
            | none => .error (deployErr declaration.key .protocol)
            | some (prover, verifier) =>
                if same : prover = verifier then .error (deployErr declaration.key .protocol)
                else if !checkNonInteractiveScope entry prover declaration then
                  .error (deployErr declaration.key .attempt)
                else
                  match declaration.layout with
                  | none => .error (deployErr declaration.key .callee)
                  | some layout => do
                      let ⟨session, sessionBytes⟩ ← resolveSessionBytes enc a declaration tag
                      let sampled ←
                        match declaration.samples with
                        | none => .ok []
                        | some key =>
                            match a.program.find key with
                            | some (.fn _) =>
                                if (held prover entry.ins).any (Ty.isLinear V) then
                                  .error (deployErr declaration.key .linear)
                                else
                                  resolveSampled a key
                                    (held prover entry.ins ++ [bytesTy, bytesTy, .nat, .nat])
                                    prover declaration.key events
                            | _ => .error (deployErr declaration.key .callee)
                      let data ← resolveLayout a entry callee declaration prover verifier
                        same layout sampled
                      match findSuiteStart a suite with
                      | none => .error (deployErr declaration.key .callee)
                      | some ⟨stateTy, start⟩ =>
                          match findSuiteAbsorb a suite stateTy with
                          | none => .error (deployErr declaration.key .callee)
                          | some ⟨suiteUnit, absorb⟩ => do
                              let statement ← resolveStatement a suite suiteUnit declaration.key
                                (statementOf entry prover verifier)
                              let (absorbed, derived) ←
                                resolveConstruction enc a suite stateTy suiteUnit prover verifier
                                  declaration.key
                                  (entry.shape.eventsWithAbsorb prover verifier [] id false)
                              let lines ← Lines.Data.checked (data (some ⟨suite, stateTy,
                                suiteUnit, start, absorb, session, sessionBytes, statement,
                                absorbed, derived⟩))
                              .ok (some lines)

end

end Zkc.Core
