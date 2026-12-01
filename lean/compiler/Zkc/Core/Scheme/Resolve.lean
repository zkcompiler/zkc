module

public import Zkc.Core.Scheme.Checks
public import Zkc.Core.Scheme.Deploy.Lookup
public import Zkc.Core.Program.OccurrenceLemmas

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

**A refusal names its check.** The checks are an enumeration (`Resolution.Check`), each made at
one place of the resolution, and a refusal (`Resolution.Refusal`) holds the declaration, the
check that failed and, for a check of one event, the event's site: the first event in the
shape's order that fails it. `Resolution.Check.rule` maps a check to a rule of the core's
refusals; nothing reports a refusal of the resolution by that rule yet (the tests compare it
with the rule of the layers' refusal).

Beside the deployment's layers (`deploy`), until they are removed: the lookups are those that
a builder of the layers makes, but for the member of a coin's law (`findSuiteDeriveBound`);
the bytes of a session are the layers'; and the conditions were written to agree with the
layers' on what both accept. They are not shown equal, and the order in which the checks are
made is the resolution's own, so a declaration that fails two is refused here for another
than there.

Two of the checks are not expected to fail for an admitted program, and that is argued and
not proved: that a coin's law has a signature and that its output is the coin's type, which
the typing of the coin gives (`GivenKind.Typed`) and a shape does not carry. And that the
tables cover the events is checked on the record that the resolution has just filled; that
it then always holds is not proved either. Refused here and accepted by the layers
(`runsAndBinds`, `findSuiteDeriveBound`): a role that is not online; a guard of the reason
`abort` held by another role than the prover; a function with a guard of that reason; an input
of a derived scheme that the verifier holds and the prover does not; and a suite that binds a
coin's law to a definition of another signature, where the layers take the member bound to no
law in its place. Since a scheme has exactly two online roles, the first leaves a scheme with a
proof no third role; one returns with the lines of an offline role. The third is about what is
written and about the whole program: a function with such a guard that no role of the scheme
calls refuses the scheme too.
-/

namespace Zkc.Core

open LayerBuild

/-! ## What refuses -/

/-- **The checks of the resolution**: what a declaration with its entry must meet, each
checked at one place. -/
inductive Resolution.Check where
  /-- The declaration's entry is a protocol of the program. -/
  | entry
  /-- The declaration has a kind for each role of the entry, and none of the fields that no
  scheme is given yet: a context, grinds, commitments, pins. -/
  | fields
  /-- An interactive scheme declares no layout and no sampler, has two online roles or more,
  and a prover, where it writes one, that is online. -/
  | interactiveFields
  /-- An interactive scheme declares no retry, and each of its guards of the reason `abort`
  is in an attempt. -/
  | interactiveScope
  /-- An authored scheme declares no sampler. -/
  | authoredSampler
  /-- Exactly two roles are online, and who proves is determined: by the events (the one
  online role that gives to the other, or the one that owns no coin that the other hears), or
  by the declaration where no event tells; and it is the one that the declaration writes,
  where it writes one. -/
  | roles
  /-- A message is the prover's to the verifier, or of another role and to neither. -/
  | message
  /-- A coin is heard by nobody or, in a derived scheme, is the verifier's with the prover
  hearing it. -/
  | coin
  /-- A request that the prover or the verifier hears is its own. -/
  | request
  /-- A scheme with a proof declares a layout. -/
  | layout
  /-- The unit of the layout is not linear. (A layout from whose members no unit is read has
  the unit of bytes, and is refused for the first value of the proof, if any, that it does
  not write.) -/
  | layoutUnit
  /-- The layout has a write and a read for the type of each value that the proof holds. -/
  | written
  /-- The layout has an equality for the type of each coin that it carries. -/
  | compared
  /-- No type that a recovery reads is linear. -/
  | recoveryInputs
  /-- The definition that recovers a message is a function with no requirement, from the
  statement's types and the types of what the proof holds to the message's type. -/
  | recovery
  /-- The tag of a session is not empty. -/
  | sessionTag
  /-- Each number of a session's tag is a byte. -/
  | sessionBytes
  /-- The declared sampler is a function of the program. -/
  | sampler
  /-- No input that the prover holds is linear, where a sampler reads them. -/
  | samplerInputs
  /-- The sampler has the signature of each coin that it derives. -/
  | samplerSignature
  /-- The suite has a start. -/
  | suiteStart
  /-- The suite has an absorption on its state. -/
  | suiteAbsorb
  /-- The suite encodes the type of each input of the statement. -/
  | statementEncoder
  /-- The suite encodes the type of each message that the transcript absorbs. -/
  | messageEncoder
  /-- The law of a coin that the transcript derives has a signature. -/
  | law
  /-- The output of that law is the coin's type. -/
  | lawType
  /-- That law has no operand. -/
  | lawOperands
  /-- The suite has a member for that law, of its signature. -/
  | lawMember
  /-- The retry is of an attempt of the prover that is in no attempt at its own site, with a
  bound above zero, and each guard of the reason `abort` is in it; with no retry each such
  guard is in an attempt. -/
  | scope
  /-- The sites that the layout carries are coins of the verifier that the prover hears, the
  sites that it recovers messages of the prover to the verifier, each once, and a shape with
  a recovery is straight with its events at distinct sites. -/
  | layoutSites
  /-- Every role is online. -/
  | online
  /-- Every guard of the reason `abort` is the prover's alone. -/
  | abortOwner
  /-- No function of the program has a guard of the reason `abort`. -/
  | functions
  /-- No input of a derived scheme is the verifier's alone. -/
  | bound
  /-- The tables have an entry for every event that a line reads. -/
  | covered
  /-- The transport's tables hold members of the declared layout. -/
  | members
deriving DecidableEq, Repr

namespace Resolution

/-- Every check. -/
def Check.all : List Check :=
  [.entry, .fields, .interactiveFields, .interactiveScope, .authoredSampler, .roles,
    .message, .coin, .request, .layout, .layoutUnit, .written, .compared, .recoveryInputs,
    .recovery, .sessionTag, .sessionBytes, .sampler, .samplerInputs, .samplerSignature,
    .suiteStart, .suiteAbsorb, .statementEncoder, .messageEncoder, .law, .lawType,
    .lawOperands, .lawMember, .scope, .layoutSites, .online, .abortOwner, .functions, .bound,
    .covered, .members]

theorem Check.mem_all (check : Check) : check ∈ Check.all := by
  cases check <;> decide

/-- The rule of the core's refusals that a check maps to. -/
def Check.rule : Check → Rule
  | .entry | .layout | .written | .compared | .recovery | .sampler | .samplerSignature
  | .suiteStart | .suiteAbsorb | .statementEncoder | .messageEncoder | .lawMember
  | .covered | .members => .callee
  | .fields | .interactiveFields | .authoredSampler | .roles | .message | .coin | .request
  | .layoutSites | .online | .bound => .protocol
  | .interactiveScope | .scope | .abortOwner | .functions => .attempt
  | .layoutUnit | .recoveryInputs | .samplerInputs => .linear
  | .sessionTag | .sessionBytes => .literal
  | .law => .row
  | .lawType | .lawOperands => .operands

/-- **A refusal of the resolution**: the declaration, the check that failed and, for a check
of one event, the site of the first event in the shape's order that fails it. -/
structure Refusal where
  declaration : Key
  check : Check
  site : Option Site
deriving DecidableEq, Repr

/-- Refuse a declaration for a check. -/
def refuse {α : Type} (declaration : Key) (check : Check) (site : Option Site := none) :
    Except Refusal α :=
  .error ⟨declaration, check, site⟩

end Resolution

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
of its units, which is not linear, and the tables of the transport and of the samples. `written` has the layout's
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
  unitFree : Ty.isLinear V unitTy = false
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

/-- **The transport's tables hold members of the declared layout**: the write and the read of
each written entry, and the equality of each compared entry, are definitions that the layout's
module names at that slot, by the key of the reference's header. A law of the layout's module
is then a law of the record's entries. -/
def ofLayout : Bool :=
  (D.written.all fun entry =>
    decide ((LayoutSlot.write, entry.2.2.1.hdr.key) ∈ D.layout.module.members) &&
      decide ((LayoutSlot.read, entry.2.2.2.hdr.key) ∈ D.layout.module.members)) &&
  D.compared.all fun entry =>
    decide ((LayoutSlot.equal, entry.2.2.hdr.key) ∈ D.layout.module.members)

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

/-- **What a scheme with a proof runs and binds**: every role is online, so that the prover
and the verifier are all the roles (a role that is offline or a service would have a part of
the protocol that no role of the scheme runs: its guards, and its computations, which the
shape does not show); every guard of the reason `abort` in the entry's shape is the prover's
alone (the prover's attempt is what a retry runs again, and another role that aborts stops
while the prover goes on); no function of the program has a guard of that reason
(`Defs.fnsNoAbort`: a header does not say why a function stops, so a computation that calls
one could abort where no guard of the shape shows it); and, with `bound`, no input is the
verifier's alone (the transcript absorbs what both hold, so such an input would decide the
verdict and bind no challenge). The first check that fails, or none. -/
def runsAndBinds (program : Typed V) (entry : ProtocolHeader V) (declaration : Declaration)
    (prover verifier : Role) (bound : Bool) : Option Resolution.Check :=
  if !declaration.kinds.all (· == .online) then some .online
  else if (abortHolders id entry.shape).any (· ≠ prover) then some .abortOwner
  else if !program.defs.fnsNoAbort then some .functions
  else if bound && entry.ins.any (fun a => decide (verifier ∈ a.holders ∧ prover ∉ a.holders)) then
    some .bound
  else none

/-- **The lines of a scheme, as a resolved declaration**: the data, that its tables cover the
entry's events, and the checks that it passed: the scope of the retry and of the guards with
the reason `abort`, the sites that the layout carries and recovers, and what a scheme with a
proof runs and binds (`runsAndBinds`: the two roles are all the roles, only the prover aborts
and no function does, and a derived scheme has no input of the verifier alone), and that the
transport's tables hold members of the declared layout (`Lines.Data.ofLayout`). A record made
by hand does not skip them. -/
structure Lines (V : Vocabulary) extends Lines.Data V where
  covered : toData.covers = true
  inScope : checkNonInteractiveScope entry prover declaration = true
  sites : checkLayoutSites entry (entry.shape.events [] id) prover verifier layout = true
  closed : runsAndBinds admitted.program entry declaration prover verifier derived.isSome = none
  ofLayout : toData.ofLayout = true

/-- **The data with the propositions of a `Lines`**, where each holds; the refusal of the first
that does not. The five are decided here and nowhere else in the resolution. -/
def Lines.Data.checked (D : Lines.Data V) : Except Resolution.Refusal (Lines V) :=
  if inScope : checkNonInteractiveScope D.entry D.prover D.declaration = true then
    if sites : checkLayoutSites D.entry (D.entry.shape.events [] id) D.prover D.verifier
        D.layout = true then
      match closed : runsAndBinds D.admitted.program D.entry D.declaration D.prover D.verifier
          D.derived.isSome with
      | some check => Resolution.refuse D.declaration.key check
      | none =>
          if covered : D.covers = true then
            if ofLayout : D.ofLayout = true then
              .ok { toData := D, covered, inScope, sites, closed, ofLayout }
            else Resolution.refuse D.declaration.key .members
          else Resolution.refuse D.declaration.key .covered
    else Resolution.refuse D.declaration.key .layoutSites
  else Resolution.refuse D.declaration.key .scope

/-! ## The resolution -/

/-- The entries that the events of a list give a table, in the list's order; the refusal of
the first event that is refused. -/
def eachEvent {ε β : Type} (one : ε → Except Resolution.Refusal (Option β)) :
    List ε → Except Resolution.Refusal (List β)
  | [] => .ok []
  | e :: rest => do
      let here ← one e
      let more ← eachEvent one rest
      .ok (here.toList ++ more)

/-- **Who takes part in an event of a scheme with a proof**, or the check that the event
fails: a message is the prover's to the verifier, or of another role and to neither of the
two; a coin is heard by nobody, or, where the transcript derives it (`heard`), it is the
verifier's and the prover hears it; a request that one of the two hears is its own. -/
def participants (heard : Bool) (prover verifier : Role) (e : ShapeEvent V) :
    Option Resolution.Check :=
  match e.cls with
  | .flow _ giver getters =>
      if (giver = prover ∧ verifier ∈ getters) ∨
          (giver ≠ prover ∧ giver ≠ verifier ∧ prover ∉ getters ∧ verifier ∉ getters) then none
      else some .message
  | .given (.coin _) owner hearers =>
      if hearers = [] ∨ (heard = true ∧ owner = verifier ∧ prover ∈ hearers) then none
      else some .coin
  | .given (.request _) owner hearers =>
      if (owner = prover ∨ prover ∉ hearers) ∧ (owner = verifier ∨ verifier ∉ hearers) then none
      else some .request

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

/-- The layout's write and read for what the proof holds at an event: a message of the prover
to the verifier that the layout does not recover, and a coin of the verifier that the prover
hears at a site that the layout carries. -/
def resolveWritten (a : Admitted V) (layout : Layout) (unitTy : V.Ty)
    (prover verifier : Role) (declKey : Key) (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) ×
        (TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none] ×
          SafeFnRef V a.program.headers.fns [.seq unitTy none, .nat] [τ, .nat])))) :=
  let held : Bool :=
    match e.cls with
    | .flow _ giver getters =>
        decide (giver = prover ∧ verifier ∈ getters ∧ (layout.recover.lookup e.site).isNone)
    | .given (.coin _) owner hearers =>
        decide (owner = verifier ∧ prover ∈ hearers ∧ e.site ∈ layout.carry)
    | .given (.request _) _ _ => false
  if held then
    match findLayoutWrite a layout.module unitTy e.τ,
        findLayoutRead a layout.module unitTy e.τ with
    | some write, some read => .ok (some (Slot.ofSite e.site, ⟨e.τ, (write, read)⟩))
    | _, _ => Resolution.refuse declKey .written e.site
  else .ok none

/-- The layout's equality for a coin that it carries. -/
def resolveCompared (a : Admitted V) (layout : Layout) (prover verifier : Role) (declKey : Key)
    (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) × TypedFnRef V a.program.headers.fns [τ, τ] [.bool]))) :=
  match e.cls with
  | .given (.coin _) owner hearers =>
      if owner = verifier ∧ prover ∈ hearers ∧ e.site ∈ layout.carry then
        match findLayoutEqual a layout.module e.τ with
        | some equal => .ok (some (Slot.ofSite e.site, ⟨e.τ, equal⟩))
        | none => Resolution.refuse declKey .compared e.site
      else .ok none
  | _ => .ok none

/-- The definition that recovers a message, at the statement's types and the types of what the
proof holds. -/
def resolveRecovered (a : Admitted V) (layout : Layout) (operands : List V.Ty)
    (prover verifier : Role) (declKey : Key) (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) × SafeFnRef V a.program.headers.fns operands [τ]))) :=
  match e.cls with
  | .flow _ giver getters =>
      if giver = prover ∧ verifier ∈ getters then
        match layout.recover.lookup e.site with
        | some key =>
            match findSafeFnRef a key operands [e.τ] with
            | some recover => .ok (some (Slot.ofSite e.site, ⟨e.τ, recover⟩))
            | none => Resolution.refuse declKey .recovery e.site
        | none => .ok none
      else .ok none
  | _ => .ok none

/-- The definition that derives a coin of the prover that nobody hears. -/
def resolveSampled (a : Admitted V) (key : Key) (operands : List V.Ty) (prover : Role)
    (declKey : Key) (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) × TypedFnRef V a.program.headers.fns operands [τ]))) :=
  match e.cls with
  | .given (.coin _) owner [] =>
      if owner = prover then
        match findTypedFnRef a key operands [e.τ] with
        | some derive => .ok (some (Slot.ofSite e.site, ⟨e.τ, derive⟩))
        | none => Resolution.refuse declKey .samplerSignature e.site
      else .ok none
  | _ => .ok none

/-- The suite's encoder of a message of the prover to the verifier that the transcript
absorbs. -/
def resolveAbsorbed (a : Admitted V) (suite : ModuleRef) (unitTy : V.Ty)
    (prover verifier : Role) (declKey : Key) (e : ShapeEvent V × Bool) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) ×
        (FlowKind × TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none])))) :=
  match e.1.cls with
  | .flow kind giver getters =>
      if giver = prover ∧ verifier ∈ getters ∧ e.2 = true then
        match findSuiteEncode a suite unitTy e.1.τ with
        | some encode => .ok (some (Slot.ofSite e.1.site, ⟨e.1.τ, (kind, encode)⟩))
        | none => Resolution.refuse declKey .messageEncoder e.1.site
      else .ok none
  | _ => .ok none

/-- The suite's member for the law of a coin of the verifier that the prover hears: the law
has a signature, its output is the coin's type, it has no operand, and the suite has a member
for it. -/
def resolveLaw (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef) (stateTy : V.Ty)
    (prover verifier : Role) (declKey : Key) (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) ×
        (V.LawKey × TypedFnRef V a.program.headers.fns [stateTy, bytesTy] [τ, stateTy])))) :=
  match e.cls with
  | .given (.coin law) owner hearers =>
      if owner = verifier ∧ prover ∈ hearers then
        match V.law law with
        | none => Resolution.refuse declKey .law e.site
        | some signature =>
            if signature.out = e.τ then
              match signature.ins with
              | [] =>
                  match findSuiteDeriveBound enc a suite stateTy law [] e.τ with
                  | some derive => .ok (some (Slot.ofSite e.site, ⟨e.τ, (law, derive)⟩))
                  | none => Resolution.refuse declKey .lawMember e.site
              | _ :: _ => Resolution.refuse declKey .lawOperands e.site
            else Resolution.refuse declKey .lawType e.site
      else .ok none
  | _ => .ok none

/-- The suite's encoder of each input of the statement, in order. -/
def resolveStatement (a : Admitted V) (suite : ModuleRef) (unitTy : V.Ty) (declKey : Key) :
    List V.Ty →
    Except Resolution.Refusal
      (List ((τ : V.Ty) × TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none]))
  | [] => .ok []
  | τ :: rest =>
      match findSuiteEncode a suite unitTy τ with
      | none => Resolution.refuse declKey .statementEncoder
      | some encode => do
          let more ← resolveStatement a suite unitTy declKey rest
          .ok (⟨τ, encode⟩ :: more)

/-- The bytes that a derived scheme's transcript starts on. They are the bytes of the
deployment's layers (`resolveSessionBytes`, injective in the tag and the scheme by
`resolveSessionBytes_injective`), which refuses a tag in two places; the check is named by
the tag's form: an empty tag, and otherwise a number of it that is no byte. -/
def resolveSession (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (tag : Option (List Nat)) :
    Except Resolution.Refusal ((bs : List Nat) ×' (∀ b, b ∈ bs → b < 256)) :=
  match resolveSessionBytes enc a declaration tag with
  | .ok bytes => .ok bytes
  | .error _ =>
      if tag = some [] then Resolution.refuse declaration.key .sessionTag
      else Resolution.refuse declaration.key .sessionBytes

/-- **The transcript's part of a derived scheme, with the table of its samples**: the bytes of
the session, the definition that derives each coin of the prover that nobody hears where the
scheme declares one, the suite's start and absorption, its encoder of each input of the
statement and of each message that is absorbed, and its member for the law of each coin of the
verifier that the prover hears. -/
def resolveDerived (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (prover verifier : Role) (suite : ModuleRef)
    (tag : Option (List Nat)) :
    Except Resolution.Refusal
      (Lines.Derived V a.program.headers.fns ×
        (SlotTable V fun τ =>
          TypedFnRef V a.program.headers.fns
            (held prover entry.ins ++ [bytesTy, bytesTy, .nat, .nat]) [τ])) := do
  let events := entry.shape.events [] id
  let ⟨session, sessionBytes⟩ ← resolveSession enc a declaration tag
  let sampled ←
    match declaration.samples with
    | none => .ok []
    | some key =>
        match a.program.find key with
        | some (.fn _) =>
            if (held prover entry.ins).any (Ty.isLinear V) then
              Resolution.refuse declaration.key .samplerInputs
            else
              eachEvent (resolveSampled a key
                (held prover entry.ins ++ [bytesTy, bytesTy, .nat, .nat]) prover declaration.key)
                events
        | _ => Resolution.refuse declaration.key .sampler
  match findSuiteStart a suite with
  | none => Resolution.refuse declaration.key .suiteStart
  | some ⟨stateTy, start⟩ =>
      match findSuiteAbsorb a suite stateTy with
      | none => Resolution.refuse declaration.key .suiteAbsorb
      | some ⟨suiteUnit, absorb⟩ => do
          let statement ← resolveStatement a suite suiteUnit declaration.key
            (statementOf entry prover verifier)
          let absorbed ←
            eachEvent (resolveAbsorbed a suite suiteUnit prover verifier declaration.key)
              (entry.shape.eventsWithAbsorb prover verifier [] id false)
          let derived ←
            eachEvent (resolveLaw enc a suite stateTy prover verifier declaration.key) events
          .ok (⟨suite, stateTy, suiteUnit, start, absorb, session, sessionBytes, statement,
            absorbed, derived⟩, sampled)

/-- **The resolution of a scheme with a proof**, authored where `transcript` is none and
derived from the suite and the tag given otherwise: who proves and who verifies (two roles,
by `proverAndVerifier_apart`), who takes part in each event, the layout with its unit and its tables, the transcript's part, and the
propositions of a `Lines`. -/
def resolveProved (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
    (transcript : Option (ModuleRef × Option (List Nat))) :
    Except Resolution.Refusal (Lines V) :=
  let events := entry.shape.events [] id
  match roles : proverAndVerifier entry declaration with
  | none => Resolution.refuse declaration.key .roles
  | some (prover, verifier) =>
      match events.findSome? fun e =>
          (participants transcript.isSome prover verifier e).map fun check => (check, e.site) with
      | some (check, site) => Resolution.refuse declaration.key check site
      | none =>
          match declaration.layout with
          | none => Resolution.refuse declaration.key .layout
          | some layout =>
              match findLayoutUnit a layout.module with
              | none => Resolution.refuse declaration.key .layoutUnit
              | some ⟨unitTy, ⟨unitFree⟩⟩ => do
                  let written ←
                    eachEvent (resolveWritten a layout unitTy prover verifier declaration.key)
                      events
                  let compared ←
                    eachEvent (resolveCompared a layout prover verifier declaration.key) events
                  let wire := wireOf entry prover verifier layout
                  let operands := statementOf entry prover verifier ++ wire.map (·.2)
                  if !layout.recover.isEmpty ∧ operands.any (Ty.isLinear V) then
                    Resolution.refuse declaration.key .recoveryInputs
                  else do
                    let recovered ←
                      eachEvent
                        (resolveRecovered a layout operands prover verifier declaration.key)
                        events
                    let (derived, sampled) ←
                      match transcript with
                      | none => .ok (none, [])
                      | some (suite, tag) => do
                          let found ←
                            resolveDerived enc a declaration entry prover verifier suite tag
                          .ok (some found.1, found.2)
                    Lines.Data.checked
                      { admitted := a, declaration, entry, callee, prover, verifier,
                        apart := proverAndVerifier_apart roles, derived, layout, unitTy,
                        unitFree, written, compared, wire, recovered, sampled }

/-- **The resolution of a declaration against an admitted program**: none for an interactive
scheme, whose roles run as they are. -/
def Declaration.resolve (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except Resolution.Refusal (Option (Lines V)) :=
  match a.program.findProtocol declaration.entry with
  | none => Resolution.refuse declaration.key .entry
  | some ⟨entry, callee⟩ =>
      if !checkDeclarationSupported entry declaration then
        Resolution.refuse declaration.key .fields
      else
        match declaration.construction with
        | .interactive =>
            if !checkInteractive declaration then
              Resolution.refuse declaration.key .interactiveFields
            else if !checkInteractiveScope entry declaration then
              Resolution.refuse declaration.key .interactiveScope
            else .ok none
        | .authored =>
            if !declaration.samples.isNone then
              Resolution.refuse declaration.key .authoredSampler
            else (resolveProved enc a declaration entry callee none).map some
        | .derived suite tag =>
            (resolveProved enc a declaration entry callee (some (suite, tag))).map some

end

end Zkc.Core
