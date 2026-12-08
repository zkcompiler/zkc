module

public import Zkc.Core.Scheme.Checks
public import Zkc.Core.Scheme.Lookup
public import Zkc.Core.Program.OccurrenceLemmas

@[expose] public section

/-!
A scheme's declaration resolved against an admitted program, as data.

`Declaration.resolve` is two steps. The first reads the entry's shape and the declaration's
lines and names what the scheme asks of its modules, with no member looked up (`Asks`,
`asksProved`); `Declaration.asks` gives it to who writes a declaration, with every check of
the resolution that looks no member up. The second looks each asked member up.

`Declaration.resolve` checks a declaration against its entry and finds, for every event of the
entry's shape that a line of the scheme reads, the definition of the program that the line
applies there: the leaves of the suite's unit layout for a message that is absorbed, the draw
of a coin under the suite (its decoders, with the suite's `squeeze` at the coin's reach), the
leaves of the layout for a message that is written and for a coin that is carried, the
definition that recovers a message, the definition that derives a sample. The result holds them
in tables, by slot or by leaf type, each a reference with the signature that was checked, with
the order in which a layout that is read whole reads its values. The suite's members are named
one for one: `start`, `absorb`, the leaves of its unit layout, `squeeze` at a reach, a decoder. Nothing in it is a function: a second
reader of the record, such as a back end that writes a verifier, looks nothing up again.

A slot is the keys of the lines that added an event and the site of the program's event that
it was added at. Every entry that the resolution makes is at a slot of the program
(`Slot.ofSite`); what a line adds is at no such slot (`Occurrence.slot_under_line_ne`), so it
is in no table and is never read as the program's event at that site.

`Lines.Data.covers` says that the tables have an entry for every event of the shape that a
line reads; that at the slot and the type of a message of the prover to the verifier there is
a recovery exactly where the layout recovers the message's site; and that at the slot and the
type of a coin of the verifier that the prover hears there is an equality exactly where the
layout carries the coin's site. Another entry of the two tables (an equality where no such
coin is, a recovery where no such message is) is not refused for being there, and no run of
the scheme reads it: the transport looks a recovery up at such a message and an equality at
such a coin. Every equality, wherever it is, must be at a slot and a type that the proof
holds (`written`). For a derived scheme the cover also decides that each label that the line
computes (a message's at an absorbed slot, a draw's at a slot with a plan, an input's of the
statement) is shorter than `2^64` bytes. The data holds that every event has the participants of a scheme with a proof
(`Lines.Data.parties`, from `asksProved` by `asksProved_participants`); and a `Lines` is the
data with the cover's proposition and with the checks that it
passed. The resolution decides the cover where it makes the record. That a role under its lines then
finds every member that it looks for is not proved here.

**Commit lines.** A scheme may have commit lines (`Commitment`). The resolution holds each
line with the function that its `answer` names (`Lines.Data.commits`) and, for each request of
the entry, the member of the line's module at the request's form (`Lines.Data.requests`,
`CommitForm.ofRequest`, `findCommitMember`). In a scheme with a commit line every request of
the entry is a line's: nobody hears it, it has the key and the types of one line's request,
and it is not the verifier's unless it is a `check` (`requestedAt`); and each request of a
line is within the line's instance of its module, which is read from the line's requests
(`CommitInstance.ofLines`, `CommitForm.withinLine`). The rule at an event is written once, in
`requestedAt`: `Lines.Data.serves` decides on the record that its table is the requests that
`requestedAt` finds at the entry's events, in their order, with that the lines are apart
(`checkCommitLines`) and that each request is within its line's instance, so a record holds
them whoever made it. A scheme with no commit line has no entry in that table, and its
requests are asked below as before.

**A refusal names its check.** The checks are an enumeration (`Resolution.Check`), each made at
one place of the resolution but for the two of the commit lines (a line's `answer` is checked
with the lines and again at each request, against the request's types; a request is checked
by the rule at its event and then against its line's instance), and a refusal (`Resolution.Refusal`) holds the declaration, the
check that failed and, for a check of one event, the event's site: the first event in the
shape's order that fails it.

The order in which the checks are made is the resolution's own, so a declaration that fails
two is refused for the first of them in that order.

Two of the checks are not expected to fail for an admitted program, and that is argued and
not proved: that a coin's law has a signature and that its output is the coin's type, which
the typing of the coin gives (`GivenKind.Typed`) and a shape does not carry. And that the
tables cover the events is checked on the record that the resolution has just filled; that
it then always holds is not proved either.

Refused, though no role of the scheme would run into it (`runsAndBinds`,
`findCoinDraw`): a role that is not online; a guard of the reason `abort` held by
another role than the prover; a function with a guard of that reason; an input of a derived
scheme that the verifier holds and the prover does not; and a suite that binds a coin's law to
a definition of another signature, though it has a member bound to no law that fits. Since a
scheme has exactly two online roles, the first leaves a scheme with a proof no third role; one
returns with the lines of an offline role. The third is about what is written and about the
whole program: a function with such a guard that no role of the scheme calls refuses the
scheme too.
-/

namespace Zkc.Core


/-! ## What refuses -/

/-- **The checks of the resolution**: what a declaration with its entry must meet, each
checked at one place but for `commitAnswer` and `commitRequest`, which have two each. -/
inductive Resolution.Check where
  /-- The declaration's entry is a protocol of the program. -/
  | entry
  /-- The declaration has a kind for each role of the entry, and none of the fields that no
  scheme is given yet: grinds, pins. -/
  | fields
  /-- The requests of the commit lines have distinct keys, the lines have distinct sealed
  names, and no line names a site of a key. -/
  | commitLines
  /-- An interactive scheme declares no layout, no sampler and no commit line, has two online
  roles or more, and a prover, where it writes one, that is online. -/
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
  /-- In a scheme with a commit line every request is a line's: nobody hears it, it has the
  key of one line's request and the types of that request (`CommitForm.ofRequest`), and each
  request of a line is within the line's instance of its module (`CommitForm.withinLine`): the
  first request of the line that names a type gives it, and the refusal is at the first that
  names another. -/
  | commitRequest
  /-- The verifier asks no `commit` and no `opening`. -/
  | commitOwner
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
  /-- Each declared sampler is a function of the program. -/
  | sampler
  /-- No input that the prover holds is linear, where a sampler reads them. -/
  | samplerInputs
  /-- Each coin of the prover that nobody hears has a draw under the suite. -/
  | samplerLaw
  /-- One of the declared samplers has the signature at the reach of each sample. -/
  | samplerSignature
  /-- The suite has a start. -/
  | suiteStart
  /-- The suite has an absorption on its state. -/
  | suiteAbsorb
  /-- The suite's unit layout has a leaf for every leaf type of a label and of each input of
  the statement. -/
  | statementUnits
  /-- And for every leaf type of each message that the transcript absorbs. -/
  | messageUnits
  /-- The suite has a `squeeze` at the reach of every coin. -/
  | suiteSqueeze
  /-- The law of a coin that the transcript derives has a signature. -/
  | law
  /-- The output of that law is the coin's type. -/
  | lawType
  /-- That law has no operand. -/
  | lawOperands
  /-- The coin of that law has a draw under the suite: the decoder that the suite binds to
  the law, or a draw by the coin's type. -/
  | lawMember
  /-- The declared bounds on draws are of the suite's decoders, each once, each above zero. -/
  | drawBounds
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
  /-- The `answer` of each line's kind is a function with no requirement from a data and a
  position to a row, and each request of the line is at those types. -/
  | commitAnswer
  /-- The line's module has the member of each request, at the request's types. -/
  | commitMember
  /-- The requests' table holds members of the lines' modules for the lines' requests, and has
  an entry for every request of the entry. -/
  | served
deriving DecidableEq, Repr

namespace Resolution

/-- Every check. -/
def Check.all : List Check :=
  [.entry, .fields, .commitLines, .interactiveFields, .interactiveScope, .authoredSampler,
    .roles, .message, .coin, .request, .commitRequest, .commitOwner, .layout, .layoutUnit, .written, .compared, .recoveryInputs,
    .recovery, .sessionTag, .sessionBytes, .sampler, .samplerInputs, .samplerLaw,
    .samplerSignature,
    .suiteStart, .suiteAbsorb, .statementUnits, .messageUnits, .suiteSqueeze, .law, .lawType,
    .lawOperands, .lawMember, .drawBounds, .scope, .layoutSites, .online, .abortOwner, .functions, .bound,
    .covered, .members, .commitAnswer, .commitMember, .served]

theorem Check.mem_all (check : Check) : check ∈ Check.all := by
  cases check <;> decide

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

/-- The suite's `squeeze` at each reach of a coin: the units that one coin reads, asked for
once. -/
abbrev SqueezeTable (V : Vocabulary) (fns : List (FnHeader V)) (stateTy unitTy : V.Ty) :=
  List ((reach : Nat) × TypedFnRef V fns [stateTy] [squeezed stateTy unitTy reach])

/-- The `squeeze` at a reach. -/
def SqueezeTable.find {fns : List (FnHeader V)} {stateTy unitTy : V.Ty} (reach : Nat) :
    SqueezeTable V fns stateTy unitTy →
    Option (TypedFnRef V fns [stateTy] [squeezed stateTy unitTy reach])
  | [] => none
  | ⟨other, squeeze⟩ :: rest =>
      if same : other = reach then some (same ▸ squeeze) else SqueezeTable.find reach rest

/-- The declared sampler at each reach of a sample: from the sampler's operands to the units
that one sample reads. -/
abbrev SamplerTable (V : Vocabulary) (fns : List (FnHeader V)) (operands : List V.Ty)
    (unitTy : V.Ty) :=
  List ((reach : Nat) × TypedFnRef V fns operands [.seq unitTy (some reach)])

/-- The sampler at a reach. -/
def SamplerTable.find {fns : List (FnHeader V)} {operands : List V.Ty} {unitTy : V.Ty}
    (reach : Nat) : SamplerTable V fns operands unitTy →
    Option (TypedFnRef V fns operands [.seq unitTy (some reach)])
  | [] => none
  | ⟨other, sampler⟩ :: rest =>
      if same : other = reach then some (same ▸ sampler) else SamplerTable.find reach rest

/-- The operands of a scheme's sampler: the inputs that the prover holds, the bytes of the
session, the bytes of the coin's place, the number of its attempt. -/
abbrev samplerOperands (prover : Role) (entry : ProtocolHeader V) : List V.Ty :=
  held prover entry.ins ++ [bytesTy, bytesTy, .nat]

/-- **The reaches of the coins**: each coin's site with the reach of its draw. -/
def reachesAsked {fns : List (FnHeader V)} {unitTy : V.Ty}
    (coins : List (Site × V.LawKey × V.Ty))
    (draws : SlotTable V fun τ => V.LawKey × Draw V fns unitTy τ) : List (Site × Nat) :=
  coins.filterMap fun coin =>
    (SlotTable.find (Slot.ofSite coin.1) coin.2.2 draws).map fun found =>
      (coin.1, Draw.reach found.2)

/-- The transcript's part of a resolved declaration, which names the suite's members one for
one: the suite's module, the type of its state and of its units, its start and its absorption,
the bytes of the session, the leaves of its unit layout (for the types of a label, of the
statement's inputs and of the messages that are absorbed), the messages that are absorbed, each
with its kind, the draw of each coin that is derived, with the coin's law, and the suite's
`squeeze` at the reach of each of those draws; and, where the scheme derives its samples, the
draw of each coin of the prover that nobody hears, with the declared sampler at the reach of
each of those draws; a sample whose draw reads no unit has no sampler. -/
structure Lines.Derived (V : Vocabulary) (fns : List (FnHeader V)) (operands : List V.Ty) where
  suite : ModuleRef
  stateTy : V.Ty
  unitTy : V.Ty
  start : TypedFnRef V fns [bytesTy] [stateTy]
  absorb : TypedFnRef V fns [stateTy, .seq unitTy none] [stateTy]
  session : List Nat
  sessionBytes : ∀ b, b ∈ session → b < 256
  units : LeafTable V fns unitTy
  absorbed : SlotTable V fun _ => FlowKind
  derived : SlotTable V fun τ => V.LawKey × Draw V fns unitTy τ
  squeezes : SqueezeTable V fns stateTy unitTy
  sampled : SlotTable V fun τ => V.LawKey × Draw V fns unitTy τ
  samplers : SamplerTable V fns operands unitTy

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

/-- Where a flow has the participants of a scheme with a proof: it is the prover's to the
verifier, or passes both by. -/
theorem participants_flow {heard : Bool} {prover verifier : Role} {e : ShapeEvent V}
    {kind : FlowKind} {giver : Role} {getters : List Role}
    (ofClass : e.cls = .flow kind giver getters)
    (decided : participants heard prover verifier e = none) :
    (giver = prover ∧ verifier ∈ getters) ∨
      (giver ≠ prover ∧ giver ≠ verifier ∧ prover ∉ getters ∧ verifier ∉ getters) := by
  unfold participants at decided
  rw [ofClass] at decided
  dsimp only at decided
  by_cases holds : (giver = prover ∧ verifier ∈ getters) ∨
      (giver ≠ prover ∧ giver ≠ verifier ∧ prover ∉ getters ∧ verifier ∉ getters)
  · exact holds
  · rw [ite_eq_right holds] at decided
    cases decided

/-- Where a coin has the participants of a scheme with a proof: nobody hears it, or the
transcript derives it and it is the verifier's with the prover among its hearers. -/
theorem participants_coin {heard : Bool} {prover verifier : Role} {e : ShapeEvent V}
    {law : V.LawKey} {owner : Role} {hearers : List Role}
    (ofClass : e.cls = .given (.coin law) owner hearers)
    (decided : participants heard prover verifier e = none) :
    hearers = [] ∨ (heard = true ∧ owner = verifier ∧ prover ∈ hearers) := by
  unfold participants at decided
  rw [ofClass] at decided
  dsimp only at decided
  by_cases holds : hearers = [] ∨ (heard = true ∧ owner = verifier ∧ prover ∈ hearers)
  · exact holds
  · rw [ite_eq_right holds] at decided
    cases decided

/-- **A commit line with the `answer` of its kind**: the line, and the function that the
line's `answer` names, from a data and a position to a row. -/
structure Lines.Commit (V : Vocabulary) (fns : List (FnHeader V)) where
  line : Commitment
  data : V.Ty
  position : V.Ty
  row : V.Ty
  answer : SafeFnRef V fns [data, position] [row]

/-- **A request that a commit line serves**: the line, the request's form, and the member of
the line's module at the form's signature. -/
structure Lines.Request (V : Vocabulary) (fns : List (FnHeader V)) where
  line : Commitment
  form : CommitForm V
  member : SafeFnRef V fns form.ins [form.out]

/-- The key of a request that a commit line serves: the line's, for the request's form. -/
def Lines.Request.key {fns : List (FnHeader V)} (r : Lines.Request V fns) : Key :=
  r.form.keyOf r.line

/-- **The request of a commit line at an event**, in a scheme with a commit line: the line and
the request's form, where the event is a request that nobody hears with the key and the types
of a request of a line (`CommitForm.ofRequest`), and is not the verifier's unless it is a
`check`; the check that it fails otherwise. None at an event that is no request, and at every
event of a scheme with no commit line, whose requests are asked below. This is the one text
of the rule: the resolution refuses by it (`asksProved`), and a record's check compares its
table with what the rule finds (`Lines.Data.serves`). -/
def requestedAt (declaration : Declaration) (verifier : Role) (e : ShapeEvent V) :
    Except Resolution.Check (Option (Commitment × CommitForm V)) :=
  match e.cls with
  | .given (.request key) owner hearers =>
      if declaration.commits.isEmpty then .ok none
      else if hearers ≠ [] then .error .commitRequest
      else
        match declaration.commits.findSome? fun line =>
            (CommitForm.ofRequest line key e.ins e.τ).map fun form => (line, form) with
        | none => .error .commitRequest
        | some (line, form) =>
            if form.isCheck = true ∨ owner ≠ verifier then .ok (some (line, form))
            else .error .commitOwner
  | _ => .ok none

/-- The requests of the commit lines among events, each by its site, its line and its form. -/
def requestsOf (declaration : Declaration) (verifier : Role) (events : List (ShapeEvent V)) :
    List (Site × Commitment × CommitForm V) :=
  events.filterMap fun e =>
    match requestedAt declaration verifier e with
    | .ok (some (line, form)) => some (e.site, line, form)
    | _ => none


/-- **A declaration resolved against an admitted program, as data**: the entry, the prover and
the verifier, the transcript's part when the construction is derived, the layout with the type
of its units, which is not linear, and the tables of the transport. `written` is every
message of the prover to the verifier that the proof holds and every coin that it carries, by
its slot and its type; `leaves` the layout's leaves, by their type, for the types of `written`
(a type's writer and reader are the composition over them, `Format.compose`); `compared` the
layout's equality for a carried coin;
`wire` what a layout that is read whole reads, in order; `recovered` the definition that
computes a message that the proof omits, from the statement and the values of `wire`.
`commits` is the commit lines, each with the `answer` of its kind, and `requests` the member of
a line's module for each request of the entry that a line serves.
`parties` is that every event of the entry has the participants of a scheme with a proof
(`participants`): the resolution decides it once, where it names the two roles, and the record
holds what it found. -/
structure Lines.Data (V : Vocabulary) where
  admitted : Admitted V
  declaration : Declaration
  entry : ProtocolHeader V
  callee : Member admitted.program.headers.protocols entry
  prover : Role
  verifier : Role
  apart : prover ≠ verifier
  derived : Option (Lines.Derived V admitted.program.headers.fns (samplerOperands prover entry))
  parties : ∀ e ∈ entry.shape.events [] id, participants derived.isSome prover verifier e = none
  layout : Layout
  unitTy : V.Ty
  unitFree : Ty.isLinear V unitTy = false
  written : List (Slot × V.Ty)
  leaves : LeafTable V admitted.program.headers.fns unitTy
  compared : SlotTable V fun τ => TypedFnRef V admitted.program.headers.fns [τ, τ] [.bool]
  wire : List (Slot × V.Ty)
  recovered : SlotTable V fun τ =>
    SafeFnRef V admitted.program.headers.fns
      (statementOf entry prover verifier ++ wire.map (·.2)) [τ]
  commits : List (Lines.Commit V admitted.program.headers.fns)
  requests : List (Lines.Request V admitted.program.headers.fns)

/-- The type of the transcript's part of a record. -/
abbrev Lines.Data.DerivedPart (D : Lines.Data V) : Type :=
  Lines.Derived V D.admitted.program.headers.fns (samplerOperands D.prover D.entry)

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

/-- **The cover at an event of the shape**: a message of the prover to the verifier is
recovered where the layout recovers its site, and is written and not recovered elsewhere, and
is among what is absorbed where the transcript absorbs it; a coin of the verifier that the
prover hears has its draw, for its law, and is held and compared where the layout carries its
site, and has no equality elsewhere (what the writer writes of a run is then what the reader
reads ahead, entry for entry: `Lines.heldOf` against `wire`); a coin of the prover that nobody
hears has the definition that derives it, where the scheme declares one. Where two coins at
one slot and one type have different laws, the table's entry is of one of them and the other
is not covered. -/
def coversEvent (e : ShapeEvent V × Bool) : Bool :=
  let slot := Slot.ofSite e.1.site
  match e.1.cls with
  | .flow kind giver getters =>
      if giver = D.prover ∧ D.verifier ∈ getters then
        (if (D.layout.recover.lookup e.1.site).isSome then
            (D.recovered.find slot e.1.τ).isSome
          else decide ((slot, e.1.τ) ∈ D.written) && (D.recovered.find slot e.1.τ).isNone) &&
        (match D.derived with
          | some d => !e.2 || (d.absorbed.find slot e.1.τ).any fun found => decide (found = kind)
          | none => true)
      else true
  | .given (.coin law) owner hearers =>
      if owner = D.verifier ∧ D.prover ∈ hearers then
        (match D.derived with
          | some d => (d.derived.find slot e.1.τ).any fun found => decide (found.1 = law)
          | none => true) &&
        (if e.1.site ∈ D.layout.carry then
            decide ((slot, e.1.τ) ∈ D.written) && (D.compared.find slot e.1.τ).isSome
          else (D.compared.find slot e.1.τ).isNone)
      else if owner = D.prover ∧ hearers = [] then
        D.declaration.samples.isEmpty ||
          (match D.derived with
            | some d => (d.sampled.find slot e.1.τ).any fun found => decide (found.1 = law)
            | none => false)
      else true
  | .given (.request _) _ _ => true

/-- **The cover of the transcript's part**: the suite's unit layout has a leaf for every leaf
type of a label, of each input of the statement and of each message that is absorbed; the
suite has a `squeeze` at the reach of every derived coin, and the definition that derives a
sample at the reach of every sample that reads a unit; the label of a message at each slot
that is absorbed, of a draw at each slot that has a plan, and of each input of the statement
is shorter than `2^64` bytes, which the format of a label asks, so that with those leaves the
unit layout writes every label that the line computes; two messages that are absorbed at one
site have one type, since the label of a message names its site alone; two derived coins at
one site have one type, one law and one reach, since a coin's question names its site and its
reach. -/
def coversDerived (d : D.DerivedPart) : Bool :=
  ((bytesTy :: statementOf D.entry D.prover D.verifier ++ d.absorbed.map (·.2.1)).all
    fun absorbed => absorbed.leafTypes.all fun leaf => (d.units.find leaf).isSome) &&
  (d.derived.all fun coin => (d.squeezes.find (Draw.reach coin.2.2.2)).isSome) &&
  (d.sampled.all fun coin =>
    Draw.reach coin.2.2.2 = 0 || (d.samplers.find (Draw.reach coin.2.2.2)).isSome) &&
  (d.absorbed.all fun entry =>
    decide ((msgLabel entry.1.site).length < Format.naturalBound)) &&
  (d.derived.all fun entry =>
    decide ((drawLabel entry.1.site).length < Format.naturalBound)) &&
  ((List.range (statementOf D.entry D.prover D.verifier).length).all fun i =>
    decide ((stmtLabel i).length < Format.naturalBound)) &&
  (d.absorbed.all fun entry => d.absorbed.all fun other =>
    decide (entry.1.site = other.1.site → entry.2.1 = other.2.1)) &&
  (d.derived.all fun entry => d.derived.all fun other =>
    decide (entry.1.site = other.1.site →
      entry.2.1 = other.2.1 ∧ entry.2.2.1 = other.2.2.1 ∧
        Draw.reach entry.2.2.2 = Draw.reach other.2.2.2))

/-- **The tables have an entry for every event that a line reads, a recovery at a message
exactly where the layout recovers it, and an equality at a heard coin exactly where the layout
carries it** (`coversEvent`, at every event); every leaf type of a type that the proof holds
has a leaf in the table; the transcript's part is covered (`coversDerived`); `wire` is the
shape's order; and the proof holds every value that has an equality. `Lines.Covered` is the
same, clause by clause and by name. -/
def covers : Bool :=
  D.events.all D.coversEvent &&
  (D.written.all fun held => held.2.leafTypes.all fun leaf => (D.leaves.find leaf).isSome) &&
  (match D.derived with
    | some d => D.coversDerived d
    | none => true) &&
  decide (D.wire = wireOf D.entry D.prover D.verifier D.layout) &&
  D.compared.all fun entry => decide ((entry.1, entry.2.1) ∈ D.written)

/-- **The transport's tables hold members of the declared layout**: the writer and the reader
of each leaf, and the equality of each compared entry, are definitions that the layout's
module names at that slot, by the key of the reference's header. A law of the layout's module
is then a law of the record's leaves. -/
def ofLayout : Bool :=
  (D.leaves.all fun entry =>
    decide ((LayoutSlot.write, entry.2.write.hdr.key) ∈ D.layout.module.members) &&
      decide ((LayoutSlot.read, entry.2.read.hdr.key) ∈ D.layout.module.members)) &&
  D.compared.all fun entry =>
    decide ((LayoutSlot.equal, entry.2.2.hdr.key) ∈ D.layout.module.members)

/-- The instance of each line's module that the requests of the table are at. -/
def instances : List (Commitment × CommitInstance V) :=
  CommitInstance.ofLines D.declaration.commits (D.requests.map fun r => (r.line, r.form))

/-- **The requests' table serves the requests of the commit lines, and nothing else**: the
declaration's lines are apart (`checkCommitLines`); the lines are the declaration's, each with
the function that its `answer` names; every entry has a member that its line's module names
at the form's slot, is at the types of its line's `answer`, and is within its line's instance
(`CommitForm.withinLine`); and, where the declaration has a commit line, every event of the
entry's shape is a request of a line or no request by the rule of `requestedAt`, and the
table is the requests that the rule finds, each by its line and its form, in the events'
order. A declaration with no commit line has no entry: its requests are asked below. -/
def serves : Bool :=
  let instances := D.instances
  checkCommitLines D.declaration &&
  decide (D.commits.map (·.line) = D.declaration.commits) &&
  (D.commits.all fun c => decide (c.answer.hdr.key = c.line.answer)) &&
  (D.requests.all fun r =>
    decide ((r.form.slot, r.member.hdr.key) ∈ r.line.scheme.members) &&
      (D.commits.any fun c => decide (c.line = r.line) && r.form.fits c.data c.position c.row) &&
      r.form.withinLine instances r.line) &&
  (D.declaration.commits.isEmpty ||
    ((D.entry.shape.events [] id).all fun e =>
        (requestedAt D.declaration D.verifier e).isOk) &&
      decide (D.requests.map (fun r => (r.line, r.form)) =
        (requestsOf D.declaration D.verifier (D.entry.shape.events [] id)).map (·.2)))

end Lines.Data

/-- The roles that hold a guard of the reason `abort` in a shape, through its applications,
each renamed as the events of the shape are. -/
def abortHolders : (rename : Role → Role) → Shape V → List Role
  | _, .nil => []
  | rename, .event _ _ _ _ rest => abortHolders rename rest
  | rename, .choice _ _ arms rest => armsAbortHolders rename arms ++ abortHolders rename rest
  | rename, .loop _ _ body rest => abortHolders rename body ++ abortHolders rename rest
  | rename, .apply _ _ roles inner rest =>
      abortHolders (fun j => rename ((RoleMap.ofRoles roles).to j)) inner ++ abortHolders rename rest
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
transport's tables hold members of the declared layout (`Lines.Data.ofLayout`), and that the
requests' table serves the requests of the declaration's commit lines and nothing else
(`Lines.Data.serves`). A record made by hand does not skip them. -/
structure Lines (V : Vocabulary) extends Lines.Data V where
  covered : toData.covers = true
  inScope : checkNonInteractiveScope entry prover declaration = true
  sites : checkLayoutSites entry (entry.shape.events [] id) prover verifier layout = true
  closed : runsAndBinds admitted.program entry declaration prover verifier derived.isSome = none
  ofLayout : toData.ofLayout = true
  served : toData.serves = true

/-- **The checks of a scheme with a proof that read no member**, in their order: the scope of
the retry and of the guards with the reason `abort`, the sites that the layout carries and
recovers, and what the scheme runs and binds. The first that fails, or none. -/
def closing (program : Typed V) (entry : ProtocolHeader V) (declaration : Declaration)
    (prover verifier : Role) (layout : Layout) (bound : Bool) : Option Resolution.Check :=
  if checkNonInteractiveScope entry prover declaration = true then
    if checkLayoutSites entry (entry.shape.events [] id) prover verifier layout = true then
      runsAndBinds program entry declaration prover verifier bound
    else some .layoutSites
  else some .scope

/-- Where none of those checks fails, each of the three holds. -/
theorem closing_none {program : Typed V} {entry : ProtocolHeader V} {declaration : Declaration}
    {prover verifier : Role} {layout : Layout} {bound : Bool}
    (passed : closing program entry declaration prover verifier layout bound = none) :
    checkNonInteractiveScope entry prover declaration = true ∧
      checkLayoutSites entry (entry.shape.events [] id) prover verifier layout = true ∧
      runsAndBinds program entry declaration prover verifier bound = none := by
  unfold closing at passed
  split at passed
  · next inScope =>
      split at passed
      · next sites => exact ⟨inScope, sites, passed⟩
      · cases passed
  · cases passed

/-- **The data with the propositions of a `Lines`**, where each holds; the refusal of the first
that does not. The six are decided here and nowhere else in the resolution. -/
def Lines.Data.checked (D : Lines.Data V) : Except Resolution.Refusal (Lines V) :=
  match closed : closing D.admitted.program D.entry D.declaration D.prover D.verifier D.layout
      D.derived.isSome with
  | some check => Resolution.refuse D.declaration.key check
  | none =>
      if covered : D.covers = true then
        if ofLayout : D.ofLayout = true then
          if served : D.serves = true then
            .ok { toData := D, covered, inScope := (closing_none closed).1,
                  sites := (closing_none closed).2.1, closed := (closing_none closed).2.2,
                  ofLayout, served }
          else Resolution.refuse D.declaration.key .served
        else Resolution.refuse D.declaration.key .members
      else Resolution.refuse D.declaration.key .covered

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

/-- What the proof holds at an event: a message of the prover to the verifier that the layout
does not recover, and a coin of the verifier that the prover hears at a site that the layout
carries, by its site and its type. -/
def heldAt (layout : Layout) (prover verifier : Role) (e : ShapeEvent V) : Option (Site × V.Ty) :=
  let held : Bool :=
    match e.cls with
    | .flow _ giver getters =>
        decide (giver = prover ∧ verifier ∈ getters ∧ (layout.recover.lookup e.site).isNone)
    | .given (.coin _) owner hearers =>
        decide (owner = verifier ∧ prover ∈ hearers ∧ e.site ∈ layout.carry)
    | .given (.request _) _ _ => false
  if held then some (e.site, e.τ) else none

/-- A message of the prover to the verifier that the transcript absorbs, with its kind. -/
def absorbedAt (prover verifier : Role) (e : ShapeEvent V × Bool) :
    Option (Site × V.Ty × FlowKind) :=
  match e.1.cls with
  | .flow kind giver getters =>
      if giver = prover ∧ verifier ∈ getters ∧ e.2 = true then some (e.1.site, e.1.τ, kind)
      else none
  | _ => none

/-- The law of a coin that a derived scheme's transcript derives: a coin of the verifier that
the prover hears. -/
def derivedAt (prover verifier : Role) (e : ShapeEvent V) : Option V.LawKey :=
  match e.cls with
  | .given (.coin law) owner hearers =>
      if owner = verifier ∧ prover ∈ hearers then some law else none
  | _ => none

/-- The law of a coin that a scheme with a declared sampler derives for the prover: a coin of
the prover that nobody hears. -/
def sampledAt (prover : Role) (e : ShapeEvent V) : Option V.LawKey :=
  match e.cls with
  | .given (.coin law) owner [] => if owner = prover then some law else none
  | _ => none

/-- **What a scheme with a proof asks of its modules**, read from the entry's shape and the
declaration's lines with no member looked up: who proves and who verifies; the layout; what
the proof holds, by site and type (the layout's leaves are asked at the leaf types of these);
and, of a derived scheme, the statement's types and the messages that the transcript absorbs
(the leaves of the suite's unit layout are asked at the leaf types of a label and of these),
the coins that it derives, each with its law and its type (where the suite binds no decoder
to the coin's law, its decoders and `squeeze` are asked by the plan of the type,
`DrawPlan.of`; a decoder bound to the law gives the coin whole, at its own count), and, where
the scheme declares a sampler, the coins of the prover that nobody hears. The resolution
looks each of these up; who writes a declaration reads them to know which members to name.
The layout is the declaration's, as written. -/
structure Asks (V : Vocabulary) where
  prover : Role
  verifier : Role
  apart : prover ≠ verifier
  layout : Layout
  held : List (Site × V.Ty)
  statement : List V.Ty
  absorbed : List (Site × V.Ty × FlowKind)
  derived : List (Site × V.LawKey × V.Ty)
  sampled : List (Site × V.LawKey × V.Ty)
  requested : List (Site × Commitment × CommitForm V)

/-- The leaf types that the statement of a derived scheme asks of the suite's unit layout:
those of a label and of each input of the statement. -/
def Asks.statementLeaves (asked : Asks V) : List (Option Site × V.Ty) :=
  (bytesTy :: asked.statement).flatMap fun τ => τ.leafTypes.map fun leaf => (none, leaf)

/-- The leaf types that the absorbed messages ask of the suite's unit layout, each at the site
of its message. -/
def Asks.messageLeaves (asked : Asks V) : List (Option Site × V.Ty) :=
  asked.absorbed.flatMap fun message =>
    message.2.1.leafTypes.map fun leaf => (some message.1, leaf)

/-- The leaf types that what the proof holds asks of the layout, each at the site of what is
held. -/
def Asks.heldLeaves (asked : Asks V) : List (Option Site × V.Ty) :=
  asked.held.flatMap fun entry => entry.2.leafTypes.map fun leaf => (some entry.1, leaf)

/-- Whether a scheme that declares a sampler has a linear input of the prover: a sampler reads
the inputs that the prover holds, and a linear value is read once. -/
def samplerReadsLinear (entry : ProtocolHeader V) (declaration : Declaration) (prover : Role) :
    Bool :=
  !declaration.samples.isEmpty && (held prover entry.ins).any (Ty.isLinear V)

/-- The types that a recovery reads: the statement's, and those of what the proof holds. -/
def recoveryOperands (entry : ProtocolHeader V) (prover verifier : Role) (layout : Layout) :
    List V.Ty :=
  statementOf entry prover verifier ++ (wireOf entry prover verifier layout).map (·.2)

/-- Whether a layout that recovers a message has a linear value among what a recovery reads. -/
def recoveryReadsLinear (entry : ProtocolHeader V) (prover verifier : Role) (layout : Layout) :
    Bool :=
  !layout.recover.isEmpty && (recoveryOperands entry prover verifier layout).any (Ty.isLinear V)

/-- **What a scheme with a proof asks**, derived where `derived` holds: who proves and who
verifies, who takes part in each event, that each request is a commit line's where the scheme has one
(`requestedAt`) and is within its line's instance of its module (`CommitForm.withinLine`),
that it has a layout, and then the lists of `Asks`. The refusals are the first of the
resolution of such a scheme, in its order. -/
def asksProved (entry : ProtocolHeader V) (declaration : Declaration) (derived : Bool) :
    Except Resolution.Refusal (Asks V) :=
  let events := entry.shape.events [] id
  match roles : proverAndVerifier entry declaration with
  | none => Resolution.refuse declaration.key .roles
  | some (prover, verifier) =>
      match events.findSome? fun e =>
          (participants derived prover verifier e).map fun check => (check, e.site) with
      | some (check, site) => Resolution.refuse declaration.key check site
      | none =>
          match events.findSome? fun e =>
              match requestedAt declaration verifier e with
              | .error check => some (check, e.site)
              | .ok _ => none with
          | some (check, site) => Resolution.refuse declaration.key check site
          | none =>
          let requested := requestsOf declaration verifier events
          let instances := CommitInstance.ofLines declaration.commits (requested.map (·.2))
          match requested.findSome? fun asked =>
              if asked.2.2.withinLine instances asked.2.1 then none else some asked.1 with
          | some site => Resolution.refuse declaration.key .commitRequest site
          | none =>
          match declaration.layout with
          | none => Resolution.refuse declaration.key .layout
          | some layout =>
              .ok
                { prover, verifier, apart := proverAndVerifier_apart roles, layout,
                  requested,
                  held := events.filterMap (heldAt layout prover verifier),
                  statement := statementOf entry prover verifier,
                  absorbed :=
                    if derived then
                      (entry.shape.eventsWithAbsorb prover verifier [] id false).filterMap
                        (absorbedAt prover verifier)
                    else [],
                  derived :=
                    if derived then
                      events.filterMap fun e =>
                        (derivedAt prover verifier e).map fun law => (e.site, law, e.τ)
                    else [],
                  sampled :=
                    if declaration.samples.isEmpty then []
                    else
                      events.filterMap fun e =>
                        (sampledAt prover e).map fun law => (e.site, law, e.τ) }

/-- **What a scheme with a proof is asked was decided of every event**: each event of the
entry has the participants of such a scheme, for the two roles that the answer names. -/
theorem asksProved_participants {entry : ProtocolHeader V} {declaration : Declaration}
    {derived : Bool} {asked : Asks V} (ok : asksProved entry declaration derived = .ok asked) :
    ∀ e ∈ entry.shape.events [] id, participants derived asked.prover asked.verifier e = none := by
  unfold asksProved at ok
  split at ok
  · cases ok
  · rename_i prover verifier roles
    dsimp only at ok
    cases found : (entry.shape.events [] id).findSome? fun e =>
        (participants derived prover verifier e).map fun check => (check, e.site) with
    | some hit =>
        rw [found] at ok
        cases ok
    | none =>
        rw [found] at ok
        dsimp only at ok
        split at ok
        · cases ok
        · split at ok
          · cases ok
          · cases layout : declaration.layout with
          | none => rw [layout] at ok; cases ok
          | some given =>
            rw [layout] at ok
            cases ok
            intro e inside
            have here := List.findSome?_eq_none_iff.mp found e inside
            cases decided : participants derived prover verifier e with
            | none => rfl
            | some check => rw [decided] at here; cases here

/-- **The leaves of a unit layout for the leaf types that are asked**, each at the site of
what asks for it, if it has one: a leaf type that the table has is not looked up again, and
one for which `find` has no writer and reader is refused, for the given check, at its site. -/
def resolveLeaves {fns : List (FnHeader V)} {unitTy : V.Ty}
    (find : (leaf : V.Ty) → Option (LeafRef V fns unitTy leaf)) (declKey : Key)
    (check : Resolution.Check) :
    List (Option Site × V.Ty) → LeafTable V fns unitTy →
    Except Resolution.Refusal (LeafTable V fns unitTy)
  | [], table => .ok table
  | (site, leaf) :: rest, table =>
      match table.find leaf with
      | some _ => resolveLeaves find declKey check rest table
      | none =>
          match find leaf with
          | some found => resolveLeaves find declKey check rest (table ++ [⟨leaf, found⟩])
          | none => Resolution.refuse declKey check site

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

/-- **Each commit line with the `answer` of its kind**; a line whose `answer` names no
function from a data and a position to a row is refused. -/
def resolveCommits (a : Admitted V) (declKey : Key) :
    List Commitment → Except Resolution.Refusal (List (Lines.Commit V a.program.headers.fns))
  | [] => .ok []
  | line :: rest =>
      match findCommitAnswer a line.answer with
      | some ⟨data, position, row, answer⟩ => do
          let more ← resolveCommits a declKey rest
          .ok (⟨line, data, position, row, answer⟩ :: more)
      | none => Resolution.refuse declKey .commitAnswer

/-- **The member that serves each request of a commit line** that the scheme asks
(`Asks.requested`), in the requests' order: the request is at the types of the `answer` of
its line's kind, and the line's module has the member at the request's form. -/
def resolveRequests (a : Admitted V) (declKey : Key)
    (commits : List (Lines.Commit V a.program.headers.fns)) :
    List (Site × Commitment × CommitForm V) →
      Except Resolution.Refusal (List (Lines.Request V a.program.headers.fns))
  | [] => .ok []
  | (site, line, form) :: rest =>
      if commits.any fun c => decide (c.line = line) && form.fits c.data c.position c.row then
        match findCommitMember a line.scheme form with
        | some member => do
            let more ← resolveRequests a declKey commits rest
            .ok (⟨line, form, member⟩ :: more)
        | none => Resolution.refuse declKey .commitMember site
      else Resolution.refuse declKey .commitAnswer site

/-- The draw of a coin of the prover that nobody hears, under the suite, with the coin's law:
by the decoder that the suite binds to the law, or by the coin's type. -/
def resolveSampled (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (bounds : List (Key × Nat)) (unitTy : V.Ty) (prover : Role) (declKey : Key)
    (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) × (V.LawKey × Draw V a.program.headers.fns unitTy τ)))) :=
  match sampledAt prover e with
  | some law =>
      match findCoinDraw enc a suite bounds unitTy law e.τ with
      | some draw => .ok (some (Slot.ofSite e.site, ⟨e.τ, (law, draw)⟩))
      | none => Resolution.refuse declKey .samplerLaw e.site
  | none => .ok none

/-- **The declared sampler at each reach that is asked**, each at the site of the coin whose
draw asks for it: a reach that the table has is not looked up again, and one at which none of
the declared definitions has the sampler's signature is refused at its site. -/
def resolveSamplers (a : Admitted V) (keys : List Key) (operands : List V.Ty) (unitTy : V.Ty)
    (declKey : Key) :
    List (Site × Nat) → SamplerTable V a.program.headers.fns operands unitTy →
    Except Resolution.Refusal (SamplerTable V a.program.headers.fns operands unitTy)
  | [], table => .ok table
  | (site, count) :: rest, table =>
      match table.find count with
      | some _ => resolveSamplers a keys operands unitTy declKey rest table
      | none =>
          match keys.findSome? fun key =>
              findTypedFnRef a key operands [.seq unitTy (some count)] with
          | some found =>
              resolveSamplers a keys operands unitTy declKey rest (table ++ [⟨count, found⟩])
          | none => Resolution.refuse declKey .samplerSignature site

/-- **What a derived coin's law must be, read from the vocabulary alone**: it has a signature,
its output is the coin's type, and it has no operand. The check that fails, or none. -/
def lawRefusal (law : V.LawKey) (τ : V.Ty) : Option Resolution.Check :=
  match V.law law with
  | none => some .law
  | some signature =>
      if signature.out = τ then
        match signature.ins with
        | [] => none
        | _ :: _ => some .lawOperands
      else some .lawType

/-- The draw of a coin of the verifier that the prover hears: the law has a signature, its
output is the coin's type, it has no operand (`lawRefusal`), and the coin has a draw under the
suite. -/
def resolveLaw (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (bounds : List (Key × Nat)) (unitTy : V.Ty) (prover verifier : Role) (declKey : Key)
    (e : ShapeEvent V) :
    Except Resolution.Refusal
      (Option (Slot × ((τ : V.Ty) × (V.LawKey × Draw V a.program.headers.fns unitTy τ)))) :=
  match derivedAt prover verifier e with
  | some law =>
      match lawRefusal law e.τ with
      | some check => Resolution.refuse declKey check e.site
      | none =>
          match findCoinDraw enc a suite bounds unitTy law e.τ with
          | some draw => .ok (some (Slot.ofSite e.site, ⟨e.τ, (law, draw)⟩))
          | none => Resolution.refuse declKey .lawMember e.site
  | none => .ok none

/-- **The suite's `squeeze` at each reach that is asked**, each at the site of the coin whose
draw asks for it: a reach that the table has is not looked up again, and one at which the
suite has no `squeeze` is refused at its site. -/
def resolveSqueezes (a : Admitted V) (suite : ModuleRef) (stateTy unitTy : V.Ty) (declKey : Key) :
    List (Site × Nat) → SqueezeTable V a.program.headers.fns stateTy unitTy →
    Except Resolution.Refusal (SqueezeTable V a.program.headers.fns stateTy unitTy)
  | [], table => .ok table
  | (site, count) :: rest, table =>
      match table.find count with
      | some _ => resolveSqueezes a suite stateTy unitTy declKey rest table
      | none =>
          match findSuiteSqueeze a suite stateTy unitTy count with
          | some found =>
              resolveSqueezes a suite stateTy unitTy declKey rest (table ++ [⟨count, found⟩])
          | none => Resolution.refuse declKey .suiteSqueeze site

/-- The bytes that a derived scheme's transcript starts on (`resolveSessionBytes`, injective
in the tag and the scheme by `resolveSessionBytes_injective`); the refusal of a tag names its
check: an empty tag, or a number of it that is no byte. -/
def resolveSession (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (tag : Option (List Nat)) :
    Except Resolution.Refusal ((bs : List Nat) ×' (∀ b, b ∈ bs → b < 256)) :=
  match resolveSessionBytes enc a declaration tag with
  | .ok bytes => .ok bytes
  | .error .empty => Resolution.refuse declaration.key .sessionTag
  | .error .notBytes => Resolution.refuse declaration.key .sessionBytes

/-- **The transcript's part of a derived scheme**, from what the scheme asks: the bytes of the
session, the suite's start and absorption, the leaves of its unit layout for a label, for each
input of the statement and for each message that is absorbed, the draw of each coin of the
verifier that the prover hears, and the suite's `squeeze` at the reaches of those draws; and,
where the scheme declares samplers, the draw of each coin of the prover that nobody hears and
the sampler at the reaches of those draws. -/
def resolveDerived (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (asked : Asks V) (suite : ModuleRef)
    (tag : Option (List Nat)) (bounds : List (Key × Nat)) :
    Except Resolution.Refusal
      (Lines.Derived V a.program.headers.fns (samplerOperands asked.prover entry)) := do
  let events := entry.shape.events [] id
  let ⟨session, sessionBytes⟩ ← resolveSession enc a declaration tag
  if !checkDrawBounds suite bounds then
    Resolution.refuse declaration.key .drawBounds
  else if !declaration.samples.all (fun key =>
      match a.program.find key with
      | some (.fn _) => true
      | _ => false) then
    Resolution.refuse declaration.key .sampler
  else if samplerReadsLinear entry declaration asked.prover then
    Resolution.refuse declaration.key .samplerInputs
  else
    match findSuiteStart a suite with
    | none => Resolution.refuse declaration.key .suiteStart
    | some ⟨stateTy, start⟩ =>
        match findSuiteAbsorb a suite stateTy with
        | none => Resolution.refuse declaration.key .suiteAbsorb
        | some ⟨suiteUnit, absorb⟩ => do
            let ofStatement ←
              resolveLeaves (findSuiteLeaf a suite suiteUnit) declaration.key .statementUnits
                asked.statementLeaves []
            let units ←
              resolveLeaves (findSuiteLeaf a suite suiteUnit) declaration.key .messageUnits
                asked.messageLeaves ofStatement
            let derived ←
              eachEvent
                (resolveLaw enc a suite bounds suiteUnit asked.prover asked.verifier
                  declaration.key)
                events
            let squeezes ←
              resolveSqueezes a suite stateTy suiteUnit declaration.key
                (reachesAsked asked.derived derived) []
            let sampled ←
              if declaration.samples.isEmpty then .ok []
              else
                eachEvent
                  (resolveSampled enc a suite bounds suiteUnit asked.prover declaration.key)
                  events
            let samplers ←
              resolveSamplers a declaration.samples (samplerOperands asked.prover entry)
                suiteUnit declaration.key
                ((reachesAsked asked.sampled sampled).filter (·.2 ≠ 0)) []
            .ok ⟨suite, stateTy, suiteUnit, start, absorb, session, sessionBytes, units,
              asked.absorbed.map fun message =>
                (Slot.ofSite message.1, ⟨message.2.1, message.2.2⟩),
              derived, squeezes, sampled, samplers⟩

/-- **The resolution of a scheme with a proof**, authored where `transcript` is none and
derived from the suite and the tag given otherwise: what the scheme asks (`asksProved`: who
proves and who verifies, two roles; who takes part in each event; the layout), then the
lookup of each member that is asked for (the layout with its unit and its tables, the
transcript's part), and the propositions of a `Lines`. -/
def resolveProved (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
    (transcript : Option (ModuleRef × Option (List Nat) × List (Key × Nat))) :
    Except Resolution.Refusal (Lines V) :=
  let events := entry.shape.events [] id
  match asks : asksProved entry declaration transcript.isSome with
  | .error refusal => .error refusal
  | .ok asked =>
      match findLayoutUnit a asked.layout.module with
      | none => Resolution.refuse declaration.key .layoutUnit
      | some ⟨unitTy, ⟨unitFree⟩⟩ => do
          let written := asked.held.map fun entry => (Slot.ofSite entry.1, entry.2)
          let leaves ←
            resolveLeaves (findLayoutLeaf a asked.layout.module unitTy) declaration.key .written
              asked.heldLeaves []
          let compared ←
            eachEvent
              (resolveCompared a asked.layout asked.prover asked.verifier declaration.key) events
          let wire := wireOf entry asked.prover asked.verifier asked.layout
          let operands := statementOf entry asked.prover asked.verifier ++ wire.map (·.2)
          if recoveryReadsLinear entry asked.prover asked.verifier asked.layout then
            Resolution.refuse declaration.key .recoveryInputs
          else do
            let recovered ←
              eachEvent
                (resolveRecovered a asked.layout operands asked.prover asked.verifier
                  declaration.key)
                events
            let commits ← resolveCommits a declaration.key declaration.commits
            let requests ← resolveRequests a declaration.key commits asked.requested
            match transcript, asksProved_participants asks with
            | none, parties =>
                Lines.Data.checked
                  { admitted := a, declaration, entry, callee, prover := asked.prover,
                    verifier := asked.verifier, apart := asked.apart, derived := none, parties,
                    layout := asked.layout, unitTy, unitFree, written, leaves, compared, wire,
                    recovered, commits, requests }
            | some (suite, tag, bounds), parties => do
                let found ← resolveDerived enc a declaration entry asked suite tag bounds
                Lines.Data.checked
                  { admitted := a, declaration, entry, callee, prover := asked.prover,
                    verifier := asked.verifier, apart := asked.apart, derived := some found,
                    parties, layout := asked.layout, unitTy, unitFree, written, leaves,
                    compared, wire, recovered, commits, requests }

/-- **How a declaration is made into a scheme**: run as it is (interactive), or with a proof,
of an entry of the program, with the suite, the tag and the bounds where it is derived. -/
inductive Declaration.Made (a : Admitted V) where
  | interactive
  | proved (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
      (transcript : Option (ModuleRef × Option (List Nat) × List (Key × Nat)))

/-- **The first checks of a declaration**, which read its entry and its construction: the
entry is a protocol of the program; the fields are those that a scheme is given; its commit
lines are apart (`checkCommitLines`); an interactive scheme has the fields and the scope of one; an authored scheme declares no
sampler. -/
def Declaration.made (a : Admitted V) (declaration : Declaration) :
    Except Resolution.Refusal (Declaration.Made a) :=
  match a.program.findProtocol declaration.entry with
  | none => Resolution.refuse declaration.key .entry
  | some ⟨entry, callee⟩ =>
      if !checkDeclarationSupported entry declaration then
        Resolution.refuse declaration.key .fields
      else if !checkCommitLines declaration then
        Resolution.refuse declaration.key .commitLines
      else
        match declaration.construction with
        | .interactive =>
            if !checkInteractive declaration then
              Resolution.refuse declaration.key .interactiveFields
            else if !checkInteractiveScope entry declaration then
              Resolution.refuse declaration.key .interactiveScope
            else .ok .interactive
        | .authored =>
            if !declaration.samples.isEmpty then
              Resolution.refuse declaration.key .authoredSampler
            else .ok (.proved entry callee none)
        | .derived suite tag bounds => .ok (.proved entry callee (some (suite, tag, bounds)))

/-- **The resolution of a declaration against an admitted program**: none for an interactive
scheme, whose roles run as they are. -/
def Declaration.resolve (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except Resolution.Refusal (Option (Lines V)) :=
  match declaration.made a with
  | .error refusal => .error refusal
  | .ok .interactive => .ok none
  | .ok (.proved entry callee transcript) =>
      (resolveProved enc a declaration entry callee transcript).map some

/-- **What a declaration asks of its modules, before any is named**: none for an interactive
scheme; for a scheme with a proof, what `asksProved` reads from the entry's shape and the
declaration's lines.

It makes every check of the resolution that looks no member up in the declaration's modules:
the first checks of the declaration (`Declaration.made`), those of `asksProved`, the session's
tag, that neither a recovery nor a sampler reads a linear value, that the law of each derived
coin has a signature of the coin's type with no operand, and the checks that come last
(`closing`). Its refusals are refusals of the resolution; a declaration that fails two of
these checks may be refused here for another of the two than the resolution names, which
looks members up between them. A declaration that the resolution accepts is asked without a
refusal.

Nothing that it answers is read from a member: the lists are the same whatever the
declaration's modules name. The layout in the answer is the declaration's own, with its
module as written; and one check (`closing`: no function of the program has a guard of the
reason `abort`) reads the bodies of the program's functions, so a member that aborts is
refused here as it is by the resolution. -/
def Declaration.asks (a : Admitted V) (declaration : Declaration) :
    Except Resolution.Refusal (Option (Asks V)) :=
  match declaration.made a with
  | .error refusal => .error refusal
  | .ok .interactive => .ok none
  | .ok (.proved entry _ transcript) =>
      match asksProved entry declaration transcript.isSome with
      | .error refusal => .error refusal
      | .ok asked =>
          let tag : Option Resolution.Check :=
            match transcript with
            | some (_, tag, _) =>
                (sessionTagRefusal tag).map fun
                  | .empty => .sessionTag
                  | .notBytes => .sessionBytes
            | none => none
          let law : Option (Resolution.Check × Site) :=
            asked.derived.findSome? fun coin =>
              (lawRefusal coin.2.1 coin.2.2).map fun check => (check, coin.1)
          match tag, law with
          | some check, _ => Resolution.refuse declaration.key check
          | none, _ =>
              if recoveryReadsLinear entry asked.prover asked.verifier asked.layout then
                Resolution.refuse declaration.key .recoveryInputs
              else if transcript.isSome && samplerReadsLinear entry declaration asked.prover then
                Resolution.refuse declaration.key .samplerInputs
              else
                match law with
                | some (check, site) => Resolution.refuse declaration.key check site
                | none =>
                    match closing a.program entry declaration asked.prover asked.verifier
                        asked.layout transcript.isSome with
                    | some check => Resolution.refuse declaration.key check
                    | none => .ok (some asked)

end

end Zkc.Core
