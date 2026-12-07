module

public import Zkc.Core.Scheme.Resolve
public import Zkc.Core.Scheme.Line.Telling
public import Zkc.Core.Scheme.Line.Transport
public import Zkc.Core.Scheme.Line.Samples
public import Zkc.Core.Projection.Blames
public import Zkc.Core.World.Retry
public import Zkc.Core.Program.LineTag
public import Zkc.Core.Scheme.Statement
import Zkc.Core.Projection.Theorem

@[expose] public section

/-!
A scheme as its lines.

A declaration is resolved against an admitted program into data (`Declaration.resolve`,
`Scheme/Resolve.lean`): the entry, the prover and the verifier, the suite's start and
absorption with the bytes of the session, the layout with the type of its units, and, in
tables by slot, the definition of the program that a line applies at each event of the entry's
shape that it reads, each a reference with the signature that was checked. The resolution
alone gives a scheme its lines; the members of a module are looked up by
`Scheme/Lookup.lean`.

From the record, at a model, a role of the scheme is its meaning under a list of lines, under
the transport of the proof, for the prover under the retry, with the marks of every attempt
that no retry takes resolved as the protocol as written does (`Program.plain`: a role asks
the world for no mark), and for the prover under the sampler:

    prover   = sampler ( plain ( retry ( writer ( lines over the prover's meaning ))))
                                                         (`Lines.provesUnder`, `Lines.proves`)
    verifier = the proof opened; plain ( reader ( lines over the verifier's meaning );
               the transport's end )                 (`Lines.verifiesUnder`, `Lines.verifies`)

The lines are a list (`Scheme/Line.lean`), the nearest to the program first. A scheme's own
list has one line for a derived construction, the line that tells the public coins
(`Scheme/Line/Telling.lean`), and none for an authored one. `provesUnder` and `verifiesUnder`
take any list, so a line is added above or below the telling line without a new composition;
the transport hears every value that a line tells, by the value's form
(`Occurrence.addedByLine`).

The world in which the public coins are obtained is an argument that every use names
(`Challenge`). The telling line is one schedule in both (`Scheme/Line/Telling.lean`): what is
absorbed is made units by the composition over the leaves of the suite's unit layout, a label
as bytes and then the value (`Lines.Derived.unitsUnder`), and a coin is drawn by its plan
(`Lines.Derived.plan`), with the suite's decoders. Derived (`Lines.Derived.telling`): the
state is the suite's, it starts with the suite's `start` on the bytes of the session, takes
units by the suite's `absorb`, and the units of a coin are the suite's `squeeze` at the coin's
reach, applied once. Asked (`Lines.Derived.asking`): the state is the transcript, which is what
was absorbed and the reaches of the coins drawn after each absorption, in order, and the units
of a coin are the answer of the service to the bytes of the session and the transcript with
that coin, the verifier's one request for the coin, which the prover hears. A coin whose draw
reads no unit asks as the others do, for no unit. So the question holds what the suite's members
are applied to where the coins are derived, and the asked world calls neither `start` nor
`absorb` nor `squeeze`. The resolution does not know the world and asks every derived
scheme for those members, so a declaration whose suite lacks one has no lines in either world.
An authored scheme has no telling line in either world: the resolution refuses an authored
scheme with a coin that a role hears, so there is none to tell.

The retry is the function `Program.retry` around the prover under its lines and the writer, so
each attempt begins with the lines' states and with what is written as they were at its
beginning: the body that is run again is the process after the attempt's beginning, which
holds them. That an attempt that fails leaves nothing in either is by this form, and for a
prover alone, above its sampler (`Lines.provesUnder`), it is a theorem
(`Lines.provesUnder_returns`, `Scheme/LinesRetry.lean`): the retried prover returns what its
attempt that returns, under the lines and the writer from their first states, returns.

The sampler is the lowest line and has no state. It answers a coin of the prover that nobody
hears by the draw that the record holds for the coin's slot, the same kind of plan as a public
coin's, with the suite's decoders (`Draw`), read the same way (`Draw.read`); its units are the
declared sampler's at the draw's reach, applied once to the prover's inputs, the session, the
bytes of the coin's place (`encodePlace`: the tag of a sample, the frames of its path in order,
then its key) and the number of its attempt. A decoder
that gives nothing at its bound stops the prover `exhausted` at the coin. A coin that a line asks has no
entry and stops `undefined` under the sampler, until its line gives it one. The bytes of a
place name the occurrence (`encodePlace_injective`): below the retry the sampler sees the
frame of the attempt on the coin's occurrence, so a coin asked in another iteration, under
another application or in another attempt is sampled from other bytes, whatever the declared
definition does with the number of the attempt, which the bytes hold too. That a run under
the sampler is a run against a source with the samples laid over it is not stated here.

The transport is one of two (`Lines.transport`). A layout that is read as it comes
(`Lines.streaming`) writes every message and reads it back at the place reached; at the end
nothing is left. A layout that recovers a message (`Lines.compact`) does not write that
message; the verifier reads the whole proof first, in the order of the entry's events
(`Lines.wire`), and a message is then the value read for its site, or the value that the
layout's definition computes from the statement and what was read.

What a clause of a line computes in a run is the application of a definition that the
resolution holds for the event's slot and type (a member of the suite or of the layout, or the
definition that recovers a message) to values, under a label that is a literal of the site.
What it looks up in the run is the record's table at the slot of the occurrence, and for a
told value at the slot of the coin that it tells (`Slot.addedAt`); under a layout that is read
whole also the value read ahead for the slot, in the list of what was read; and it reads from
the first frame of the occurrence whether a line added the event. A slot with no entry, which
is every slot that a line added, is not absorbed, and a message or a coin there stops
`undefined`: it is never taken for the program's event at that site. The record's proposition
(`Lines.covered`) says that every event of the entry's shape that a line reads has its entry,
that a message of the prover to the verifier has a recovery at its slot and type exactly
where the layout recovers its site, and that a coin of the verifier that the prover hears has
an equality at its slot and type exactly where the layout carries its site;
that a role under its lines then never stops `undefined` is not proved. The types of what a
recovery reads are those of the statement and of the record's `wire`; the values at hand are
checked against them in the run. Beside that a clause uses the concatenation and the length of
a sequence and the equality of two numbers. The sampler's clause is the prover's alone and is
not of that kind: the bytes of a place in a loop hold the number of the iteration, which is
computed in the run.

The keys under which a line puts what it adds are the keys of its tag (`LineTag.key`): the
telling line tells under those of the construction, and the transport rejects under that of
the layout. They are apart (`LineTag.key_injective`).

For every list of lines and every typed program, each of the two roles under its sides of the
lines is a projection, with marks, of the protocol under the lines, on parts of one input
(`Lines.prover_projects`, `Lines.verifier_projects`); the sides of a scheme's own lines are
what each role makes from its part of the input (`Lines.lines_prover`, `Lines.lines_verifier`,
by `Lines.statement_same`: the two begin with one state). These are about a role under the
lines that change events; none is about the transport, the retry or the sampler.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- **The world in which a scheme's public coins are obtained**: derived from what was sent, by
the suite; or asked of a service of the world. Every use of a scheme's roles names it. -/
inductive Challenge where
  | derived
  | asked (service : Key)
deriving DecidableEq, Repr

/-- The key under which the prover tells a public coin. -/
def Lines.tellsProver : Key := LineTag.key .construction .prover
/-- The key under which the verifier tells a public coin. -/
def Lines.tellsVerifier : Key := LineTag.key .construction .verifier
/-- The key of the telling line itself: of its own stops and of the occurrences of its
draws. -/
def Lines.tells : Key := LineTag.key .construction .line
/-- The key of the transport, under which it rejects. -/
def Lines.transports : Key := LineTag.key .layout .line
/-- The key of the sampler itself: of its own stop. -/
def Lines.samples : Key := LineTag.key .samples .line

/-- The telling line's refusal of a value at an occurrence that does not cross: `refused`
there, under the line's own key. -/
def Lines.refusesAt (at_ : Occurrence) : Stop :=
  .declared .refused (at_.under (.line Lines.tells))

/-- The telling line's refusal of an input of the statement, by its number, that does not
cross. -/
def Lines.refusesStatement (i : Nat) : Stop :=
  .declared .refused ⟨[.line Lines.tells], ⟨i⟩⟩

/-- **The transcript of the asked world**, as a type: a list of entries, each the units of one
absorption with the reaches of the coins drawn after it. -/
abbrev transcriptTy (unitTy : V.Ty) : V.Ty :=
  .seq (.tuple (.cons (.seq unitTy none) (.cons (.seq .nat none) .nil))) none

/-- A transcript with one more coin, of a reach, after its last absorption. -/
def Transcript.drawn {U : Type} :
    List (List U × (List Nat × Unit)) → Nat → List (List U × (List Nat × Unit))
  | [], count => [([], ([count], ()))]
  | [last], count => [(last.1, (last.2.1 ++ [count], ()))]
  | first :: second :: rest, count => first :: Transcript.drawn (second :: rest) count

/-- A transcript with a draw has an entry. -/
theorem Transcript.drawn_ne_nil {U : Type} :
    ∀ (transcript : List (List U × (List Nat × Unit))) (count : Nat),
      Transcript.drawn transcript count ≠ []
  | [], _ => fun none_ => nomatch none_
  | [_], _ => fun none_ => nomatch none_
  | _ :: _ :: _, _ => fun none_ => nomatch none_

/-- The units of each item of a list, in order, by a way of making the units of the item at a
number; the first stop is the stop. -/
def unitsOfEach {α U : Type} (one : Nat → α → Except Stop (List U)) :
    Nat → List α → Except Stop (List (List U))
  | _, [] => .ok []
  | i, item :: rest =>
      match one i item with
      | .error why => .error why
      | .ok units =>
          match unitsOfEach one (i + 1) rest with
          | .ok more => .ok (units :: more)
          | .error why => .error why

/-- A state after each list of units in order, by a way of taking units. -/
def takeEach {σ U : Type} (take : σ → List U → Except Stop σ) : σ → List (List U) → Except Stop σ
  | s, [] => .ok s
  | s, units :: rest =>
      match take s units with
      | .ok next => takeEach take next rest
      | .error why => .error why

/-- A stop of taking units one after another is a stop of taking some of them. -/
theorem takeEach_error {σ U : Type} {take : σ → List U → Except Stop σ} {why : Stop} :
    ∀ (inputs : List (List U)) (s : σ), takeEach take s inputs = .error why →
      ∃ s' units, take s' units = .error why
  | [], _, failed => nomatch failed
  | units :: rest, s, failed => by
      unfold takeEach at failed
      cases took : take s units with
      | error stop =>
          rw [took] at failed
          cases failed
          exact ⟨s, units, took⟩
      | ok next =>
          rw [took] at failed
          exact takeEach_error rest next failed

variable (M : Model V)

namespace Lines

variable (L : Lines V)

/-- The functions of the program, at the model. -/
abbrev fnTable : FnTable M L.admitted.program.headers.fns :=
  Defs.fnTable M L.admitted.program.defs

/-- **The format of a type under the suite's unit layout, at a model**: the composition over
the record's leaves of it. -/
def Derived.format (d : L.DerivedPart) (τ : V.Ty) :
    Format LayoutRefusal (M.Val d.unitTy) (M.Val τ) :=
  Format.compose M.toCarriers (d.units.leaves M (L.fnTable M)) .unfit .unread τ

/-- The units of a label: its bytes, by the format of a collection of bytes. A refusal is the
stop that is given. -/
def Derived.labelUnits (d : L.DerivedPart) (refused : Stop)
    (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) :
    Except Stop (List (M.Val d.unitTy)) :=
  match (d.format M L bytesTy).write (labelValue M label bytes) with
  | .ok units => .ok units
  | .error why => .error (why.stop refused refused)

/-- **The units of a value under a label**: the label's, then the value's by the format of
its type. A value that does not cross is refused with the stop that is given. -/
def Derived.unitsUnder (d : L.DerivedPart) (refused : Stop)
    (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) {τ : V.Ty} (x : M.Val τ) :
    Except Stop (List (M.Val d.unitTy)) :=
  match d.labelUnits M L refused label bytes with
  | .error why => .error why
  | .ok first =>
      match (d.format M L τ).write x with
      | .ok rest => .ok (first ++ rest)
      | .error why => .error (why.stop refused refused)

/-- The suite's state after units, by its `absorb`. -/
def Derived.takeUnits (d : L.DerivedPart)
    (s : M.Val d.stateTy) (units : List (M.Val d.unitTy)) : Except Stop (M.Val d.stateTy) :=
  match Local.result (d.absorb.eval M (L.fnTable M)
      (.cons s (.cons (units : List (M.Val d.unitTy)) .nil))) with
  | .ok (.cons next .nil) => .ok next
  | .error why => .error why

/-- The units of a coin of a reach and the suite's state after it, by its `squeeze` at the
reach; `undefined` at a reach that the record has no `squeeze` for. -/
def Derived.squeezeAt (d : L.DerivedPart)
    (s : M.Val d.stateTy) (count : Nat) :
    Except Stop (List (M.Val d.unitTy) × M.Val d.stateTy) :=
  match d.squeezes.find count with
  | none => .error .undefined
  | some squeeze =>
      match Local.result (squeeze.eval M (L.fnTable M) (.cons s .nil)) with
      | .ok (.cons (next, (units, ())) .nil) => .ok (units, next)
      | .error why => .error why

/-- The plan of a coin's draw: the record's, at the coin's slot and type, for the coin's
law. -/
def Derived.plan (d : L.DerivedPart) (slot : Slot)
    (law : V.LawKey) (τ : V.Ty) : Option (Draw V L.admitted.program.headers.fns d.unitTy τ) :=
  match d.derived.find slot τ with
  | some found => if found.1 = law then some found.2 else none
  | none => none

/-- **The telling line of a derived scheme where its coins are derived, at a model**: a
message that the record absorbs is the units of the label of its site and of its value, which
the suite's state takes by `absorb`; a coin is drawn by the record's plan for its slot and
law, after the label of its site, from the suite's `squeeze`. A coin at a slot with no plan,
which is every slot that a line added, stops `undefined`. -/
def Derived.telling (d : L.DerivedPart) :
    Telling M L.admitted.program.headers.fns (M.Val d.stateTy) where
  unitTy := d.unitTy
  fnTable := L.fnTable M
  absorbs slot kind τ := (d.absorbed.find slot τ).any fun found => decide (found = kind)
  units at_ _ x :=
    d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
      (msgLabel_bytes at_.slot.site) x
  take := d.takeUnits M L
  label at_ :=
    d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site)
  plan := d.plan
  source := .squeezed (d.squeezeAt M L)

/-- **The telling line of a derived scheme where its coins are asked of a service**: the same
units and the same plans; the state is the transcript, which takes units as an entry, and the
units of a draw are the service's answer to the bytes of the session and the transcript with
that draw: what the suite's `start`, `absorb` and `squeeze` are applied to where the coins are
derived, none of which is called here. -/
def Derived.asking (d : L.DerivedPart) (service : Key) :
    Telling M L.admitted.program.headers.fns (M.Val (transcriptTy d.unitTy)) where
  unitTy := d.unitTy
  fnTable := L.fnTable M
  absorbs slot kind τ := (d.absorbed.find slot τ).any fun found => decide (found = kind)
  units at_ _ x :=
    d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
      (msgLabel_bytes at_.slot.site) x
  take transcript units := .ok (transcript ++ [(units, ([], ()))])
  label at_ :=
    d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
      (drawLabel_bytes at_.slot.site)
  plan := d.plan
  source := .asked service [bytesTy, transcriptTy d.unitTy] fun transcript count =>
    let next := Transcript.drawn transcript count
    (.cons (labelValue M d.session d.sessionBytes) (.cons next .nil), next)

/-- The units of each input of the statement, in order: each under the label of its number. -/
def Derived.statementUnits (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) : Except Stop (List (List (M.Val d.unitTy))) :=
  unitsOfEach
    (fun i input =>
      d.unitsUnder M L (Lines.refusesStatement i) (stmtLabel i) (stmtLabel_bytes i) input.2)
    0 statement

/-- **The suite's state before the run**: the suite's `start` on the bytes of the session, then
the statement taken, each input under the label of its number. -/
def Derived.first (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) : Except Stop (M.Val d.stateTy) :=
  match d.statementUnits M L statement with
  | .error why => .error why
  | .ok inputs =>
      match Local.result (d.start.eval M (L.fnTable M)
          (.cons (labelValue M d.session d.sessionBytes) .nil)) with
      | .ok (.cons s .nil) => takeEach (d.takeUnits M L) s inputs
      | .error why => .error why

/-- **The transcript before the run**: the statement, each input an entry with no draw. -/
def Derived.firstAsked (d : L.DerivedPart)
    (statement : List ((τ : V.Ty) × M.Val τ)) :
    Except Stop (M.Val (transcriptTy d.unitTy)) :=
  match d.statementUnits M L statement with
  | .ok inputs => .ok (inputs.map fun units => (units, ([], ())))
  | .error why => .error why

/-- **The units of a sample**, for a coin at an occurrence whose draw reads `reach` units:
the declared sampler at the reach, applied once to the prover's inputs, the bytes of the
session, the bytes of the coin's place and the number of its attempt; none, and no sampler
applied, at the reach `0`; `undefined` at another reach that the record has no sampler for. -/
def Derived.samplerAt (d : L.DerivedPart) (ins : HList (RV M L.prover) L.entry.ins)
    (at_ : Occurrence) (reach : Nat) : Except Stop (List (M.Val d.unitTy)) :=
  if reach = 0 then .ok []
  else
    match d.samplers.find reach with
    | none => .error .undefined
    | some sampler =>
        match Local.result (sampler.eval M (L.fnTable M)
            (HList.append (heldValues M L.prover ins)
              (.cons (labelValue M d.session d.sessionBytes)
                (.cons (labelValue M (encodePlace at_) (encodePlace_bytes at_))
                  (.cons (at_.attempt : Nat) .nil))))) with
        | .ok (.cons units .nil) => .ok units
        | .error why => .error why

/-- **The sample of a private coin of the prover, at a model**: the value that the record's
draw for the coin's slot and law reads from the sampler's units at the draw's reach, as a
public coin's is read from the suite's (`Draw.read`). A decoder that gives nothing at its bound
stops `exhausted` at the coin's occurrence under the sampler's own key. -/
def Derived.sample (d : L.DerivedPart) (ins : HList (RV M L.prover) L.entry.ins) :
    Samples M := fun at_ law τ =>
  match d.sampled.find at_.slot τ with
  | none => .error .undefined
  | some found =>
      if found.1 = law then
        match d.samplerAt M L ins at_ (Draw.reach found.2) with
        | .error why => .error why
        | .ok units =>
            found.2.read M (L.fnTable M) (.declared .exhausted (at_.under (.line Lines.samples)))
              units
      else .error .undefined

/-- The prover's process under the sampler, where the scheme derives its samples. -/
def Derived.underSamples (d : L.DerivedPart)
    (ins : HList (RV M L.prover) L.entry.ins) {A : Type} (p : Program M A) : Program M A :=
  if !L.declaration.samples.isEmpty then
    ((Samples.onRole (d.sample M L ins)).run p ()).map (·.1)
  else p

/-- What the verifier has of a proof: the units that are left, and the values that were read
ahead, each at the slot and the type that it was read for. -/
structure Reading where
  left : List (M.Val L.unitTy)
  ahead : SlotTable V M.Val

/-- The transport's refusal of what it reads at an occurrence: `reject` there, under the
transport's key. -/
def rejectAt (at_ : Occurrence) : Stop :=
  .declared .reject (at_.under (.line Lines.transports))

/-- The transport's refusal of a value that does not cross (a natural or a length that is not
below `2^64`): `refused` at the value's occurrence, under the transport's key. -/
def unfitAt (at_ : Occurrence) : Stop :=
  .declared .refused (at_.under (.line Lines.transports))

/-- The transport's refusal of a proof as a whole: `reject` at the transport's key. -/
def rejectWhole : Stop :=
  .declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩

/-- **The format of a type under a scheme's layout, at a model**: the composition over the
record's leaves (`Format.compose`). It is one format, wherever the value is written or read. -/
def format (τ : V.Ty) : Format LayoutRefusal (M.Val L.unitTy) (M.Val τ) :=
  Format.compose M.toCarriers (L.leaves.leaves M (L.fnTable M)) .unfit .unread τ

/-- The units of a value at an occurrence, after what is written. A value that does not cross
stops `refused` there. -/
def appendUnits (w : List (M.Val L.unitTy)) (at_ : Occurrence) {τ : V.Ty} (x : M.Val τ) :
    Except Stop (List (M.Val L.unitTy)) :=
  match (L.format M τ).write x with
  | .ok units => .ok (w ++ units)
  | .error why => .error (why.stop (Lines.unfitAt at_) (Lines.rejectAt at_))

/-- A value of a type read from the units that are left; what follows it is left. Units that
are not a value stop as `refuse`. -/
def readWith (r : L.Reading M) (refuse : Stop) (τ : V.Ty) :
    Except Stop (M.Val τ × L.Reading M) :=
  match (L.format M τ).read r.left with
  | .ok (x, rest) => .ok (x, { r with left := rest })
  | .error why => .error (why.stop refuse refuse)

/-- A told coin against a carried one, by the layout's equality: a difference is a rejection at
the told occurrence under the transport's key. -/
def compareCarried (at_ : Occurrence) {τ : V.Ty}
    (equal : TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool])
    (told carried : M.Val τ) : Except Stop Unit := do
  let .cons same .nil ← Local.result (equal.eval M (L.fnTable M)
    (.cons told (.cons carried .nil)))
  if (same : Bool) = true then .ok ()
  else .error (Lines.rejectAt at_)

/-- Nothing of the proof is left, or a rejection at the transport's key. -/
def readOut (r : L.Reading M) : Except Stop Unit :=
  if r.left.isEmpty then .ok () else .error Lines.rejectWhole

/-- **The transport of a layout that is read as it comes**: a message that the proof holds is
written by the format of its type at its occurrence, and read back from the units that are
left; a told coin is looked up at the slot of the coin that it tells, and is written, and
compared with the one read, where the resolution holds the layout's equality for that slot,
which is where the layout carries the coin; at the end nothing is left. A message at a slot
that the proof does not hold stops `undefined`. -/
def streaming : Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w at_ τ x :=
    if (at_.slot, τ) ∈ L.written then L.appendUnits M w at_ x else .error .undefined
  tell w at_ τ x :=
    match L.compared.find at_.slot.addedAt τ with
    | some _ =>
        if (at_.slot.addedAt, τ) ∈ L.written then L.appendUnits M w at_ x else .error .undefined
    | none => .ok w
  opened proof := .ok ⟨proof, []⟩
  read r at_ τ :=
    if (at_.slot, τ) ∈ L.written then L.readWith M r (Lines.rejectAt at_) τ else .error .undefined
  told r at_ τ x :=
    match L.compared.find at_.slot.addedAt τ with
    | some equal =>
        if (at_.slot.addedAt, τ) ∈ L.written then do
          let out ← L.readWith M r (Lines.rejectAt at_) τ
          L.compareCarried M at_ equal x out.1
          .ok out.2
        else .error .undefined
    | none => .ok r
  closed r := L.readOut M r

/-- The proof read whole: each value that it holds, in the order of `wire`, by the format of
its type; a value that is not read refuses the proof. -/
def readAhead (r : L.Reading M) : List (Slot × V.Ty) → Except Stop (L.Reading M)
  | [] => .ok r
  | (slot, τ) :: rest =>
      if (slot, τ) ∈ L.written then do
        let out ← L.readWith M r Lines.rejectWhole τ
        readAhead { out.2 with ahead := out.2.ahead ++ [(slot, ⟨τ, out.1⟩)] } rest
      else .error .undefined

/-- Values as the operands of a function of given types, where each is of its type. -/
def operandsAt : (types : List V.Ty) → List ((τ : V.Ty) × M.Val τ) → Option (HList M.Val types)
  | [], [] => some .nil
  | τ :: types, ⟨σ, x⟩ :: values =>
      if same : σ = τ then (operandsAt types values).map fun rest => .cons (same ▸ x) rest
      else none
  | _, _ => none

/-- A message recovered by the definition that the resolution holds for it, from the statement
and the values of the proof, in order. -/
def recoverMessage (statement : List ((τ : V.Ty) × M.Val τ)) (r : L.Reading M) {τ : V.Ty}
    (recover : SafeFnRef V L.admitted.program.headers.fns
      (statementOf L.entry L.prover L.verifier ++ L.wire.map (·.2)) [τ]) :
    Except Stop (M.Val τ) :=
  match operandsAt M _ (statement ++ r.ahead.map (·.2)) with
  | none => .error .undefined
  | some values => do
      let .cons x .nil ← Local.result (recover.eval M (L.fnTable M) values)
      .ok x

/-- **The transport of a layout that recovers a message.** The prover writes every message
that the proof holds, which is every one that is not recovered, and a told coin where the
layout carries it. The verifier reads the whole proof first and refuses one with units left;
then a message is the value read for its slot, or is recovered from the statement and what was
read; and a told coin that the layout carries is compared with the value read for the coin's
slot. -/
def compact (statement : List ((τ : V.Ty) × M.Val τ)) :
    Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w at_ τ x :=
    match L.recovered.find at_.slot τ with
    | some _ => .ok w
    | none =>
        if (at_.slot, τ) ∈ L.written then L.appendUnits M w at_ x else .error .undefined
  tell w at_ τ x :=
    match L.compared.find at_.slot.addedAt τ with
    | some _ =>
        if (at_.slot.addedAt, τ) ∈ L.written then L.appendUnits M w at_ x else .error .undefined
    | none => .ok w
  opened proof := do
    let r ← L.readAhead M ⟨proof, []⟩ L.wire
    L.readOut M r
    .ok r
  read r at_ τ :=
    match L.recovered.find at_.slot τ with
    | some recover => do
        let x ← L.recoverMessage M statement r recover
        .ok (x, r)
    | none =>
        match r.ahead.find at_.slot τ with
        | some x => .ok (x, r)
        | none => .error .undefined
  told r at_ τ x :=
    match L.compared.find at_.slot.addedAt τ with
    | some equal =>
        match r.ahead.find at_.slot.addedAt τ with
        | some carried => do
            L.compareCarried M at_ equal x carried
            .ok r
        | none => .error .undefined
    | none => .ok r
  closed _ := .ok ()

/-- **The transport of a scheme, at a model**: read as it comes, or whole where the layout
recovers a message. The statement is what a recovery reads. -/
def transport (statement : List ((τ : V.Ty) × M.Val τ)) :
    Transport M (List (M.Val L.unitTy)) (L.Reading M) :=
  if L.layout.recover.isEmpty then L.streaming M else L.compact M statement

/-- A role's process with the declared attempt retried, when the scheme declares a retry. -/
def retried {A : Type} (p : Program M A) : Program M A :=
  match L.declaration.retry with
  | none => p
  | some (bound, site) => Program.retry M site bound p

/-- **The prover's sides of a scheme's own lines**, in a world, from the prover's inputs: the
telling line of a derived scheme, and none for an authored one. -/
def proverLines (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    List (RoleLine M) :=
  let statement := statementValues M L.prover L.prover L.verifier ins
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).proverLine L.verifier Lines.tellsProver Lines.tells
            (d.first M L statement)]
      | .asked service =>
          [(d.asking M L service).proverLine L.verifier Lines.tellsProver Lines.tells
            (d.firstAsked M L statement)]

/-- **The verifier's sides of a scheme's own lines**, in a world, from the verifier's inputs. -/
def verifierLines (world : Challenge) (ins : HList (RV M L.verifier) L.entry.ins) :
    List (RoleLine M) :=
  let statement := statementValues M L.verifier L.prover L.verifier ins
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).verifierLine L.prover Lines.tellsVerifier Lines.tells
            (d.first M L statement)]
      | .asked service =>
          [(d.asking M L service).verifierLine L.prover Lines.tellsVerifier Lines.tells
            (d.firstAsked M L statement)]

/-- **A scheme's own lines**, in a world, from the protocol's inputs: what a statement about
the scheme's roles speaks of. -/
def lines (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    List (Line M L.prover L.verifier) :=
  let statement := statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).line L.apart Lines.tellsProver Lines.tellsVerifier Lines.tells
            (d.first M L statement)]
      | .asked service =>
          [(d.asking M L service).line L.apart Lines.tellsProver Lines.tellsVerifier
            Lines.tells (d.firstAsked M L statement)]

/-- **The prover of a scheme under a list of lines and its retry, asking its private coins of
the world**: its meaning under the lines, under the transport's writer, with the declared
attempt retried around them and every other mark of an attempt resolved as the protocol as
written does. It returns its results and the proof. -/
def provesUnder (ins : HList (RV M L.prover) L.entry.ins) (lines : List (RoleLine M)) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  let role := roleMeaning M L.admitted.program L.callee L.prover [] ins
  let statement := statementValues M L.prover L.prover L.verifier ins
  let writer := (L.transport M statement).writer L.verifier
  Program.plain M (L.retried M (writer.run (underRoles lines role) []))

/-- The prover's process under the sampler, where the scheme derives its samples. -/
def underSampler (ins : HList (RV M L.prover) L.entry.ins) {A : Type} (p : Program M A) :
    Program M A :=
  match L.derived with
  | none => p
  | some d => d.underSamples M L ins p

/-- **The prover of a scheme under its own lines, in a world**: the prover under the scheme's
lines and its retry (`provesUnder`), under the sampler where the scheme derives its
samples. -/
def proves (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  L.underSampler M ins (L.provesUnder M ins (L.proverLines M world ins))

/-- **The verifier of a scheme under a list of lines**, from a proof: the proof opened by the
transport; its meaning under the lines, under the transport's reader; then the transport's
end; with every mark of an attempt resolved as the protocol as written does. -/
def verifiesUnder (ins : HList (RV M L.verifier) L.entry.ins) (proof : List (M.Val L.unitTy))
    (lines : List (RoleLine M)) : Program M (HList (RV M L.verifier) L.entry.outs) :=
  let role := roleMeaning M L.admitted.program L.callee L.verifier [] ins
  let statement := statementValues M L.verifier L.prover L.verifier ins
  let transport := L.transport M statement
  let reader := transport.reader L.prover
  match transport.opened proof with
  | .error why => .halt why
  | .ok opened =>
      Program.plain M ((reader.run (underRoles lines role) opened).bind fun out =>
        match transport.closed out.2 with
        | .ok _ => .done out.1
        | .error why => .halt why)

/-- **The verifier of a scheme under its own lines, in a world.** -/
def verifies (world : Challenge) (ins : HList (RV M L.verifier) L.entry.ins)
    (proof : List (M.Val L.unitTy)) : Program M (HList (RV M L.verifier) L.entry.outs) :=
  L.verifiesUnder M ins proof (L.verifierLines M world ins)

/-- **The constructed prover of a scheme, at a world**: the prover's role as written under the
scheme's own lines, with its messages as values. `Lines.proves` is this process under the
transport's writer, the retry and the sampler. -/
def constructedProver (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    Program M (HList (RV M L.prover) L.entry.outs) :=
  underRoles (L.proverLines M world ins)
    (roleMeaning M L.admitted.program L.callee L.prover [] ins)

/-- **The constructed verifier of a scheme, at a world**: the verifier's role as written under
the scheme's own lines, with the messages as values. In the world that asks, a coin that the
prover hears is read by its plan from the answer to one request, which carries the coin's
question; where the coins are derived, from the suite's units. `Lines.verifies` is this
process under the transport's reader. The theorems of the question, of the requests of one
run and of the replay are about it. -/
def constructedVerifier (world : Challenge) (ins : HList (RV M L.verifier) L.entry.ins) :
    Program M (HList (RV M L.verifier) L.entry.outs) :=
  underRoles (L.verifierLines M world ins)
    (roleMeaning M L.admitted.program L.callee L.verifier [] ins)

/-- **The two roles read one statement**: on their parts of one input, the values of the
statement are the same, so the two begin with one state of the telling line. -/
theorem statement_same (values : HList (LVal M) L.entry.ins) :
    statementValues M L.prover L.prover L.verifier (hideAll M L.prover values) =
      statementValues M L.verifier L.prover L.verifier (hideAll M L.verifier values) := by
  rw [statementValues_hideAll M (.inl rfl), statementValues_hideAll M (.inr rfl)]

/-- **The prover's sides of a scheme's own lines are what the prover makes from its part of the
input.** -/
theorem lines_prover (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    (L.lines M world values).map (·.onProver) =
      L.proverLines M world (hideAll M L.prover values) := by
  unfold lines proverLines
  cases L.derived with
  | none => rfl
  | some d => cases world <;> rfl

/-- **And the verifier's**: the two roles begin with one state. -/
theorem lines_verifier (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    (L.lines M world values).map (·.onVerifier) =
      L.verifierLines M world (hideAll M L.verifier values) := by
  unfold lines verifierLines
  rw [L.statement_same M values]
  cases L.derived with
  | none => rfl
  | some d => cases world <;> rfl

/-- **For every list of lines, the prover of a typed program under its sides of the lines is a
projection, with marks, of the protocol under the lines**, on parts of one input. The lines'
laws at one effect, lifted once each, on the projection of a typed program. -/
theorem prover_projects (ls : List (Line M L.prover L.verifier))
    (values : HList (LVal M) L.entry.ins) :
    MProj M L.prover (fun out mine => mine = hideAll M L.prover out)
      (underLines ls (protocolMarked M L.admitted.program L.callee [] values))
      (underRoles (ls.map (·.onProver))
        (roleMeaning M L.admitted.program L.callee L.prover [] (hideAll M L.prover values))) :=
  underLines_prover ls (projectionMarked M L.admitted.program L.callee L.prover [] values)

/-- **And the verifier.** -/
theorem verifier_projects (ls : List (Line M L.prover L.verifier))
    (values : HList (LVal M) L.entry.ins) :
    MProj M L.verifier (fun out mine => mine = hideAll M L.verifier out)
      (underLines ls (protocolMarked M L.admitted.program L.callee [] values))
      (underRoles (ls.map (·.onVerifier))
        (roleMeaning M L.admitted.program L.callee L.verifier []
          (hideAll M L.verifier values))) :=
  underLines_verifier ls (projectionMarked M L.admitted.program L.callee L.verifier [] values)

/-- **For every list of lines, the protocol of a typed program under the lines stops naming a
role of the protocol**, where the prover and the verifier are roles of the entry: the
protocol's own stops name one (`protocolMarked_blames`), and each line's stops name the prover
or the verifier. -/
theorem protocol_blames (ls : List (Line M L.prover L.verifier))
    (proverIn : L.prover < L.entry.roles) (verifierIn : L.verifier < L.entry.roles)
    (values : HList (LVal M) L.entry.ins) :
    Marked.Blames M (List.range L.entry.roles)
      (underLines ls (protocolMarked M L.admitted.program L.callee [] values)) :=
  underLines_blames (List.mem_range.mpr proverIn) (List.mem_range.mpr verifierIn) ls
    (protocolMarked_blames M L.admitted.program L.callee [] values)

/-- **A scheme's own lines, in either world**: what the prover runs under them, from its part
of the input, is a projection of the protocol under them. -/
theorem own_prover_projects (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    MProj M L.prover (fun out mine => mine = hideAll M L.prover out)
      (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values))
      (L.constructedProver M world (hideAll M L.prover values)) := by
  unfold constructedProver
  exact L.lines_prover M world values ▸ L.prover_projects M (L.lines M world values) values

/-- **And the verifier.** -/
theorem own_verifier_projects (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    MProj M L.verifier (fun out mine => mine = hideAll M L.verifier out)
      (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values))
      (L.constructedVerifier M world (hideAll M L.verifier values)) := by
  unfold constructedVerifier
  exact L.lines_verifier M world values ▸ L.verifier_projects M (L.lines M world values) values

end Lines

end

end Zkc.Core
