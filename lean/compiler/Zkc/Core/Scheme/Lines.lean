module

public import Zkc.Core.Scheme.Deploy.Compile
public import Zkc.Core.Scheme.Resolve
public import Zkc.Core.Scheme.Line.Transcript
public import Zkc.Core.Scheme.Line.Transport
public import Zkc.Core.Scheme.Line.Samples
public import Zkc.Core.Scheme.Line.Ideal
public import Zkc.Core.Projection.Theorem
public import Zkc.Core.World.Retry

@[expose] public section

/-!
A scheme as its lines.

A declaration is resolved against an admitted program into data (`Declaration.resolve`,
`Scheme/Resolve.lean`): the entry, the prover and the verifier, the suite's start and
absorption with the bytes of the session, the layout with the type of its units, and, in
tables by slot, the definition of the program that a line applies at each event of the entry's
shape that it reads, each a reference with the signature that was checked. `Declaration.lines`
is that resolution behind the deployment's own (`deploy`), which goes with the layers. From
the record, at a model, the transcript (`Lines.Derived.transcript`), the transport (`Lines.transport`) and the
samples (`Lines.Derived.sample`) are the functions that the suite's and the layout's members
and the declared definition compute, and a role of the scheme under its lines is a
composition:

    prover   = sampler ( retry ( writer ( transcript ( the prover's meaning ))))
                                                                        (`Lines.proves`)
    verifier = the proof opened; reader ( transcript ( the verifier's meaning ));
               the transport's end                                      (`Lines.verifies`)

with no transcript and no sampler for an authored scheme, the retry where the scheme declares
one, and the sampler where it derives its samples. The retry is the function `Program.retry`
around the prover under the two lines, so each attempt begins with the transcript and with
what is written as they were at its beginning: the body that is run again is the process after
the attempt's beginning, which holds both. That an attempt that fails leaves nothing in either
is by this form and one row of the tests (`lines_retried`); no theorem states it.

The sampler is the lowest line and has no state. It answers a coin of the prover that nobody
hears by the definition that the record holds for the coin's slot, which is the declared one
for every such coin of the program, at the prover's inputs, the session, the bytes of the
coin's place (`encodePlace`: the frames of its path outside attempts, then its key) and the number of
its attempt, with `0` where the definition's signature has a count, which the deployment's
layers keep and this line does not. A coin that a line asks has no entry and stops
`undefined` under the sampler, until its line gives it one; before the tables were by slot it
was sampled by the declared definition. The bytes of a place name it (`encodePlace_injective`), so
a coin asked in another iteration or under another application is sampled from other bytes.
Below the retry the sampler sees the frame of the attempt on the coin's occurrence, and for
two occurrences of the program under attempts of one key the place and the attempt's number
together name the occurrence (`encodePlace_under_attempt`). Not stated: that a coin inside the
attempt's body and one outside it are never at one place (the first attempt has the number
that a coin outside has, `0`; they are two instructions of the program, which no theorem here
uses); and anything for two frames of attempts on one path, where the place leaves out both
and the number is the first one's (a scheme retries one site). That a run under the sampler is
a run against a source with the samples laid over it is not stated here either.

Both roles take a service, for the ideal transcript: with one, the role's meaning is first put
under the line that asks the service for every coin of the verifier that the prover hears and
tells its answer (`Ideal.onProver`, `Ideal.onVerifier`), and the transcript below derives
nothing for such a coin. The request carries no operand, so the service is asked at the coin's
occurrence alone: under a layout that recovers a message the verifier then accepts every
response with the world's challenge, and no statement of soundness rests on the line as it is
(`Scheme/Line/Ideal.lean`). The transcript below still starts and absorbs by the suite's members, though
nothing is derived from it: a declaration whose suite has no start and no absorption does not
deploy and has no lines, where the layers' ideal deployment (`deployIdeal`), which calls
neither, takes it. An authored scheme has no transcript, and the service is not read for it:
the deployment's check refuses an authored scheme with a coin that a role hears, so there is
none for the line to ask.

The transport is one of two (`Lines.transport`). A layout that is read as it comes
(`Lines.streaming`) writes every message and reads it back at the place reached; at the end
nothing is left. A layout that recovers a message (`Lines.compact`) does not write that
message; the verifier reads the whole proof first, in the order of the entry's events
(`Lines.wire`), and a message is then the value read for its site, or the value that the
layout's definition computes from the statement and what was read.

A clause of the transcript or of the transport applies a definition that the record holds for
the event's slot and type (a member of the suite or of the layout, or the definition that
recovers a message) to values, under a label that is a literal of the site. What it looks up
in the run is the record's table at the slot of the occurrence, and for a told value at the
slot of the coin that it tells (`Slot.addedAt`); under a layout that is read whole also the
value read ahead for the slot, in the list of what was read; and it reads from the first frame
of the occurrence whether a line added the event. A slot with no entry, which is every slot
that a line added, is not absorbed, and a message or a coin there stops `undefined`: it is
never taken for the program's event at that site. The record's proposition (`Lines.covered`)
says that every event of the entry's shape that a line reads has its entry; that a role under
its lines then never stops `undefined` is not proved. The types of what a recovery reads are
those of the statement and of the record's `wire`; the values at hand are checked against
them in the run. Beside that a clause uses the concatenation and the length of a sequence and
the equality of two numbers. The sampler's clause is the prover's alone and is not of that kind: the
bytes of a place in a loop hold the number of the iteration, which is computed in the run.

The deployment's layers (`deploy`) are beside this until they are removed: a declaration has
lines only if it deploys, since every check is that function's, and the tests compare the two
on every fixture of the scheme's own transcript: proof bytes and verdicts, and where the
samples are derived the verdicts of each verifier on the other's proof, since the two derive a
sample from different operands. Nothing compares the ideal transcript's line with the layers'
ideal deployment.

Each of the two roles of a derived scheme under its transcript is a projection, with marks, of
the protocol under the transcript, on parts of one input (`Lines.Derived.prover_projects`,
`verifier_projects`), and the two begin with one transcript (`Lines.Derived.first_same`). The
same holds under the ideal transcript's line and under the two lines together, for every
service (`Lines.ideal_prover_projects`, `Lines.Derived.ideal_prover_projects`, and the
verifier's). These are about a role under the lines that change events; none is about the
transport, the retry or the sampler.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The key under which the prover tells a public coin: what the transcript derives, or under
the ideal transcript's line what the service answers. -/
def Lines.tellsProver : Key := ⟨0⟩
/-- The key under which the verifier tells a public coin: what the transcript derives, or under
the ideal transcript's line what the service answers. -/
def Lines.tellsVerifier : Key := ⟨1⟩
/-- The key of the transport, under which it rejects. -/
def Lines.transports : Key := ⟨2⟩

/-- **The lines of a declaration**: its resolution (`Declaration.resolve`), for a declaration
that the deployment's layers accept. The resolution makes every check of `deploy` itself, in
the same order; `deploy` stays in front of it while the layers exist, so that a declaration has
lines only if it deploys, and goes with them. -/
def Declaration.lines (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except (List (ProgramRefusal V)) (Option (Lines V)) := do
  let _ ← deploy enc a declaration
  declaration.resolve enc a

variable (M : Model V)

namespace Lines

variable (L : Lines V)

/-- The functions of the program, at the model. -/
abbrev fnTable : FnTable M L.admitted.program.headers.fns :=
  Defs.fnTable M L.admitted.program.defs

/-- A value absorbed under a label: the suite's units of the value by its encoder, then the
suite's absorption. -/
def Derived.absorbUnder (d : Lines.Derived V L.admitted.program.headers.fns)
    (s : M.Val d.stateTy) (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) {τ : V.Ty}
    (encode : LayerBuild.TypedFnRef V L.admitted.program.headers.fns [τ] [.seq d.unitTy none])
    (x : M.Val τ) : Except Stop (M.Val d.stateTy) := do
  let .cons units .nil ← Local.result (encode.eval M (L.fnTable M) (.cons x .nil))
  let .cons next .nil ← Local.result (d.absorb.eval M (L.fnTable M)
    (.cons s (.cons (labelValue M label bytes) (.cons units .nil))))
  .ok next

/-- **The transcript of a derived scheme, at a model**: it absorbs the messages that the
resolution has an encoder for, each by its slot and its kind and under the label of its site,
and derives a coin under the label of its site by the suite's member that the resolution holds
for the coin's slot and law. A slot with no entry, which is every slot that a line added, is
not absorbed, and a coin at one is not derived: the derivation stops `undefined`. -/
def Derived.transcript (d : Lines.Derived V L.admitted.program.headers.fns) :
    Transcript M (M.Val d.stateTy) where
  absorbs slot kind τ := (d.absorbed.find slot τ).any fun found => decide (found.1 = kind)
  absorb s slot τ x :=
    match d.absorbed.find slot τ with
    | some found => d.absorbUnder M L s (msgLabel slot.site) (msgLabel_bytes slot.site) found.2 x
    | none => .error .undefined
  derive s slot law τ :=
    match d.derived.find slot τ with
    | some found =>
        if found.1 = law then do
          let .cons v (.cons next .nil) ← Local.result (found.2.eval M (L.fnTable M)
            (.cons s (.cons (labelValue M (drawLabel slot.site) (drawLabel_bytes slot.site))
              .nil)))
          .ok (v, next)
        else .error .undefined
    | none => .error .undefined

/-- The transcript before the run: the suite's start on the bytes of the session, then the
statement absorbed, each input by its encoder and under the label of its number. -/
def Derived.first (d : Lines.Derived V L.admitted.program.headers.fns)
    (statement : List ((τ : V.Ty) × M.Val τ)) : Except Stop (M.Val d.stateTy) := do
  let .cons s .nil ← Local.result (d.start.eval M (L.fnTable M)
    (.cons (labelValue M d.session d.sessionBytes) .nil))
  go s 0 d.statement statement
where
  go (s : M.Val d.stateTy) (i : Nat) :
      List ((τ : V.Ty) ×
        LayerBuild.TypedFnRef V L.admitted.program.headers.fns [τ] [.seq d.unitTy none]) →
      List ((τ : V.Ty) × M.Val τ) → Except Stop (M.Val d.stateTy)
    | [], [] => .ok s
    | ⟨σ, encode⟩ :: encoders, ⟨τ, x⟩ :: rest =>
        if same : σ = τ then do
          let next ← d.absorbUnder M L s (stmtLabel i) (stmtLabel_bytes i) (same ▸ encode) x
          go next (i + 1) encoders rest
        else .error .undefined
    | _, _ => .error .undefined

/-- **The sample of a private coin of the prover, at a model**: the definition that the
resolution holds for the coin's slot, at the prover's inputs, the bytes of the session, the
bytes of the coin's place, the number of its attempt, and `0` for the count that the
definition's signature has. -/
def Derived.sample (d : Lines.Derived V L.admitted.program.headers.fns)
    (ins : HList (RV M L.prover) L.entry.ins) : Samples M := fun at_ τ =>
  match L.sampled.find at_.slot τ with
  | none => .error .undefined
  | some derive => do
      let .cons v .nil ← Local.result (derive.eval M (L.fnTable M)
        (HList.append (heldValues M L.prover ins)
          (.cons (labelValue M d.session d.sessionBytes)
            (.cons (labelValue M (encodePlace at_) (encodePlace_bytes at_))
              (.cons (at_.attempt : Nat) (.cons (0 : Nat) .nil))))))
      .ok v

/-- The prover's process under the sampler, where the scheme derives its samples. -/
def Derived.sampled (d : Lines.Derived V L.admitted.program.headers.fns)
    (ins : HList (RV M L.prover) L.entry.ins) {A : Type} (p : Program M A) : Program M A :=
  if L.declaration.samples.isSome then
    ((Samples.onRole (d.sample M L ins)).run p ()).map (·.1)
  else p

/-- What the verifier has of a proof: its units, the place reached in them, and the values
that were read ahead, each at the slot and the type that it was read for. -/
structure Reading where
  cells : List (M.Val L.unitTy)
  place : Nat
  ahead : SlotTable V M.Val

/-- The units of a value by the layout's write, after what is written. -/
def appendUnits (w : List (M.Val L.unitTy)) {τ : V.Ty}
    (write : LayerBuild.TypedFnRef V L.admitted.program.headers.fns [τ] [.seq L.unitTy none])
    (x : M.Val τ) : Except Stop (List (M.Val L.unitTy)) := do
  let .cons units .nil ← Local.result (write.eval M (L.fnTable M) (.cons x .nil))
  .ok (w ++ (units : List (M.Val L.unitTy)))

/-- A value read at the place reached, by the layout's read; the place moves on. -/
def readNext (r : L.Reading M) {τ : V.Ty}
    (read : LayerBuild.SafeFnRef V L.admitted.program.headers.fns
      [.seq L.unitTy none, .nat] [τ, .nat]) : Except Stop (M.Val τ × L.Reading M) := do
  let .cons x (.cons place .nil) ← Local.result (read.eval M (L.fnTable M)
    (.cons (r.cells : List (M.Val L.unitTy)) (.cons (r.place : Nat) .nil)))
  .ok (x, { r with place := place })

/-- A told coin against a carried one, by the layout's equality: a difference is a rejection at
the told occurrence under the transport's key. -/
def compareCarried (at_ : Occurrence) {τ : V.Ty}
    (equal : LayerBuild.TypedFnRef V L.admitted.program.headers.fns [τ, τ] [.bool])
    (told carried : M.Val τ) : Except Stop Unit := do
  let .cons same .nil ← Local.result (equal.eval M (L.fnTable M)
    (.cons told (.cons carried .nil)))
  if (same : Bool) = true then .ok ()
  else .error (.declared .reject (at_.under (.line Lines.transports)))

/-- Nothing of the proof is left, or a rejection at the transport's key. -/
def readOut (r : L.Reading M) : Except Stop Unit :=
  if r.place = r.cells.length then .ok ()
  else .error (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩)

/-- **The transport of a layout that is read as it comes**: a message is written by the
layout's member that the resolution holds for its slot, and read back at the place reached; a
told coin is looked up at the slot of the coin that it tells, and is written, and compared
with the one read, where the resolution holds the layout's equality for that slot, which is
where the layout carries the coin; at the end nothing is left. A message at a slot with no
entry stops `undefined`. -/
def streaming : Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w at_ τ x :=
    match L.written.find at_.slot τ with
    | some found => L.appendUnits M w found.1 x
    | none => .error .undefined
  tell w at_ τ x :=
    match L.compared.find at_.slot.addedAt τ, L.written.find at_.slot.addedAt τ with
    | some _, some found => L.appendUnits M w found.1 x
    | some _, none => .error .undefined
    | none, _ => .ok w
  opened proof := .ok ⟨proof, 0, []⟩
  read r at_ τ :=
    match L.written.find at_.slot τ with
    | some found => L.readNext M r found.2
    | none => .error .undefined
  told r at_ τ x :=
    match L.compared.find at_.slot.addedAt τ, L.written.find at_.slot.addedAt τ with
    | some equal, some found => do
        let out ← L.readNext M r found.2
        L.compareCarried M at_ equal x out.1
        .ok out.2
    | some _, none => .error .undefined
    | none, _ => .ok r
  closed r := L.readOut M r

/-- The proof read whole: each value that it holds, in the order of `wire`, by the layout's
read for its slot. -/
def readAhead (r : L.Reading M) : List (Slot × V.Ty) → Except Stop (L.Reading M)
  | [] => .ok r
  | (slot, τ) :: rest =>
      match L.written.find slot τ with
      | some found => do
          let out ← L.readNext M r found.2
          readAhead { out.2 with ahead := out.2.ahead ++ [(slot, ⟨τ, out.1⟩)] } rest
      | none => .error .undefined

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
    (recover : LayerBuild.SafeFnRef V L.admitted.program.headers.fns
      (statementOf L.entry L.prover L.verifier ++ L.wire.map (·.2)) [τ]) :
    Except Stop (M.Val τ) :=
  match operandsAt M _ (statement ++ r.ahead.map (·.2)) with
  | none => .error .undefined
  | some values => do
      let .cons x .nil ← Local.result (recover.eval M (L.fnTable M) values)
      .ok x

/-- **The transport of a layout that recovers a message.** The prover writes every message
that the resolution holds the layout's members for, which is every one that is not recovered,
and a told coin where the layout carries it. The verifier reads the whole proof first and
refuses one with units left; then a message is the value read for its slot, or is recovered
from the statement and what was read; and a told coin that the layout carries is compared with
the value read for the coin's slot. -/
def compact (statement : List ((τ : V.Ty) × M.Val τ)) :
    Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w at_ τ x :=
    match L.recovered.find at_.slot τ, L.written.find at_.slot τ with
    | some _, _ => .ok w
    | none, some found => L.appendUnits M w found.1 x
    | none, none => .error .undefined
  tell w at_ τ x :=
    match L.compared.find at_.slot.addedAt τ, L.written.find at_.slot.addedAt τ with
    | some _, some found => L.appendUnits M w found.1 x
    | some _, none => .error .undefined
    | none, _ => .ok w
  opened proof := do
    let r ← L.readAhead M ⟨proof, 0, []⟩ L.wire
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

/-- **The prover of a scheme under its lines and its retry, asking its private coins of the
world**: its meaning under the transcript, when the construction is derived, under the
transport, with the declared attempt retried around the two. With a service, its meaning is
first under the ideal transcript's line. It returns its results and the proof. -/
def provesAsked (ins : HList (RV M L.prover) L.entry.ins) (ideal : Option Key := none) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  let role := roleMeaning M L.admitted.program L.callee L.prover [] ins
  let statement := statementValues M L.prover L.prover L.verifier ins
  let writer := (L.transport M statement).writer L.verifier Lines.tellsProver
  match L.derived with
  | none => L.retried M (writer.run role [])
  | some d =>
      let asked := match ideal with
        | none => role
        | some service =>
            ((Ideal.onProver service L.verifier Lines.tellsProver).run role ()).map (·.1)
      match d.first M L statement with
      | .error why => .halt why
      | .ok first =>
          (L.retried M ((((d.transcript M L).onProver L.verifier Lines.tellsProver).over
            writer).run asked (first, []))).map fun out => (out.1, out.2.2)

/-- **The prover of a scheme under its lines**: the prover under its lines and its retry
(`provesAsked`), under the sampler where the scheme derives its samples. -/
def proves (ins : HList (RV M L.prover) L.entry.ins) (ideal : Option Key := none) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  match L.derived with
  | none => L.provesAsked M ins ideal
  | some d => d.sampled M L ins (L.provesAsked M ins ideal)

/-- **The verifier of a scheme under its lines**, from a proof: the proof opened by the
transport; its meaning under the transcript, when the construction is derived, under the
transport; then the transport's end. With a service, its meaning is first under the ideal
transcript's line. -/
def verifies (ins : HList (RV M L.verifier) L.entry.ins) (proof : List (M.Val L.unitTy))
    (ideal : Option Key := none) : Program M (HList (RV M L.verifier) L.entry.outs) :=
  let role := roleMeaning M L.admitted.program L.callee L.verifier [] ins
  let statement := statementValues M L.verifier L.prover L.verifier ins
  let transport := L.transport M statement
  let reader := transport.reader L.prover Lines.tellsVerifier
  let ended := fun (out : HList (RV M L.verifier) L.entry.outs) (left : L.Reading M) =>
    match transport.closed left with
    | .ok _ => (.done out : Program M _)
    | .error why => .halt why
  match transport.opened proof with
  | .error why => .halt why
  | .ok opened =>
      match L.derived with
      | none => (reader.run role opened).bind fun out => ended out.1 out.2
      | some d =>
          let asked := match ideal with
            | none => role
            | some service =>
                ((Ideal.onVerifier service L.prover Lines.tellsVerifier).run role ()).map (·.1)
          match d.first M L statement with
          | .error why => .halt why
          | .ok first =>
              ((((d.transcript M L).onVerifier L.prover Lines.tellsVerifier).over reader).run
                asked (first, opened)).bind fun out => ended out.1 out.2.2

/-- **The two roles begin with one transcript**: on their parts of one input, the transcript
before the run is the same. -/
theorem Derived.first_same (d : Lines.Derived V L.admitted.program.headers.fns)
    (values : HList (LVal M) L.entry.ins) :
    d.first M L (statementValues M L.prover L.prover L.verifier (hideAll M L.prover values)) =
      d.first M L
        (statementValues M L.verifier L.prover L.verifier (hideAll M L.verifier values)) := by
  rw [statementValues_hideAll M (.inl rfl), statementValues_hideAll M (.inr rfl)]

/-- **The prover of a derived scheme under its transcript is a projection of the protocol under
the transcript**, with marks, on parts of one input and from one state, and the two end with
one transcript. The transcript's law at one effect, lifted, on the projection of a typed
program. -/
theorem Derived.prover_projects (d : Lines.Derived V L.admitted.program.headers.fns)
    (values : HList (LVal M) L.entry.ins) (s : M.Val d.stateTy) :
    MProj M L.prover (fun out mine => mine.1 = hideAll M L.prover out.1 ∧ out.2 = mine.2)
      (((d.transcript M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        (protocolMarked M L.admitted.program L.callee [] values) s)
      (((d.transcript M L).onProver L.verifier Lines.tellsProver).run
        (roleMeaning M L.admitted.program L.callee L.prover [] (hideAll M L.prover values)) s) :=
  MProj.under ((d.transcript M L).projects_prover L.apart _ _)
    (projectionMarked M L.admitted.program L.callee L.prover [] values) s

/-- **And the verifier.** -/
theorem Derived.verifier_projects (d : Lines.Derived V L.admitted.program.headers.fns)
    (values : HList (LVal M) L.entry.ins) (s : M.Val d.stateTy) :
    MProj M L.verifier (fun out mine => mine.1 = hideAll M L.verifier out.1 ∧ out.2 = mine.2)
      (((d.transcript M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        (protocolMarked M L.admitted.program L.callee [] values) s)
      (((d.transcript M L).onVerifier L.prover Lines.tellsVerifier).run
        (roleMeaning M L.admitted.program L.callee L.verifier []
          (hideAll M L.verifier values)) s) :=
  MProj.under ((d.transcript M L).projects_verifier L.apart _ _)
    (projectionMarked M L.admitted.program L.callee L.verifier [] values) s

/-- **Each of the two roles under the ideal transcript's line is a projection of the protocol
under the line**, with marks, on parts of one input, for every service. The line's law at one
effect, lifted, on the projection of a typed program. -/
theorem ideal_prover_projects (service : Key) (values : HList (LVal M) L.entry.ins) :
    MProj M L.prover (fun out mine => mine.1 = hideAll M L.prover out.1 ∧ out.2 = mine.2)
      ((Ideal.onProtocol service L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        (protocolMarked M L.admitted.program L.callee [] values) ())
      ((Ideal.onProver service L.verifier Lines.tellsProver).run
        (roleMeaning M L.admitted.program L.callee L.prover [] (hideAll M L.prover values)) ()) :=
  MProj.under (Ideal.projects_prover service L.apart _ _)
    (projectionMarked M L.admitted.program L.callee L.prover [] values) ()

/-- **And the verifier.** -/
theorem ideal_verifier_projects (service : Key) (values : HList (LVal M) L.entry.ins) :
    MProj M L.verifier (fun out mine => mine.1 = hideAll M L.verifier out.1 ∧ out.2 = mine.2)
      ((Ideal.onProtocol service L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        (protocolMarked M L.admitted.program L.callee [] values) ())
      ((Ideal.onVerifier service L.prover Lines.tellsVerifier).run
        (roleMeaning M L.admitted.program L.callee L.verifier []
          (hideAll M L.verifier values)) ()) :=
  MProj.under (Ideal.projects_verifier service L.apart _ _)
    (projectionMarked M L.admitted.program L.callee L.verifier [] values) ()

/-- **The two lines compose**: the prover under the ideal transcript's line and then under the
transcript is a projection of the protocol under the two, from one state of the transcript. The
transcript's law over the line's. -/
theorem Derived.ideal_prover_projects (d : Lines.Derived V L.admitted.program.headers.fns)
    (service : Key) (values : HList (LVal M) L.entry.ins) (s : M.Val d.stateTy) :
    MProj M L.prover
      (fun out mine =>
        (mine.1.1 = hideAll M L.prover out.1.1 ∧ out.1.2 = mine.1.2) ∧ out.2 = mine.2)
      (((d.transcript M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        ((Ideal.onProtocol service L.prover L.verifier Lines.tellsProver
            Lines.tellsVerifier).marked.run
          (protocolMarked M L.admitted.program L.callee [] values) ()) s)
      (((d.transcript M L).onProver L.verifier Lines.tellsProver).run
        ((Ideal.onProver service L.verifier Lines.tellsProver).run
          (roleMeaning M L.admitted.program L.callee L.prover [] (hideAll M L.prover values))
          ()) s) :=
  MProj.under ((d.transcript M L).projects_prover L.apart _ _)
    (L.ideal_prover_projects M service values) s

/-- **And the verifier.** -/
theorem Derived.ideal_verifier_projects (d : Lines.Derived V L.admitted.program.headers.fns)
    (service : Key) (values : HList (LVal M) L.entry.ins) (s : M.Val d.stateTy) :
    MProj M L.verifier
      (fun out mine =>
        (mine.1.1 = hideAll M L.verifier out.1.1 ∧ out.1.2 = mine.1.2) ∧ out.2 = mine.2)
      (((d.transcript M L).onProtocol L.prover L.verifier Lines.tellsProver
          Lines.tellsVerifier).marked.run
        ((Ideal.onProtocol service L.prover L.verifier Lines.tellsProver
            Lines.tellsVerifier).marked.run
          (protocolMarked M L.admitted.program L.callee [] values) ()) s)
      (((d.transcript M L).onVerifier L.prover Lines.tellsVerifier).run
        ((Ideal.onVerifier service L.prover Lines.tellsVerifier).run
          (roleMeaning M L.admitted.program L.callee L.verifier []
            (hideAll M L.verifier values)) ()) s) :=
  MProj.under ((d.transcript M L).projects_verifier L.apart _ _)
    (L.ideal_verifier_projects M service values) s

end Lines

end

end Zkc.Core
