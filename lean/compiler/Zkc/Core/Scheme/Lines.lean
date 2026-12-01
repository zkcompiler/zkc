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
alone gives a scheme its lines: the deployment's layers (`deploy`) are not asked. Of their
modules this one and the resolution import the lookup of a module's members
(`Scheme/Deploy/Lookup.lean`) and none of the builders, the stack of layers, the deployed
record or `deploy`.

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
(`Challenge`). Derived: the telling line's state is the suite's, it starts with the suite's
start on the bytes of the session and the statement absorbed, absorbs the messages that the
resolution holds an encoder for, and derives a coin by the suite's member for the coin's law.
Asked: the telling line has no state, absorbs nothing and calls no member of the suite; a coin
is the answer of the service at the coin's occurrence. Its request carries no operand, so no
statement of soundness rests on it as it is (`Scheme/Line/Telling.lean`). The resolution does
not know the world and asks every derived scheme for the suite's start and absorption, so a
declaration whose suite has neither has no lines in either world, where the layers' ideal
deployment (`deployIdeal`), which calls neither, takes it. An authored scheme has no telling
line in either world: the resolution refuses an authored scheme with a coin that a role hears,
so there is none to tell.

The retry is the function `Program.retry` around the prover under its lines and the writer, so
each attempt begins with the lines' states and with what is written as they were at its
beginning: the body that is run again is the process after the attempt's beginning, which
holds them. That an attempt that fails leaves nothing in either is by this form, and for a
prover alone it is a theorem (`Lines.provesUnder_returns`, `Scheme/LinesRetry.lean`): the
retried prover returns what its attempt that returns, under the lines and the writer from
their first states, returns.

The sampler is the lowest line and has no state. It answers a coin of the prover that nobody
hears by the definition that the record holds for the coin's slot, which is the declared one
for every such coin of the program, at the prover's inputs, the session, the bytes of the
coin's place (`encodePlace`: the tag of a sample, the frames of its path in order, then its
key) and the number of its attempt, with `0` where the definition's signature has a count,
which the deployment's layers keep and this line does not. A coin that a line asks has no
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
(`Lines.covered`) says that every event of the entry's shape that a line reads has its entry;
that a role under its lines then never stops `undefined` is not proved. The types of what a
recovery reads are those of the statement and of the record's `wire`; the values at hand are
checked against them in the run. Beside that a clause uses the concatenation and the length of
a sequence and the equality of two numbers. The sampler's clause is the prover's alone and is
not of that kind: the bytes of a place in a loop hold the number of the iteration, which is
computed in the run.

The keys under which a line puts what it adds are the keys of its tag (`LineTag.key`): the
telling line tells under those of the construction, and the transport rejects under that of
the layout. They are apart (`LineTag.key_injective`).

The deployment's layers (`deploy`) are beside this until they are removed, and the tests
compare the two on every fixture of the scheme's own transcript: proof bytes and verdicts, and
where the samples are derived the verdicts of each verifier on the other's proof, since the
two derive a sample from different operands. Nothing compares the asked world with the layers'
ideal deployment.

For every list of lines and every typed program, each of the two roles under its sides of the
lines is a projection, with marks, of the protocol under the lines, on parts of one input
(`Lines.prover_projects`, `Lines.verifier_projects`); the sides of a scheme's own lines are
what each role makes from its part of the input (`Lines.lines_prover`, `Lines.lines_verifier`,
by `Lines.Derived.first_same`: the two begin with one state). These are about a role under the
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
/-- The key of the transport, under which it rejects. -/
def Lines.transports : Key := LineTag.key .layout .line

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

/-- **The telling line of a derived scheme where its coins are derived, at a model**: it absorbs
the messages that the resolution has an encoder for, each by its slot and its kind and under
the label of its site, and derives a coin under the label of its site by the suite's member
that the resolution holds for the coin's slot and law. A slot with no entry, which is every
slot that a line added, is not absorbed, and a coin at one is not derived: the derivation
stops `undefined`. -/
def Derived.telling (d : Lines.Derived V L.admitted.program.headers.fns) :
    Telling M (M.Val d.stateTy) where
  absorbs slot kind τ := (d.absorbed.find slot τ).any fun found => decide (found.1 = kind)
  absorb s slot τ x :=
    match d.absorbed.find slot τ with
    | some found => d.absorbUnder M L s (msgLabel slot.site) (msgLabel_bytes slot.site) found.2 x
    | none => .error .undefined
  step := .derived fun s slot law τ =>
    match d.derived.find slot τ with
    | some found =>
        if found.1 = law then do
          let .cons v (.cons next .nil) ← Local.result (found.2.eval M (L.fnTable M)
            (.cons s (.cons (labelValue M (drawLabel slot.site) (drawLabel_bytes slot.site))
              .nil)))
          .ok (v, next)
        else .error .undefined
    | none => .error .undefined

/-- **The telling line where the coins are asked of a service**: no state, nothing absorbed, and
no member of a suite. -/
def asking (service : Key) : Telling M Unit where
  absorbs _ _ _ := false
  absorb u _ _ _ := .ok u
  step := .asked service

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

/-- The state of the derived telling line before the run, from the prover's inputs. -/
def Derived.firstOfProver (d : Lines.Derived V L.admitted.program.headers.fns)
    (ins : HList (RV M L.prover) L.entry.ins) : Except Stop (M.Val d.stateTy) :=
  d.first M L (statementValues M L.prover L.prover L.verifier ins)

/-- And from the verifier's. -/
def Derived.firstOfVerifier (d : Lines.Derived V L.admitted.program.headers.fns)
    (ins : HList (RV M L.verifier) L.entry.ins) : Except Stop (M.Val d.stateTy) :=
  d.first M L (statementValues M L.verifier L.prover L.verifier ins)

/-- **The prover's sides of a scheme's own lines**, in a world, from the prover's inputs: the
telling line of a derived scheme, and none for an authored one. -/
def proverLines (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    List (RoleLine M) :=
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).proverLine L.verifier Lines.tellsProver (d.firstOfProver M L ins)]
      | .asked service =>
          [(asking M service).proverLine L.verifier Lines.tellsProver (.ok ())]

/-- **The verifier's sides of a scheme's own lines**, in a world, from the verifier's inputs. -/
def verifierLines (world : Challenge) (ins : HList (RV M L.verifier) L.entry.ins) :
    List (RoleLine M) :=
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).verifierLine L.prover Lines.tellsVerifier
            (d.firstOfVerifier M L ins)]
      | .asked service =>
          [(asking M service).verifierLine L.prover Lines.tellsVerifier (.ok ())]

/-- **A scheme's own lines**, in a world, from the protocol's inputs: what a statement about
the scheme's roles speaks of. -/
def lines (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    List (Line M L.prover L.verifier) :=
  match L.derived with
  | none => []
  | some d =>
      match world with
      | .derived =>
          [(d.telling M L).line L.apart Lines.tellsProver Lines.tellsVerifier
            (d.firstOfProver M L (hideAll M L.prover values))]
      | .asked service =>
          [(asking M service).line L.apart Lines.tellsProver Lines.tellsVerifier (.ok ())]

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
  | some d => d.sampled M L ins p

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

/-- **The two roles begin with one state of the telling line**: on their parts of one input,
the state before the run is the same. -/
theorem Derived.first_same (d : Lines.Derived V L.admitted.program.headers.fns)
    (values : HList (LVal M) L.entry.ins) :
    d.firstOfProver M L (hideAll M L.prover values) =
      d.firstOfVerifier M L (hideAll M L.verifier values) := by
  unfold Derived.firstOfProver Derived.firstOfVerifier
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
  cases L.derived with
  | none => rfl
  | some d =>
      cases world with
      | derived =>
          show [(d.telling M L).verifierLine L.prover Lines.tellsVerifier _] = _
          rw [d.first_same M L values]
      | asked service => rfl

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
      (underRoles (L.proverLines M world (hideAll M L.prover values))
        (roleMeaning M L.admitted.program L.callee L.prover [] (hideAll M L.prover values))) :=
  L.lines_prover M world values ▸ L.prover_projects M (L.lines M world values) values

/-- **And the verifier.** -/
theorem own_verifier_projects (world : Challenge) (values : HList (LVal M) L.entry.ins) :
    MProj M L.verifier (fun out mine => mine = hideAll M L.verifier out)
      (underLines (L.lines M world values)
        (protocolMarked M L.admitted.program L.callee [] values))
      (underRoles (L.verifierLines M world (hideAll M L.verifier values))
        (roleMeaning M L.admitted.program L.callee L.verifier []
          (hideAll M L.verifier values))) :=
  L.lines_verifier M world values ▸ L.verifier_projects M (L.lines M world values) values

end Lines

end

end Zkc.Core
