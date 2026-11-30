module

public import Zkc.Core.Scheme.Deploy.Compile
public import Zkc.Core.Scheme.Line.Transcript
public import Zkc.Core.Scheme.Line.Transport
public import Zkc.Core.Scheme.Line.Samples
public import Zkc.Core.Scheme.Line.Ideal
public import Zkc.Core.Projection.Theorem
public import Zkc.Core.World.Retry

@[expose] public section

/-!
A scheme as its lines.

`Declaration.lines` resolves a declaration against an admitted program: the entry, the prover
and the verifier, the suite's start and absorption with the bytes of the session, the
definition that derives the samples, the layout with the type of its units. The result holds
references to definitions of the program with the signatures that were checked, and the
encoder of the vocabulary's keys, by which a suite's member for a law is found. From it, at a
model, the transcript (`Lines.Derived.transcript`), the transport (`Lines.transport`) and the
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
hears by the declared definition at the prover's inputs, the session, the bytes of the coin's
place (`encodePlace`: the frames of its path outside attempts, then its key) and the number of
its attempt, with `0` where the definition's signature has a count, which the deployment's
layers keep and this line does not. The bytes of a place name it (`encodePlace_injective`), so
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

A clause of the transcript or of the transport applies a member of the suite or of the layout,
or the definition that recovers a message, to values, under a label that is a literal of the
site. Beside that it decides whether a message is absorbed by its site, its kind and its type,
and whether a value is carried or recovered by its site; it finds a member, and the definition
that recovers, by the types of the values at hand; under a layout that is read whole it finds
a value read ahead by its site and its type in the list of what was read; it reads from the
occurrence whether a line added the event; and it uses the concatenation and the length of a
sequence and the equality of two numbers. Each of these lookups is made in the run, and each
but the last-named reading of the occurrence depends on the site and the types alone, which
the entry's shape fixes (`Lines.wire` is computed from it; whether a line added an event is
read from the first frame of its occurrence): that is what a later rewriting of a role under its lines as a term would
use, where the deployment's layers hold a value read ahead at a fixed place of a tuple. No
statement says it. The sampler's clause is the prover's alone and is not of that kind: the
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

/-- The result of a computation with no effect, or its stop. -/
def Local.result {A : Type} : Local A → Except Stop A
  | .done a => .ok a
  | .halt why => .error why
  | .call op _ => nomatch op

/-- The transcript's part of a resolved declaration: the suite's module, the type of its state
and of its units, its start and its absorption, the bytes of the session, the messages that
it absorbs, each by its site, its kind and its type, and the definition that derives the
prover's samples, where the scheme declares one. -/
structure Lines.Derived (V : Vocabulary) (fns : List (FnHeader V)) where
  suite : ModuleRef
  stateTy : V.Ty
  unitTy : V.Ty
  start : LayerBuild.TypedFnRef V fns [LayerBuild.bytesTy] [stateTy]
  absorb : LayerBuild.TypedFnRef V fns [stateTy, LayerBuild.bytesTy, .seq unitTy none] [stateTy]
  session : List Nat
  sessionBytes : ∀ b, b ∈ session → b < 256
  absorbed : List (Site × FlowKind × V.Ty)
  samples : Option Key

/-- **A declaration resolved against an admitted program**: the entry, the prover and the
verifier, the transcript's part when the construction is derived, the layout with the type of
its units, and the encoder of the vocabulary's keys. Definitions of the program are held by
reference, with the signatures that were checked. The members of the suite and of the layout
that depend on a type are found by the type (`findSuiteEncode`, `findSuiteDerive`,
`findLayoutWrite`, `findLayoutRead`, `findLayoutEqual`), when a clause needs one; where none is
found the clause stops `undefined`. The deployment's check looks each of them up for the events
of the entry's shape and refuses a declaration that lacks one; that a role under its lines
then never stops so is not proved here. -/
structure Lines (V : Vocabulary) where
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
  encoder : VocabEncoder V

/-- The key under which the prover tells a public coin: what the transcript derives, or under
the ideal transcript's line what the service answers. -/
def Lines.tellsProver : Key := ⟨0⟩
/-- The key under which the verifier tells a public coin: what the transcript derives, or under
the ideal transcript's line what the service answers. -/
def Lines.tellsVerifier : Key := ⟨1⟩
/-- The key of the transport, under which it rejects. -/
def Lines.transports : Key := ⟨2⟩

open LayerBuild in
/-- **The lines of a declaration**: none for an interactive scheme, whose roles run as they
are. Every check is the deployment's (`deploy`), so a declaration has lines only if it
deploys. -/
def Declaration.lines (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except (List (ProgramRefusal V)) (Option (Lines V)) := do
  let _ ← deploy enc a declaration
  match a.program.findProtocol declaration.entry with
  | none => .error (deployErr declaration.key .callee)
  | some ⟨entry, callee⟩ =>
      if declaration.interactive then .ok none
      else
        match proverAndVerifier entry declaration, declaration.layout with
        | some (prover, verifier), some layout =>
            if same : prover = verifier then .error (deployErr declaration.key .protocol)
            else
              match findLayoutUnit a layout.module with
              | none => .error (deployErr declaration.key .linear)
              | some ⟨unitTy, _⟩ =>
                  match declaration.construction with
                  | .derived suite tag =>
                      match findSuiteStart a suite, resolveSessionBytes enc a declaration tag with
                      | some ⟨stateTy, start⟩, .ok ⟨session, sessionBytes⟩ =>
                          match findSuiteAbsorb a suite stateTy with
                          | none => .error (deployErr declaration.key .callee)
                          | some ⟨suiteUnit, absorb⟩ =>
                              let absorbed :=
                                (entry.shape.eventsWithAbsorb prover verifier [] id false).filterMap
                                  fun e =>
                                    match e.1.cls with
                                    | .flow kind giver getters =>
                                        if e.2 = true ∧ giver = prover ∧ verifier ∈ getters then
                                          some (e.1.site, kind, e.1.τ)
                                        else none
                                    | _ => none
                              .ok (some ⟨a, declaration, entry, callee, prover, verifier, same,
                                some ⟨suite, stateTy, suiteUnit, start, absorb, session,
                                  sessionBytes, absorbed, declaration.samples⟩, layout, unitTy,
                                enc⟩)
                      | _, _ => .error (deployErr declaration.key .callee)
                  | _ =>
                      .ok (some ⟨a, declaration, entry, callee, prover, verifier, same, none,
                        layout, unitTy, enc⟩)
        | _, _ => .error (deployErr declaration.key .protocol)

variable (M : Model V)

/-- The bytes of a label, as a value. -/
def labelValue (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) : M.Val LayerBuild.bytesTy :=
  Ty.readLiteral M LayerBuild.bytesTy (label.length :: label)
    (LayerBuild.bytesLiteral_reads label bytes)

/-- The values of the statement that a role of the two has: the inputs that both the prover and
the verifier hold, in order. -/
def statementValues (r prover verifier : Role) :
    {ins : List (LTy V)} → HList (RV M r) ins → List ((τ : V.Ty) × M.Val τ)
  | [], .nil => []
  | a :: _, .cons v rest =>
      if h : r ∈ a.holders ∧ prover ∈ a.holders ∧ verifier ∈ a.holders then
        ⟨a.ty, reveal M h.1 v⟩ :: statementValues r prover verifier rest
      else statementValues r prover verifier rest

namespace Lines

variable (L : Lines V)

/-- The functions of the program, at the model. -/
abbrev fnTable : FnTable M L.admitted.program.headers.fns :=
  Defs.fnTable M L.admitted.program.defs

/-- A value absorbed under a label: the suite's units of the value, then its absorption. -/
def Derived.absorbUnder (d : Lines.Derived V L.admitted.program.headers.fns)
    (s : M.Val d.stateTy) (label : List Nat) (bytes : ∀ b, b ∈ label → b < 256) (τ : V.Ty)
    (x : M.Val τ) : Except Stop (M.Val d.stateTy) :=
  match findSuiteEncode L.admitted d.suite d.unitTy τ with
  | none => .error .undefined
  | some encode => do
      let .cons units .nil ← Local.result (encode.eval M (L.fnTable M) (.cons x .nil))
      let .cons next .nil ← Local.result (d.absorb.eval M (L.fnTable M)
        (.cons s (.cons (labelValue M label bytes) (.cons units .nil))))
      .ok next

/-- **The transcript of a derived scheme, at a model**: it absorbs the messages that the
declaration's shape marks, each under the label of its site, and derives a coin under the label
of its site by the suite's member for the coin's law and type. -/
def Derived.transcript (d : Lines.Derived V L.admitted.program.headers.fns) :
    Transcript M (M.Val d.stateTy) where
  absorbs site kind τ := decide ((site, kind, τ) ∈ d.absorbed)
  absorb s site τ x := d.absorbUnder M L s (msgLabel site) (msgLabel_bytes site) τ x
  derive s site law τ :=
    match findSuiteDerive L.encoder L.admitted d.suite d.stateTy law [] τ with
    | none => .error .undefined
    | some derive => do
        let .cons v (.cons next .nil) ← Local.result (derive.eval M (L.fnTable M)
          (.cons s (.cons (labelValue M (drawLabel site) (drawLabel_bytes site)) .nil)))
        .ok (v, next)

/-- The transcript before the run: the suite's start on the bytes of the session, then the
statement absorbed, each input under the label of its number. -/
def Derived.first (d : Lines.Derived V L.admitted.program.headers.fns)
    (statement : List ((τ : V.Ty) × M.Val τ)) : Except Stop (M.Val d.stateTy) := do
  let .cons s .nil ← Local.result (d.start.eval M (L.fnTable M)
    (.cons (labelValue M d.session d.sessionBytes) .nil))
  go s 0 statement
where
  go (s : M.Val d.stateTy) (i : Nat) : List ((τ : V.Ty) × M.Val τ) → Except Stop (M.Val d.stateTy)
    | [] => .ok s
    | ⟨τ, x⟩ :: rest => do
        let next ← d.absorbUnder M L s (stmtLabel i) (stmtLabel_bytes i) τ x
        go next (i + 1) rest

open LayerBuild in
/-- **The sample of a private coin of the prover, at a model**: the definition `key` at the
prover's inputs, the bytes of the session, the bytes of the coin's place, the number of its
attempt, and `0` for the count that the definition's signature has. The definition is found
by the coin's type. -/
def Derived.sample (d : Lines.Derived V L.admitted.program.headers.fns) (key : Key)
    (ins : HList (RV M L.prover) L.entry.ins) : Samples M := fun at_ τ =>
  match findTypedFnRef L.admitted key
      (held L.prover L.entry.ins ++ [bytesTy, bytesTy, .nat, .nat]) [τ] with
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
  match d.samples with
  | none => p
  | some key => ((Samples.onRole (d.sample M L key ins)).run p ()).map (·.1)

/-- What the verifier has of a proof: its units, the place reached in them, and the values
that were read ahead, each with the site and the type that it was read for. -/
structure Reading where
  cells : List (M.Val L.unitTy)
  place : Nat
  ahead : List (Site × ((τ : V.Ty) × M.Val τ))

/-- The units of a value, by the layout's member for its type, after what is written. -/
def written (w : List (M.Val L.unitTy)) (τ : V.Ty) (x : M.Val τ) :
    Except Stop (List (M.Val L.unitTy)) :=
  match findLayoutWrite L.admitted L.layout.module L.unitTy τ with
  | none => .error .undefined
  | some write => do
      let .cons units .nil ← Local.result (write.eval M (L.fnTable M) (.cons x .nil))
      .ok (w ++ (units : List (M.Val L.unitTy)))

/-- A value read at the place reached, by the layout's member for its type; the place moves
on. -/
def readNext (r : L.Reading M) (τ : V.Ty) : Except Stop (M.Val τ × L.Reading M) :=
  match findLayoutRead L.admitted L.layout.module L.unitTy τ with
  | none => .error .undefined
  | some read => do
      let .cons x (.cons place .nil) ← Local.result (read.eval M (L.fnTable M)
        (.cons (r.cells : List (M.Val L.unitTy)) (.cons (r.place : Nat) .nil)))
      .ok (x, { r with place := place })

/-- A told coin against a carried one, by the layout's member for the type: a difference is a
rejection at the told occurrence under the transport's key. -/
def compared (at_ : Occurrence) (τ : V.Ty) (told carried : M.Val τ) : Except Stop Unit :=
  match findLayoutEqual L.admitted L.layout.module τ with
  | none => .error .undefined
  | some equal => do
      let .cons same .nil ← Local.result (equal.eval M (L.fnTable M)
        (.cons told (.cons carried .nil)))
      if (same : Bool) = true then .ok ()
      else .error (.declared .reject (at_.under (.line Lines.transports)))

/-- Nothing of the proof is left, or a rejection at the transport's key. -/
def readOut (r : L.Reading M) : Except Stop Unit :=
  if r.place = r.cells.length then .ok ()
  else .error (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩)

/-- **The transport of a layout that is read as it comes**: every message is written and read
back at the place reached; a told coin is written, and compared with the one read, where the
layout carries its site; at the end nothing is left. -/
def streaming : Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w _ τ x := L.written M w τ x
  tell w at_ τ x := if at_.site ∈ L.layout.carry then L.written M w τ x else .ok w
  opened proof := .ok ⟨proof, 0, []⟩
  read r _ τ := L.readNext M r τ
  told r at_ τ x :=
    if at_.site ∈ L.layout.carry then do
      let out ← L.readNext M r τ
      L.compared M at_ τ x out.1
      .ok out.2
    else .ok r
  closed r := L.readOut M r

/-- What a proof holds when the layout recovers a message, in the order of the entry's events:
each message of the prover to the verifier that is not recovered, and each coin of the
verifier that the prover hears at a site that the layout carries, by its site and its type. -/
def wire : List (Site × V.Ty) :=
  (L.entry.shape.events [] id).filterMap fun e =>
    match e.cls with
    | .flow _ giver getters =>
        if giver = L.prover ∧ L.verifier ∈ getters ∧ (L.layout.recover.lookup e.site).isNone then
          some (e.site, e.τ)
        else none
    | .given (.coin _) owner hearers =>
        if owner = L.verifier ∧ L.prover ∈ hearers ∧ e.site ∈ L.layout.carry then
          some (e.site, e.τ)
        else none
    | _ => none

/-- The proof read whole: each value that it holds, in order. -/
def readAhead (r : L.Reading M) : List (Site × V.Ty) → Except Stop (L.Reading M)
  | [] => .ok r
  | (site, τ) :: rest => do
      let out ← L.readNext M r τ
      readAhead { out.2 with ahead := out.2.ahead ++ [(site, ⟨τ, out.1⟩)] } rest

/-- A value read ahead for a site and a type. -/
def aheadAt (site : Site) (τ : V.Ty) : List (Site × ((τ : V.Ty) × M.Val τ)) → Option (M.Val τ)
  | [] => none
  | (s, ⟨σ, x⟩) :: rest =>
      if same : s = site ∧ σ = τ then some (same.2 ▸ x) else aheadAt site τ rest

/-- Values as the operands of a function, each at its type. -/
def operands : (values : List ((τ : V.Ty) × M.Val τ)) → HList M.Val (values.map (·.1))
  | [] => .nil
  | ⟨_, x⟩ :: rest => .cons x (operands rest)

/-- A message recovered by a definition of the program, from the statement and the values of
the proof, in order. -/
def recovered (key : Key) (statement : List ((τ : V.Ty) × M.Val τ)) (r : L.Reading M)
    (τ : V.Ty) : Except Stop (M.Val τ) :=
  let values := statement ++ r.ahead.map (·.2)
  match findSafeFnRef L.admitted key (values.map (·.1)) [τ] with
  | none => .error .undefined
  | some recover => do
      let .cons x .nil ← Local.result (recover.eval M (L.fnTable M) (operands M values))
      .ok x

/-- **The transport of a layout that recovers a message.** The prover writes every message
that is not recovered, and a told coin where the layout carries its site. The verifier reads
the whole proof first and refuses one with units left; then a message is the value read for
its site, or is recovered from the statement and what was read; and a told coin at a carried
site is compared with the value read for it. -/
def compact (statement : List ((τ : V.Ty) × M.Val τ)) :
    Transport M (List (M.Val L.unitTy)) (L.Reading M) where
  write w at_ τ x :=
    if (L.layout.recover.lookup at_.site).isSome then .ok w else L.written M w τ x
  tell w at_ τ x := if at_.site ∈ L.layout.carry then L.written M w τ x else .ok w
  opened proof := do
    let r ← L.readAhead M ⟨proof, 0, []⟩ (L.wire)
    L.readOut M r
    .ok r
  read r at_ τ :=
    match L.layout.recover.lookup at_.site with
    | some key => do
        let x ← L.recovered M key statement r τ
        .ok (x, r)
    | none =>
        match aheadAt M at_.site τ r.ahead with
        | some x => .ok (x, r)
        | none => .error .undefined
  told r at_ τ x :=
    if at_.site ∈ L.layout.carry then
      match aheadAt M at_.site τ r.ahead with
      | some carried => do
          L.compared M at_ τ x carried
          .ok r
      | none => .error .undefined
    else .ok r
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

/-- **The prover of a scheme under its lines**: its meaning under the transcript, when the
construction is derived, under the transport, with the declared attempt retried around the
two, under the sampler where the scheme derives its samples. With a service, its meaning is
first under the ideal transcript's line. It returns its results and the proof. -/
def proves (ins : HList (RV M L.prover) L.entry.ins) (ideal : Option Key := none) :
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
          d.sampled M L ins
            ((L.retried M ((((d.transcript M L).onProver L.verifier Lines.tellsProver).over
              writer).run asked (first, []))).map fun out => (out.1, out.2.2))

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

end Lines

/-- The statement of a protocol's inputs: the values that both the prover and the verifier
hold, in order. -/
def inputsStatement (prover verifier : Role) :
    {ins : List (LTy V)} → HList (LVal M) ins → List ((τ : V.Ty) × M.Val τ)
  | [], .nil => []
  | a :: _, .cons v rest =>
      if prover ∈ a.holders ∧ verifier ∈ a.holders then
        ⟨a.ty, v⟩ :: inputsStatement prover verifier rest
      else inputsStatement prover verifier rest

/-- **Each of the two roles has the statement**: what it reads of its part of the inputs is the
statement of the inputs. -/
theorem statementValues_hideAll {r prover verifier : Role} (side : r = prover ∨ r = verifier) :
    ∀ {ins : List (LTy V)} (values : HList (LVal M) ins),
      statementValues M r prover verifier (hideAll M r values) =
        inputsStatement M prover verifier values
  | [], .nil => rfl
  | a :: _, .cons v rest => by
      have ih := statementValues_hideAll side rest
      by_cases both : prover ∈ a.holders ∧ verifier ∈ a.holders
      · have mine : r ∈ a.holders := by rcases side with rfl | rfl; exact both.1; exact both.2
        simp only [statementValues, inputsStatement, hideAll, HList.map,
          dite_eq_left (And.intro mine both), ite_eq_left both]
        rw [show HList.map (hide M r) rest = hideAll M r rest from rfl, ih]
        exact congrArg (fun x => (⟨a.ty, x⟩ : (τ : V.Ty) × M.Val τ) :: _) (reveal_hide M mine v)
      · have none : ¬ (r ∈ a.holders ∧ prover ∈ a.holders ∧ verifier ∈ a.holders) :=
          fun h => both h.2
        simp only [statementValues, inputsStatement, hideAll, HList.map, dite_eq_right none,
          ite_eq_right both]
        exact ih

namespace Lines

variable (L : Lines V)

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
