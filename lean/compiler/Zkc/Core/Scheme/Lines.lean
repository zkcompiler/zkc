module

public import Zkc.Core.Scheme.Deploy.Compile
public import Zkc.Core.Scheme.Line.Transcript
public import Zkc.Core.Scheme.Line.Transport
public import Zkc.Core.Projection.Theorem

@[expose] public section

/-!
A scheme as its lines.

`Declaration.lines` resolves a declaration against an admitted program: the entry, the prover
and the verifier, the suite's start and absorption with the bytes of the session, the layout
with the type of its units. The result holds references to definitions of the program with
the signatures that were checked, and the encoder of the vocabulary's keys, by which a suite's
member for a law is found. From it, at a model, the transcript (`Lines.Derived.transcript`)
and the transport (`Lines.transport`) are the functions that the suite's and the layout's
members compute, and a role of the scheme under its lines is a composition:

    prover   = writer ( transcript ( the prover's meaning ))        (`Lines.proves`)
    verifier = reader ( transcript ( the verifier's meaning )),      (`Lines.verifies`)
               then nothing of the proof is left

with no transcript for an authored scheme. The clauses are written to apply a member of the
suite or of the layout to values, under a label that is a literal of the site, and beside that
to use only the concatenation and the length of a sequence and the equality of two numbers:
this is how they are written, for a later rewriting of a role under its lines as a term, and
no statement says it.

The deployment's layers (`deploy`) are beside this until they are removed: a declaration has
lines only if it deploys, since every check is that function's, and the tests compare the two
on every fixture, proof bytes and verdicts. A layout that recovers a message, a retry and
derived samples have no line yet and are refused here.

Each of the two roles of a derived scheme under its transcript is a projection, with marks, of
the protocol under the transcript, on parts of one input (`Lines.Derived.prover_projects`,
`verifier_projects`), and the two begin with one transcript (`Lines.Derived.first_same`).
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
and of its units, its start and its absorption, the bytes of the session, and the messages
that it absorbs, each by its site, its kind and its type. -/
structure Lines.Derived (V : Vocabulary) (fns : List (FnHeader V)) where
  suite : ModuleRef
  stateTy : V.Ty
  unitTy : V.Ty
  start : LayerBuild.TypedFnRef V fns [LayerBuild.bytesTy] [stateTy]
  absorb : LayerBuild.TypedFnRef V fns [stateTy, LayerBuild.bytesTy, .seq unitTy none] [stateTy]
  session : List Nat
  sessionBytes : ∀ b, b ∈ session → b < 256
  absorbed : List (Site × FlowKind × V.Ty)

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

/-- The key under which the prover tells what the transcript derives. -/
def Lines.tellsProver : Key := ⟨0⟩
/-- The key under which the verifier tells what the transcript derives. -/
def Lines.tellsVerifier : Key := ⟨1⟩
/-- The key of the transport, under which it rejects. -/
def Lines.transports : Key := ⟨2⟩

open LayerBuild in
/-- **The lines of a declaration**: none for an interactive scheme, whose roles run as they
are. Every check is the deployment's (`deploy`), so a declaration has lines only if it deploys;
a layout that recovers a message, a retry and derived samples are refused here until their
lines exist. -/
def Declaration.lines (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration) :
    Except (List (ProgramRefusal V)) (Option (Lines V)) := do
  let _ ← deploy enc a declaration
  match a.program.findProtocol declaration.entry with
  | none => .error (deployErr declaration.key .callee)
  | some ⟨entry, callee⟩ =>
      if declaration.interactive then .ok none
      else if declaration.retry.isSome || declaration.samples.isSome then
        .error (deployErr declaration.key .attempt)
      else
        match proverAndVerifier entry declaration, declaration.layout with
        | some (prover, verifier), some layout =>
            if same : prover = verifier then .error (deployErr declaration.key .protocol)
            else if !layout.recover.isEmpty then .error (deployErr declaration.key .protocol)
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
                                  sessionBytes, absorbed⟩, layout, unitTy, enc⟩)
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

/-- **The transport of a scheme, at a model**: the proof is a sequence of the layout's units; a
value is written by the layout's member for its type, after what is written; a value is read
by the member for its type at the place reached, which moves on. -/
def transport : Transport M (List (M.Val L.unitTy)) (List (M.Val L.unitTy) × Nat) where
  carries site := decide (site ∈ L.layout.carry)
  write w τ x :=
    match findLayoutWrite L.admitted L.layout.module L.unitTy τ with
    | none => .error .undefined
    | some write => do
        let .cons units .nil ← Local.result (write.eval M (L.fnTable M) (.cons x .nil))
        .ok (w ++ (units : List (M.Val L.unitTy)))
  read r τ :=
    match findLayoutRead L.admitted L.layout.module L.unitTy τ with
    | none => .error .undefined
    | some read => do
        let .cons x (.cons place .nil) ← Local.result (read.eval M (L.fnTable M)
          (.cons (r.1 : List (M.Val L.unitTy)) (.cons (r.2 : Nat) .nil)))
        .ok (x, (r.1, place))
  equal τ x y :=
    match findLayoutEqual L.admitted L.layout.module τ with
    | none => .error .undefined
    | some equal => do
        let .cons same .nil ← Local.result (equal.eval M (L.fnTable M) (.cons x (.cons y .nil)))
        .ok same

/-- **The prover of a scheme under its lines**: its meaning under the transcript, when the
construction is derived, under the transport. It returns its results and the proof. -/
def proves (ins : HList (RV M L.prover) L.entry.ins) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  let role := roleMeaning M L.admitted.program L.callee L.prover [] ins
  let writer := (L.transport M).writer L.verifier Lines.tellsProver
  match L.derived with
  | none => writer.run role []
  | some d =>
      match d.first M L (statementValues M L.prover L.prover L.verifier ins) with
      | .error why => .halt why
      | .ok first =>
          ((((d.transcript M L).onProver L.verifier Lines.tellsProver).over writer).run role
            (first, [])).map fun out => (out.1, out.2.2)

/-- **The verifier of a scheme under its lines**, from a proof: its meaning under the
transcript, when the construction is derived, under the transport; then nothing of the proof is
left, or it rejects. -/
def verifies (ins : HList (RV M L.verifier) L.entry.ins) (proof : List (M.Val L.unitTy)) :
    Program M (HList (RV M L.verifier) L.entry.outs) :=
  let role := roleMeaning M L.admitted.program L.callee L.verifier [] ins
  let reader := (L.transport M).reader L.prover Lines.tellsVerifier Lines.transports
  let finished := fun (out : HList (RV M L.verifier) L.entry.outs)
      (left : List (M.Val L.unitTy) × Nat) =>
    if left.2 = left.1.length then (.done out : Program M _)
    else .halt (.declared .reject ⟨[.line Lines.transports], ⟨0⟩⟩)
  match L.derived with
  | none => (reader.run role (proof, 0)).bind fun out => finished out.1 out.2
  | some d =>
      match d.first M L (statementValues M L.verifier L.prover L.verifier ins) with
      | .error why => .halt why
      | .ok first =>
          ((((d.transcript M L).onVerifier L.prover Lines.tellsVerifier).over reader).run role
            (first, (proof, 0))).bind fun out => finished out.1 out.2.2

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

end Lines

end

end Zkc.Core
