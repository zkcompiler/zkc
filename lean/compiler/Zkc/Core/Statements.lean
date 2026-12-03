module

public import Zkc.Core.Functions
public import Zkc.Core.Transform.Assured
public import Zkc.Core.Admission.Programs
public import Zkc.Core.Scheme.Lines
public import Zkc.Core.Scheme.LinesComplete
public import Zkc.Core.Scheme.LinesEveryPath

@[expose] public section

/-!
The statements, as propositions over the types of the core.

Each is a theorem to be proved. None is proved here: this file checks that every statement can
be said with the types that cross between the parts. Every statement is about what a function
of `Functions` returns, or about a definition, an admitted program among them; none has a field
of a record of functions as a premise or as its subject. Each says what kind of thing it preserves: execution and state (a
process or a run is the same), a view (what one reader sees is the same), validity (no value
or stop outside what is allowed), or progress (a run goes on or ends as said).

That every role program is a projection of its protocol is not a statement: it is the
theorem `Zkc.Core.projection` (`Projection/Theorem.lean`). The
round trip in both directions is the theorems `Zkc.Core.elaborateProgram_erase` and
`Zkc.Core.erase_elab` (`Admission/Elaboration.lean`).
-/

namespace Zkc.Core

namespace Statements

variable {V : Vocabulary} (c : Functions V)

/-! ## The program by names -/

/-- Execution and state: elaborating the erased form of a typed program gives the
program. -/
def roundTrip : Prop :=
  ∀ p : Typed V, c.elaborate (erase p) = .ok p

/-- Execution and state: a program that elaboration gives erases to the program by names that
was elaborated. -/
def eraseOfElaborated : Prop :=
  ∀ named p, c.elaborate named = .ok p → erase p = named

/-- Execution and state: an admitted program is the elaboration of what was given, and its
association is the resolution in it of the association given. -/
def admitsWhatWasGiven : Prop :=
  ∀ named assoc (a : Admitted V), c.admit named assoc = .ok a →
    c.elaborate named = .ok a.program ∧ resolve a.program assoc = .ok a.association

/-- A view: what `admit` accepts as a program, `check` accepts one definition at a time, and
the headers that it gives, which are what an application sees of each definition, are the
program's. -/
def checkAgrees : Prop :=
  ∀ named assoc (a : Admitted V), c.admit named assoc = .ok a →
    checkAll c.check ⟨[], []⟩ named.definitions = .ok a.program.headers

/-! ## Admission -/

/-- Validity: a function of an admitted program never stops `undefined`, on any valid inputs
that satisfy the requirements of its header's summary. It is said of every admitted program,
however it was made. -/
def functionsSafe : Prop :=
  ∀ (a : Admitted V) (M : Model V) (hdr : FnHeader V) (f : Member a.program.headers.fns hdr)
    (ins : HList M.Val hdr.ins), ins.All M.Valid →
    FnHeader.Required M (Defs.fnTable M a.program.defs) hdr ins →
    (fnMeaning M a.program f ins).Stops (· ≠ .undefined)

/-- Validity: a function of an admitted program returns valid values. -/
def functionsKeepValidity : Prop :=
  ∀ (a : Admitted V) (M : Model V) (hdr : FnHeader V) (f : Member a.program.headers.fns hdr)
    (ins : HList M.Val hdr.ins) (outs : HList M.Val hdr.outs), ins.All M.Valid →
    fnMeaning M a.program f ins = .done outs → outs.All M.Valid

/-- A view: a function of an admitted program that its header says cannot stop does not
stop, on valid inputs that satisfy the requirements of its header's summary. -/
def headersSayWhoStops : Prop :=
  ∀ (a : Admitted V) (M : Model V) (hdr : FnHeader V) (f : Member a.program.headers.fns hdr)
    (ins : HList M.Val hdr.ins), ins.All M.Valid →
    FnHeader.Required M (Defs.fnTable M a.program.defs) hdr ins → hdr.canStop = false →
    (fnMeaning M a.program f ins).Stops fun _ => False

/-- Execution and state: following is a producer of assurance and of sameness. For two
functions elaborated against the same headers, of which the first is safe (it satisfies its
header's summary), however that is known, and the second follows its analysis under that summary
with no refusal and no place that differs (`TypedFn.follows`): the second is assured with the
bounds recorded while it follows, and the two have the same meaning on every valid input that
satisfies the summary's requirements, against every callees. The first need not be accepted by
the check of facts, and the second is not analysed by itself. -/
def functionsSame : Prop :=
  ∀ (fns : List (FnHeader V)) (hdr : FnHeader V) (source target : TypedFn V fns hdr)
    (bounds : List (Place × Nat)), source.Safe → source.follows target = .ok bounds →
    target.Assured bounds ∧ source.SameAs target

/-- Execution and state: a step of transformation from an assured function relates functions
with the same meaning. When the step from an assured function (`AssuredFn.step`) accepts a stored
target, which elaborates and follows the analysis of the source with no refusal and no place that
differs: against callees with distinct keys and summaries that they satisfy, which keep validity
and stop only `undefined` where their headers say that they cannot stop, the source and what the step returns return the same on every valid input that satisfies
the requirements of their header's summary (`TypedFn.SameAs`). The source is not admitted again:
it is assured by whoever made it. -/
def transformSound : Prop :=
  ∀ (fns : List (FnHeader V)) (hdr : FnHeader V) (source next : AssuredFn V fns hdr)
    (target : Region (LocalRaw V) Unit), source.step target = .ok next →
      source.fn.SameAs next.fn

/-- Execution and state, and validity: the functions of a program whose functions were replaced
by functions that follow them mean what they meant. For two programs over the same headers with
distinct keys, of which no summary has a requirement (`Headers.Unconditional`) and the first is
accepted by the check of facts, whose functions follow one by one (`Defs.functionsFollow`): every
function of the second has, on valid inputs, the meaning of the function of the first with its
header, the callers of a replaced function included, and the functions of the second never stop
`undefined` on valid inputs and keep validity. The second program is not asked to be accepted.
The protocols of the two programs are not compared, and nothing is said of them. -/
def replacedFunctionsSame : Prop :=
  ∀ (hs : Headers V) (defs defs' : Defs V hs), (hs.fns.map (·.key)).Nodup → hs.Unconditional →
    ∀ (bounds : List (Place × Nat)), Defs.Accepted defs bounds →
      Defs.functionsFollow defs defs' = true → ∀ (M : Model V),
        (∀ (hdr : FnHeader V) (f : Member hs.fns hdr) (ins : HList M.Val hdr.ins),
          ins.All M.Valid → Defs.fnTable M defs' hdr f ins = Defs.fnTable M defs hdr f ins) ∧
        FnTable.Safe (Defs.fnTable M defs') ∧ FnTable.KeepsValidity (Defs.fnTable M defs')

/-- An admitted open role on valid inputs never stops `undefined` on permitted replies.
Admission checks function requirements at each projected call. -/
def rolesSafe : Prop :=
  ∀ named assoc (a : Admitted V), c.admit named assoc = .ok a →
    ∀ (M : Model V) (hdr : ProtocolHeader V) (p : Member a.program.headers.protocols hdr)
      (r : Role) (path : List Frame) (ins : HList (RV M r) hdr.ins), ins.All (RV.Valid M r) →
      (roleMeaning M a.program p r path ins).StopsWhen (Permitted M) (· ≠ .undefined)

/-- Validity: no loop of an admitted program runs more often than the bound that its
annotation gives it: in a function on valid inputs that meet its requirements, and in a role on
valid inputs against every valid reply, in the support of a coin's law or not. -/
def annotationHolds : Prop :=
  ∀ (a : Admitted V) (M : Model V), Respects M a.annotation a.program

/-! ## Runs of every typed program -/

/-- The network of the projections of a protocol, each on its part of one input. -/
def projections (p : Typed V) (M : Model V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Net M (fun _ => Stop) (fun r => HList (RV M r) hdr.outs) × Pending M :=
  ((fun r => roleMeaning M p x r path (hideAll M r ins)), Pending.empty M)

/-- Execution and state: a run of a protocol is reached by the network of its projections
on parts of one input:
where it returns, every role has returned its part and nothing is pending; where it stops, the
roles that stop have stopped with its reason; and what was sent in the execution is exactly
what the run sent, in its order. -/
def realized : Prop :=
  ∀ (p : Typed V) (M : Model V) (hdr : ProtocolHeader V) (x : Member p.headers.protocols hdr)
    (path : List Frame) (ins : HList (LVal M) hdr.ins) (source : Source M)
    (events : List (Event M)) (e : GEnd _),
    GRun M source (protocolMeaning M p x path ins) events e →
    ∃ record net pending,
      Reach M source (projections p M x path ins) record (net, pending) ∧
      Happened.sent M record = Event.sent M events ∧
      Ended M (fun r out mine => mine = hideAll M r out.1) net e ∧
      (∀ out, e = .returned out → pending = Pending.empty M)

/-- Execution and progress: the order of the steps does not matter. Where a run of the
protocol returns, every
execution of the network of its projections that can go no further has every role returned
with its part and nothing pending; where the run stops, in every such execution the roles
that stop have stopped with its reason, and every other role has returned, stopped, waits
for a message that will not come, or starves for what the world does not give. -/
def anyOrder : Prop :=
  ∀ (p : Typed V) (M : Model V) (hdr : ProtocolHeader V) (x : Member p.headers.protocols hdr)
    (path : List Frame) (ins : HList (LVal M) hdr.ins) (source : Source M) (e : GEnd _),
    GExec M source (protocolMeaning M p x path ins) e →
    ∀ record net pending,
      Reach M source (projections p M x path ins) record (net, pending) →
      Quiescent M source (net, pending) →
      Ended M (fun r out mine => mine = hideAll M r out.1) net e ∧
      (∀ out, e = .returned out → pending = Pending.empty M) ∧
      (∀ r, (∃ b, net r = .done b) ∨ (∃ why, net r = .halt why) ∨
        (∃ at_, Waits M (net, pending) r at_) ∨ ∃ at_, Starves M source (net, pending) r at_)

/-- Execution and state: an execution is replayed from its record: the record determines
where it ends. -/
def replayed : Prop :=
  ∀ (M : Model V) (source source' : Source M) (H B : Role → Type)
    (c c' c'' : Net M H B × Pending M) (record : List (Happened M)),
    Reach M source c record c' → Reach M source' c record c'' → c' = c''

/-- Validity: on valid inputs and against a world that gives what its laws allow, a run that
returns gives valid results and a valid record. -/
def recordsAreValid : Prop :=
  ∀ (p : Typed V) (M : Model V) (hdr : ProtocolHeader V) (x : Member p.headers.protocols hdr)
    (path : List Frame) (ins : HList (LVal M) hdr.ins) (source : Source M) out,
    ins.All (fun a v => M.Valid a.ty v) → Lawful M source (protocolMeaning M p x path ins) →
    GExec M source (protocolMeaning M p x path ins) (.returned out) →
    out.1.All (fun a v => M.Valid a.ty v) ∧ Fields.Valid M hdr.record out.2

/-- Execution and progress: the scheduler's run is an execution of the network of the
projections, with the record
it reports; a role that it reports returned, stopped or blocked is so in the state reached,
and when it does not report the limit for any role, no role can move. A budget counts steps
of the network: when some execution of `n` steps reaches a state where no role can move, the
scheduler with a budget of at least `n` reports the limit for no role. -/
def schedulerRuns : Prop :=
  ∀ (p : Typed V) (M : Model V) (hdr : ProtocolHeader V) (x : Member p.headers.protocols hdr)
    (ins : HList (LVal M) hdr.ins) (source : Source M),
    (∀ limit, ∃ net pending,
      Reach M source (projections p M x [] ins)
        (c.schedule p M hdr x (fun r => hideAll M r ins) source limit).1 (net, pending) ∧
      (∀ r, match (c.schedule p M hdr x (fun r => hideAll M r ins) source limit).2 r with
        | .ended (.returned outs) => net r = .done outs
        | .ended (.stopped why) => net r = .halt why
        | .ended (.blocked at_) => Waits M (net, pending) r at_
        | .limit => True) ∧
      ((∀ r, (c.schedule p M hdr x (fun r => hideAll M r ins) source limit).2 r ≠ .limit) →
        Quiescent M source (net, pending))) ∧
    (∀ record net pending,
      Reach M source (projections p M x [] ins) record (net, pending) →
      Quiescent M source (net, pending) →
      ∀ limit, record.length ≤ limit →
        ∀ r, (c.schedule p M hdr x (fun r => hideAll M r ins) source limit).2 r ≠ .limit)

/-! ## A scheme as its lines -/

/-- Execution and state: the resolution admits nothing again: the lines of a scheme hold the
program and the declaration that were given, and their entry is the declaration's. -/
def resolveKeeps : Prop :=
  ∀ (a : Admitted V) declaration (L : Lines V), c.resolve a declaration = .ok (some L) →
    L.admitted = a ∧ L.declaration = declaration ∧ L.entry.key = declaration.entry

/-- Validity: a deployed role of an admitted program never stops `undefined`: the prover of a
scheme under its lines on valid inputs, and its verifier on valid inputs and a proof of valid
units, on every permitted reply, in either world. -/
def deployedSafe : Prop :=
  ∀ named assoc (a : Admitted V), c.admit named assoc = .ok a →
    ∀ declaration (L : Lines V), c.resolve a declaration = .ok (some L) →
      ∀ (M : Model V) (world : Challenge),
        (∀ ins : HList (RV M L.prover) L.entry.ins, ins.All (RV.Valid M L.prover) →
          (L.proves M world ins).StopsWhen (Permitted M) (· ≠ .undefined)) ∧
        (∀ (ins : HList (RV M L.verifier) L.entry.ins) (proof : List (M.Val L.unitTy)),
          ins.All (RV.Valid M L.verifier) → (∀ unit ∈ proof, M.Valid L.unitTy unit) →
          (L.verifies M world ins proof).StopsWhen (Permitted M) (· ≠ .undefined))

/-- Progress: a scheme is complete on a run. For a resolved scheme with no samples declared, a
model whose layout is lawful, a source, and a number `k` of attempts below the scheme's: where
the protocol under the scheme's lines at each number before `k` stops naming the prover with
the reason `abort`, on a run whose wire's values cross; and at `k` returns, on a run whose
wire's values cross and whose recovered messages are what the recovery computes from the
statement and what the proof holds of that wire; the prover of the scheme, alone against the
source, returns its part of the run's result with a proof, and the verifier, alone on that
proof, returns its part. With a retry, the entry's shape reaches the retried attempt at most
once on a path. In either world. Nothing is asked of a value of a public coin that the run
does not have. -/
def completeOnARun : Prop :=
  ∀ (a : Admitted V) declaration (L : Lines V), c.resolve a declaration = .ok (some L) →
    L.declaration.samples.isEmpty = true →
    ∀ (M : Model V) (world : Challenge) (values : HList (LVal M) L.entry.ins)
      (source : Source M) (k : Nat),
      L.LayoutLawful M → k < L.attempts →
      (∀ bound site, L.declaration.retry = some (bound, site) →
        L.entry.shape.atMostOnce site [] = true) →
      (∀ j, j < k → ∃ events who why,
        GRun M source (L.protocolAt M world values j) events (.stopped who why) ∧
          L.prover ∈ who ∧ why.isAbort = true ∧ Lines.CrossesWire M (L.sent events)) →
      ∀ (events : List (Event M)) (out : HList (LVal M) L.entry.outs),
        GRun M source (L.protocolAt M world values k) events (.returned out) →
        Lines.CrossesWire M (L.sent events) → L.Recovers M values (L.sent events) →
        ∃ proof recordP recordV,
          Alone M source L.prover (L.proves M world (hideAll M L.prover values)) recordP
            (.returned (hideAll M L.prover out, proof)) ∧
          Alone M source L.verifier (L.verifies M world (hideAll M L.verifier values) proof)
            recordV (.returned (hideAll M L.verifier out))

/-- Progress: a scheme is complete, from its protocol's completeness on every path. For a
resolved scheme with no samples and no retry declared, a model whose layout is lawful, inputs
whose statement crosses, a source and a condition on the protocol's results: where the
protocol as written is complete against the source for the condition (`Lines.CompleteFor`: on
every path whose public coins range over their laws and whose other given values are the
source's, it never stops, the source has an answer where a value is asked of it, a message of
the prover crosses, at a coin that a role hears every valid value of its type is one that its
law allows there and crosses, and where it returns the condition holds of its results and the
recovery computes the recovered messages of the path's wire), there is a run of the protocol
under the scheme's lines against the source that returns results that the condition holds of,
on which the prover of the scheme, alone against the source, returns its part with a proof and
the verifier, alone on that proof, returns its part; or that protocol has a run that stops
with a coin's draws run out. Where the coins are derived, and for an authored scheme. No
hypothesis is about a run. -/
def completeOnEveryPath : Prop :=
  ∀ (a : Admitted V) declaration (L : Lines V), c.resolve a declaration = .ok (some L) →
    L.declaration.samples.isEmpty = true → L.declaration.retry = none →
    ∀ (M : Model V) (values : HList (LVal M) L.entry.ins) (source : Source M)
      (post : HList (LVal M) L.entry.outs → Prop),
      L.LayoutLawful M →
      (∀ input, input ∈ inputsStatement M L.prover L.verifier values →
        Ty.Crosses M.toCarriers input.1 input.2) →
      L.CompleteFor M values source post →
      (∃ events out,
        GRun M source (L.protocolAt M .derived values 0) events (.returned out) ∧ post out ∧
          ∃ proof recordP recordV,
            Alone M source L.prover (L.proves M .derived (hideAll M L.prover values)) recordP
              (.returned (hideAll M L.prover out, proof)) ∧
            Alone M source L.verifier
              (L.verifies M .derived (hideAll M L.verifier values) proof) recordV
              (.returned (hideAll M L.verifier out))) ∨
        ∃ events who why,
          GRun M source (L.protocolAt M .derived values 0) events (.stopped who why) ∧
            Telling.Exhausted Lines.tells (who, why)

/-- A view: the identity of a scheme reads its declaration and the erased definitions that its
entry and its declaration reach, and nothing else: not the association, not the annotation,
not another definition. -/
def identityReads : Prop :=
  ∀ (a a' : Admitted V) (declaration : Declaration),
    declaration.reachedDefinitions a = declaration.reachedDefinitions a' →
    c.identity a declaration = c.identity a' declaration

/-! ## Runs of the executor -/

/-- Execution and progress: the executor's run of a role's process is a run of the role
alone: where it reports a return, a stop or a blocked role with a record, the role's run ends
so with that record; where it reports the limit, its record is a legal prefix of the role's
run alone; and every run of the role alone is reported for some limit. A deployed role of a scheme (`Lines.proves`, `Lines.verifies`) is such a
process. -/
def executorRuns : Prop :=
  ∀ (M : Model V) (r : Role) (B : Type) (p : Process (RSig M) Stop B) (source : Source M),
    (∀ limit, match c.run M r p source limit with
      | (.ended ending, record) => Alone M source r p record ending
      | (.limit, record) => AlonePrefix M source r p record) ∧
    (∀ record ending, Alone M source r p record ending →
      ∃ limit, c.run M r p source limit = (.ended ending, record))

/-! ## Formats -/

/-- A view: the canonical format of every type has its laws on the values that cross (the valid
values whose naturals and lengths are below `2^64`), for a model whose nominal carriers have
lawful codecs: what is written reads back as it was, what is read is what is written for it,
and every unit written is a byte. -/
def formats : Prop :=
  ∀ (M : Model V) (codecs : Codecs M) (τ : V.Ty),
    (c.format M codecs τ).Lawful (Ty.Crosses M.toCarriers τ) ∧
      (c.format M codecs τ).WritesUnits (· < 256) (Ty.Crosses M.toCarriers τ)

end Statements

end Zkc.Core
