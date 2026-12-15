module

public import Quod.Store.Link
import Std.Data.DHashMap.Basic

/-!
# Selecting programs from a checked protocol root

Resolve before selecting any roles. Within a single batch reuse a child's program at
the same instance and request. A cell retains the ordinary check result and a proof
that erasing it gives the reference emission. Leading arguments stay on each edge.
The table never contains run-time results or state.
-/

namespace Quod.Datum.Store

variable {store : Store} {v : Vocabulary}

namespace Selection

private abbrev ProjectionResult := Except ProjectError
private abbrev Slots := List (Resolved × List Size)
private abbrev Packages := List (ResolvedPackage × List Size)
private abbrev Protocols := List (ResolvedDescription × List Size)
private abbrev Views := List (ProtocolView × List Size)

/-- A generated program can fail its independent code check. Preserve this distinction
from a projection error and carry the exact result with the program. -/
private structure Report (v : Vocabulary) where
  code : Resolved
  accepted : Bool
  exactCheck : code.checked v = accepted

private abbrev Uses (v : Vocabulary) := List (Report v × List Size)

private def erase (use : Report v × List Size) := (use.1.code, use.2)

private theorem checked_append (left right : Slots) :
    checkedAll v false (left ++ right) = (checkedAll v false left && checkedAll v false right) := by
  induction left with
  | nil => simp [checkedAll]
  | cons pair _ ih => cases pair; simp [checkedAll, ih, Bool.and_assoc]

private theorem checked_uses (uses : Uses v) :
    checkedAll v false (uses.map erase) = uses.all (fun x => x.1.accepted) := by
  induction uses with
  | nil => rfl
  | cons pair _ ih =>
    cases pair with
    | mk report ns => simp [checkedAll, erase, ih, report.exactCheck]

/-- Check only the new header and body. Ordinary dependencies have already passed,
and each child supplies its own report. -/
private def checkHere (n : Nat) (families : List Ty) (bindings : List (List OperationKey))
    (slots : Slots) (packages : Packages) (called : Uses v) (code : Def)
    (defs : checkedAll v false slots) (pkgs : checkedPackages v false packages) : Report v :=
  let children := slots ++ called.map erase
  ⟨.mk code n families bindings children packages,
    v.holds code.vocabulary && passed code.check &&
      code.toHeader.fits v n families bindings children packages &&
      called.all (fun p => p.1.accepted), by
    simp only [Resolved.checked, children, checked_append, checked_uses, defs, pkgs,
      Bool.true_and, Bool.and_true]⟩

private abbrev Evaluation (v : Vocabulary) (raw : ProjectionResult Resolved) :=
  {out : ProjectionResult (Report v) // out.map Report.code = raw}

/-- Each dependent entry can be used only at its own key and for a checked expansion
in this same store and vocabulary. -/
private structure Cell (store : Store) (v : Vocabulary) (key : Digest × Request) where
  result : ProjectionResult (Report v)
  agrees : ∀ d, store.Describes key.1 d → d.checked v = true →
    result.map Report.code = d.emit key.2

private abbrev Cache (store : Store) (v : Vocabulary) :=
  Std.DHashMap (Digest × Request) (Cell store v)

private def remember (valid : v.check = .ok ()) (name : Digest) (d : ResolvedDescription)
    (bound : store.Describes name d) (ok : d.checked v) (req : Request)
    (answer : Evaluation v (d.emit req)) (cache : Cache store v) : Cache store v :=
  cache.insert (name, req) ⟨answer.val, fun other source checked => by
    rw [← Describes.checked_unique valid bound source ok checked]
    exact answer.property⟩

private def edges (index : Indexed store) (name : Digest) : List Filler :=
  match index.read name with
  | some (.linked l) => l.protocols
  | _ => []

private theorem actual_edges (index : Indexed store) {d n fs bs slots packages children name}
    (source : store.Describes name (.mk d n fs bs slots packages children)) :
    store.BindsProtocols (edges index name) children := by
  cases source with
  | bind linked _ _ _ bound => simpa [edges, index.read_eq, linked] using bound

private theorem has_edge {es : List Filler} {child leading rest}
    (bound : store.BindsProtocols es ((child, leading) :: rest)) : es ≠ [] := by
  cases bound
  simp

private theorem child_bound {es : List Filler} {child leading rest}
    (bound : store.BindsProtocols es ((child, leading) :: rest)) :
    store.Describes (es.head (has_edge bound)).item child ∧
      store.BindsProtocols es.tail rest := by
  cases bound with
  | cons here tail => exact ⟨here, tail⟩

private def expected (children : Views) (index : Nat) (call : ProjectedCall) :
    ProjectionResult (Resolved × List Size) := do
  let some (emit, leading) := children[index]? | throw (.call call.site.protocol)
  return (← emit call.request, leading)

private abbrev Lookup (store : Store) (v : Vocabulary) (children : Views) :=
  (index : Nat) → (call : ProjectedCall) → Cache store v →
    {out : ProjectionResult (Report v × List Size) //
      out.map erase = expected children index call} × Cache store v

private def withLeading (leading : List Size) {raw : ProjectionResult Resolved}
    (answer : Evaluation v raw) :
    {out : ProjectionResult (Report v × List Size) //
      out.map erase = (do return (← raw, leading))} :=
  ⟨(do return (← answer.val, leading)), by
    rcases answer with ⟨out, rfl⟩
    cases out <;> rfl⟩

variable {children : Views}

private theorem add_call (call : ProjectedCall) (rest : List ProjectedCall)
    (x : Report v × List Size) (one : Except.ok (erase x) = ProjectedCall.bind children call)
    (xs : ProjectionResult (Uses v))
    (many : xs.map (List.map erase) = rest.mapM (ProjectedCall.bind children)) :
    (xs.map (x :: ·)).map (List.map erase) = (call :: rest).mapM (ProjectedCall.bind children) := by
  rw [List.mapM_cons, ← one, ← many]
  cases xs <;> rfl

/-- Retain every call and its arguments, even if multiple instructions reuse one cell. -/
private def gather (lookup : Lookup store v children) (cache : Cache store v)
    (calls : List ProjectedCall) :
    {out : ProjectionResult (Uses v) //
      out.map (List.map erase) = calls.mapM (ProjectedCall.bind children)} × Cache store v :=
  match calls with
  | [] => (⟨.ok [], rfl⟩, cache)
  | call :: rest =>
    let (first, next) := lookup call.site.protocol call cache
    have one : first.val.map erase = ProjectedCall.bind children call := first.property
    match h : first.val with
    | .error e => (⟨.error e, by rw [List.mapM_cons, ← one, h]; rfl⟩, next)
    | .ok x =>
      let (xs, last) := gather lookup next rest
      (⟨xs.val.map (x :: ·), add_call call rest x
        (by rw [h] at one; exact one) xs.val xs.property⟩, last)
termination_by structural calls

private def assemble (d : Description) (n : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (slots : Slots) (packages : Packages)
    (children : Views) (req : Request) (lookup : Lookup store v children)
    (defs : checkedAll v false slots) (pkgs : checkedPackages v false packages)
    (cache : Cache store v) :
    Evaluation v (d.materialize n families bindings slots packages children req) × Cache store v :=
  match h : req.generate d with
  | .error e => (⟨.error e, by simp only [Description.materialize, h]; rfl⟩, cache)
  | .ok result =>
    let (calls, last) := gather lookup cache result.children
    let output := calls.val.map fun used =>
      checkHere n families bindings slots packages used result.code defs pkgs
    (⟨output, by
      simp only [Description.materialize, h]
      change output.map Report.code = (do
        let bound ← result.children.mapM (ProjectedCall.bind children)
        return Resolved.mk result.code n families bindings (slots ++ bound) packages)
      rw [← calls.property]
      unfold output
      cases calls.val <;> rfl⟩, last)

private theorem both {a b : Bool} (ok : (a && b) = true) : a = true ∧ b = true := by
  simpa using ok

mutual

/-- Evaluate a request once at the chosen instance. Child requests are already in
formal order by construction. -/
private def inspect (index : Indexed store) (v : Vocabulary) (valid : v.check = .ok ())
    (d : ResolvedDescription) (ok : d.checked v) (name : Digest) (bound : store.Describes name d)
    (req : Request) (cache : Cache store v) : Evaluation v (d.emit req) × Cache store v :=
  match cache.get? (name, req) with
  | some cell => (⟨cell.result, cell.agrees d bound ok⟩, cache)
  | none =>
    match d with
    | .mk code n families bindings slots packages protocols =>
      let parts := both ok
      let plain := both parts.1
      let deps := both (both plain.1).1
      let lookup := atSite index v valid protocols parts.2 (edges index name)
        (actual_edges index bound)
      let (answer, last) := assemble code n families bindings slots packages
        (protocolViews protocols) req lookup (both deps.1).2 deps.2 cache
      (answer, remember valid name _ bound ok req answer last)
termination_by structural d

private def atSite (index : Indexed store) (v : Vocabulary) (valid : v.check = .ok ())
    (ps : Protocols) (ok : checkedProtocols v ps) (es : List Filler)
    (bound : store.BindsProtocols es ps) : Lookup store v (protocolViews ps) :=
  match ps with
  | [] => fun _ call cache =>
    (⟨.error (.call call.site.protocol), by simp [expected, protocolViews]; rfl⟩, cache)
  | (child, leading) :: rest =>
    let checks := both ok
    let bindings := child_bound bound
    fun i call cache =>
      match i with
      | 0 =>
        let (answer, last) := inspect index v valid child checks.1 (es.head (has_edge bound)).item
          bindings.1 call.request cache
        (withLeading leading answer, last)
      | k + 1 => atSite index v valid rest checks.2 es.tail bindings.2 k call cache
termination_by structural ps

end

private def choose (d : ResolvedDescription) (req : Request)
    (answer : Evaluation v (d.emit (req.canonical d.source.signature))) :
    {out : Option Resolved // out = d.program? v req} :=
  ⟨(do
    let report ← answer.val.toOption
    if report.accepted then some report.code else none), by
    rcases answer with ⟨out, eq⟩
    dsimp only
    unfold ResolvedDescription.program?
    rw [ResolvedDescription.emit_canonical] at eq
    rw [← eq]
    cases out with
    | error => rfl
    | ok report => simp [Except.map, Except.toOption, report.exactCheck]⟩

/-- The cache changes only the work, including for an empty list, repeated requests
or a failure partway through the list. -/
private def many (index : Indexed store) (v : Vocabulary) (valid : v.check = .ok ())
    (d : ResolvedDescription) (ok : d.checked v) (name : Digest) (bound : store.Describes name d)
    (requests : List Request) (cache : Cache store v) :
    {out : Option (List Resolved) // out = requests.mapM (fun req => d.program? v req)} :=
  match requests with
  | [] => ⟨some [], rfl⟩
  | req :: rest =>
    let (answer, next) := inspect index v valid d ok name bound
      (req.canonical d.source.signature) cache
    let one := choose d req answer
    match h : one.val with
    | none => ⟨none, by rw [List.mapM_cons, ← one.property, h]; rfl⟩
    | some code =>
      let other := many index v valid d ok name bound rest next
      ⟨other.val.map (code :: ·), by
        change other.val.map (code :: ·) =
          (req :: rest).mapM (fun req => d.program? v req)
        rw [List.mapM_cons, ← one.property, h, other.property]
        cases rest.mapM (fun req => d.program? v req) <;> rfl⟩
termination_by structural requests

end Selection

/-- Select after seeing the single resolved source. This lets a deployment derive
its verifier, the complementary group and the decision without linking again. -/
public def programsFor (store : Store) (v : Vocabulary) (entry : Digest)
    (requests : Description → List Request) : Option (ResolvedDescription × List Resolved) :=
  let index := store.indexed
  match linked : index.linkDescription v entry with
  | .error _ => none
  | .ok root =>
    let bound := describes_of_link ((index.linkDescription_eq v entry).symm.trans linked)
    let selected := Selection.many index v root.valid root.instanceValue root.checked entry
      bound (requests root.instanceValue.source) ∅
    selected.val.map (root.instanceValue, ·)

/-- A whole batch, in request order, or no result. The empty batch still checks the root. -/
public def programs (store : Store) (v : Vocabulary) (entry : Digest) (requests : List Request) :
    Option (List Resolved) :=
  (store.programsFor v entry (fun _ => requests)).map Prod.snd

/-- The exact code and ordinary check at each position, all for the same instance. -/
@[expose] public def Reads (v : Vocabulary) (d : ResolvedDescription) :
    List Request → List Resolved → Prop
  | [], [] => True
  | req :: rs, code :: cs =>
    (d.emit req = .ok code ∧ code.checked v = true) ∧ Reads v d rs cs
  | _, _ => False

/-- A client can select any position of a successful batch without knowing the
cache or the order of the other requests. -/
public theorem Reads.atPosition {d : ResolvedDescription} {requests : List Request}
    {codes : List Resolved} (selected : Reads v d requests codes) (i : Nat) :
    codes[i]? = requests[i]?.bind (fun request => d.program? v request) := by
  induction requests generalizing codes i with
  | nil =>
    cases codes with
    | nil => simp
    | cons => simp [Reads] at selected
  | cons request rest ih =>
    cases codes with
    | nil => simp [Reads] at selected
    | cons code more =>
      rw [Reads] at selected
      cases i with
      | zero => exact (ResolvedDescription.program_spec.mpr selected.1).symm
      | succ j => exact ih selected.2 j

private theorem reads_iff (d : ResolvedDescription) (rs : List Request) (cs : List Resolved) :
    rs.mapM (fun r => d.program? v r) = some cs ↔ Reads v d rs cs := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [Reads]
  | cons r rs ih =>
    rw [List.mapM_cons]
    cases h : d.program? v r with
    | none =>
      cases cs <;> simp [Reads, ← ResolvedDescription.program_spec, h]
    | some code =>
      cases b : rs.mapM (fun req => d.program? v req) <;> cases cs <;>
        simp [Reads, ← ResolvedDescription.program_spec, h, ← ih, b]

/-- Erasing the checked cache gives the same optional result as reference emission
and full recursive checks, including on failure. -/
public theorem programsFor_eq (store : Store) (v : Vocabulary) (entry : Digest)
    (requests : Description → List Request) :
    store.programsFor v entry requests = (store.resolveDescription v entry).bind fun d =>
      ((requests d.source).mapM (fun req => d.program? v req)).map (d, ·) := by
  unfold programsFor resolveDescription
  dsimp only
  split
  · rename_i h
    rw [(store.indexed.linkDescription_eq v entry).symm.trans h]
    rfl
  · rename_i root h
    rw [(store.indexed.linkDescription_eq v entry).symm.trans h]
    exact congrArg (Option.map (root.instanceValue, ·)) (Selection.many store.indexed v
      root.valid root.instanceValue root.checked entry
      (describes_of_link ((store.indexed.linkDescription_eq v entry).symm.trans h))
      (requests root.instanceValue.source) ∅).property

/-- A batch selected from the same rooted component is independent of the rest
of the store, even when the requests depend on the resolved source. -/
public theorem programsFor_agree {left right : Store} {entry : Digest}
    (same : left.Agrees right entry) (requests : Description → List Request) :
    left.programsFor v entry requests = right.programsFor v entry requests := by
  rw [programsFor_eq, programsFor_eq, resolveDescription, resolveDescription, linkDescription_eq same]

public theorem programs_agree {left right : Store} {entry : Digest}
    (same : left.Agrees right entry) (requests : List Request) :
    left.programs v entry requests = right.programs v entry requests := by
  rw [programs, programs, programsFor_agree same]

public theorem programsFor_iff {entry : Digest} {requests : Description → List Request}
    {d : ResolvedDescription} {out : List Resolved} :
    store.programsFor v entry requests = some (d, out) ↔
      v.check = .ok () ∧ store.Describes entry d ∧ d.checked v = true ∧
      Reads v d (requests d.source) out := by
  rw [programsFor_eq]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, linked, _, selected, rfl, rfl⟩
    obtain ⟨valid, bound, checked⟩ := resolveDescription_iff.mp linked
    exact ⟨valid, bound, checked, (reads_iff _ _ _).mp selected⟩
  · rintro ⟨valid, bound, checked, selected⟩
    exact ⟨d, resolveDescription_iff.mpr ⟨valid, bound, checked⟩, out,
      (reads_iff _ _ _).mpr selected, rfl, rfl⟩

/-- Agreement with the traversal-independent relation, without a cache on the right. -/
public theorem programs_iff {entry : Digest} {requests : List Request} {out : List Resolved} :
    store.programs v entry requests = some out ↔
      ∃ d, v.check = .ok () ∧ store.Describes entry d ∧ d.checked v = true ∧
        Reads v d requests out := by
  unfold programs
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨d, _⟩, found, rfl⟩
    exact ⟨d, programsFor_iff.mp found⟩
  · rintro ⟨d, result⟩
    exact ⟨(d, out), programsFor_iff.mpr result, rfl⟩

end Quod.Datum.Store
