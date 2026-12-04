module

public import Zkc.Core.Admission.Projections
public import Zkc.Core.Admission.Elaboration
public import Zkc.Core.Transform.Step
public import Zkc.Core.Transform.StoredDecisions

@[expose] public section

/-!
Each definition elaborates against its preceding headers. A function checks its stored
contracts and annotations. A protocol checks its projections at the participant numbers in
its header. The bounds carry the definition key and optional role that produced them.
The check of a definition is one, against a catalogue of the summaries of the functions before
it (`Elaborated.checkWith`). The incremental entry computes that catalogue from the headers
(`checkDefinition`); whole-program admission carries it from one definition to the next
(`checkDefinitionWith`), and the two give the same result (`checkDefinitionWith_eq`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

open BodyAnalysis BodyAnalysis.RoleContracts

/-- A protocol contributes bounds from all of its declared projections. -/
def ProtocolAccepted {hs : Headers V} (hdr : ProtocolHeader V) {inputs : Names hdr.ins}
    (body : Prot V hs hdr inputs) (bounds : List (Place × Nat)) : Prop :=
  ∃ (catalog : FunctionContracts hs.fns)
    (evidence : CheckedProjections catalog hdr body (List.range hdr.roles)), evidence.bounds = bounds

def Elaborated.Checked {hs : Headers V} : Elaborated V hs → List (Place × Nat) → Prop
  | .fn _ inputs body ok _ notes, bounds => (TypedFn.mk inputs body ok notes).check = .ok bounds
  | .protocol hdr _ body _ _, bounds => ProtocolAccepted hdr body bounds

/-- The check of an elaborated definition against a catalogue of the functions before it:
its bounds with its check as erased evidence, and the catalogue of the functions through it.
A function's own summary joins the catalogue; a protocol leaves it as it was. This is the one
check of a definition: with the catalogue computed from the headers it is `checkBounds`, and
admission carries the catalogue from one definition to the next. -/
def Elaborated.checkWith {hs : Headers V} (catalog : FunctionContracts hs.fns) :
    (e : Elaborated V hs) →
      Except (List (AdmissionRefusal V))
        ({bs : List (Place × Nat) // e.Checked bs} × FunctionContracts e.headers.fns)
  | .fn hdr inputs body ok fresh notes =>
    match checked : checkStoredWith catalog (TypedFn.mk inputs body ok notes) with
    | .error errs => .error (errs.map fun f => .definition (.fn f))
    | .ok bs =>
      match read : readHeader hdr with
      | .error source => (checkStoredWith_reads checked source read).elim
      | .ok summary =>
        .ok (⟨bs, (checkStored_carried catalog _).trans checked⟩,
          catalog.cons summary fun found => fresh (List.mem_append_left _ found))
  | .protocol hdr _ body _ _ =>
    match checkDeclared catalog hdr body with
    | .error errors => .error (errors.flatMap fun (r, err) => projectionRefusals catalog hdr.key r err)
    | .ok evidence => .ok (⟨evidence.bounds, catalog, evidence, rfl⟩, catalog)

/-- Inspect an elaborated definition once and retain its check as erased evidence. The
catalogue is the one that the headers before the definition give. -/
def Elaborated.checkBounds {hs : Headers V} (e : Elaborated V hs) :
    Except (List (AdmissionRefusal V)) {bs : List (Place × Nat) // e.Checked bs} :=
  match FunctionContracts.check hs.fns with
  | .error err => .error [.definition (.fn (FunctionReport.catalog hs.fns e.key err))]
  | .ok catalog => (e.checkWith catalog).map (·.1)

/-- Against any catalogue of the functions before it, a definition's check gives what
`checkBounds` gives. -/
theorem Elaborated.checkWith_bounds {hs : Headers V} (catalog : FunctionContracts hs.fns)
    (e : Elaborated V hs) : (e.checkWith catalog).map (·.1) = e.checkBounds := by
  simp only [Elaborated.checkBounds, FunctionContracts.check_complete catalog]

/-- Elaborate the named definition and check its function or every declared role projection. -/
def checkDefinition (hs : Headers V) (definition : Definition V) :
    Except (List (AdmissionRefusal V)) (Elaborated V hs × List (Place × Nat)) := do
  let e ← (elaborateDefinition hs definition).mapError (List.map AdmissionRefusal.definition)
  let bounds ← e.checkBounds
  return (e, bounds.val)

/-- A definition elaborated and checked after others: its bounds, and the catalogue of the
functions through it. -/
structure CheckedDefinition (V : Vocabulary) (hs : Headers V) where
  elaborated : Elaborated V hs
  bounds : List (Place × Nat)
  catalog : FunctionContracts elaborated.headers.fns

/-- Elaborate the named definition and check it against a catalogue of the functions before
it. -/
def checkDefinitionWith (hs : Headers V) (catalog : FunctionContracts hs.fns)
    (definition : Definition V) : Except (List (AdmissionRefusal V)) (CheckedDefinition V hs) := do
  let e ← (elaborateDefinition hs definition).mapError (List.map AdmissionRefusal.definition)
  let checked ← e.checkWith catalog
  return ⟨e, checked.1.val, checked.2⟩

/-- Against any catalogue of the functions before it, the check of a definition gives what
`checkDefinition` gives. -/
theorem checkDefinitionWith_eq (hs : Headers V) (catalog : FunctionContracts hs.fns)
    (definition : Definition V) :
    (checkDefinitionWith hs catalog definition).map (fun checked => (checked.elaborated, checked.bounds)) =
      checkDefinition hs definition := by
  simp only [checkDefinitionWith, checkDefinition, ← Elaborated.checkWith_bounds catalog]
  cases (elaborateDefinition hs definition).mapError (List.map AdmissionRefusal.definition) with
  | error refusals => rfl
  | ok e => cases h : e.checkWith catalog <;> simp only [h, bind, Except.bind, Except.map, pure, Except.pure]

/-- The check of one definition against the headers of those before it: the headers with the
definition's. -/
def check (hs : Headers V) (definition : Definition V) :
    Except (List (AdmissionRefusal V)) (Headers V) :=
  (checkDefinition hs definition).map fun checked => checked.1.headers

/-- A check of definitions one at a time, each against the headers that the check of those
before it gave. -/
def checkAll (step : Headers V → Definition V → Except (List (AdmissionRefusal V)) (Headers V)) :
    Headers V → List (Definition V) → Except (List (AdmissionRefusal V)) (Headers V)
  | hs, [] => .ok hs
  | hs, definition :: rest => (step hs definition).bind fun hs' => checkAll step hs' rest

/-- Each definition passed its applicable checks and contributed exactly its bounds, in
reverse declaration order. Bounds of a protocol are ordered by participant number. -/
def Defs.Accepted : {hs : Headers V} → Defs V hs → List (Place × Nat) → Prop
  | _, .nil, bounds => bounds = []
  | _, .fn hdr inputs body ok rest notes, bounds => ∃ mine others,
      (TypedFn.mk inputs body ok notes).check = .ok mine ∧
        Defs.Accepted rest others ∧ bounds = mine ++ others
  | _, .protocol hdr _ body _ rest, bounds => ∃ mine others,
      ProtocolAccepted hdr body mine ∧ Defs.Accepted rest others ∧ bounds = mine ++ others

end

end Zkc.Core
