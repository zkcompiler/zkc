module

public import Zkc.Core.Admission.Programs
import Zkc.Core.Program.Library

@[expose] public section

/-!
Admission elaborates and checks definitions in declaration order, then resolves the
association in that program. Each successful definition contributes its certified bounds, and
each function its summary to the catalogue that the definitions after it are checked against.
The program theorem uses the assembled bounds for functions and for every role. An error
identifies the first failed definition and includes the failures of all checked participants.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The check of definitions in order, after a program, a catalogue of its functions and the
bounds of its loops. The catalogue is carried: each function's check adds its own summary, so
no definition reads the headers before it again. -/
def admitFrom (p : Typed V) (catalog : BodyAnalysis.FunctionContracts p.headers.fns)
    (bounds : List (Place × Nat)) :
    List (Definition V) → Except (List (AdmissionRefusal V)) (Typed V × List (Place × Nat))
  | [] => .ok (p, bounds)
  | definition :: rest =>
      (checkDefinitionWith p.headers catalog definition).bind fun checked =>
        admitFrom (p.add checked.elaborated) checked.catalog (checked.bounds ++ bounds) rest

/-- A successful definition check returns exactly the named elaboration and the bounds
certified by that function or protocol's own check. -/
theorem checkDefinition_ok {hs : Headers V} {definition : Definition V} {e : Elaborated V hs}
    {bounds} (h : checkDefinition hs definition = .ok (e, bounds)) :
    elaborateDefinition hs definition = .ok e ∧ e.Checked bounds := by
  cases parsed : elaborateDefinition hs definition with
  | error errs => simp [checkDefinition, parsed, Except.mapError, Bind.bind, Except.bind] at h
  | ok typed =>
    cases chk : typed.checkBounds with
    | error errs => simp [checkDefinition, parsed, chk, Except.mapError, Bind.bind, Except.bind] at h
    | ok bs =>
      simp [checkDefinition, parsed, chk, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, bs.property⟩

/-- A successful check against a catalogue returns the named elaboration and the bounds that
the definition's own check certifies, as the check that computes the catalogue does. -/
theorem checkDefinitionWith_ok {hs : Headers V} {catalog : BodyAnalysis.FunctionContracts hs.fns}
    {definition : Definition V} {checked : CheckedDefinition V hs}
    (h : checkDefinitionWith hs catalog definition = .ok checked) :
    elaborateDefinition hs definition = .ok checked.elaborated ∧
      checked.elaborated.Checked checked.bounds :=
  checkDefinition_ok (by rw [← checkDefinitionWith_eq hs catalog, h]; rfl)

/-- Adding a checked definition puts its own bounds before the preceding declarations' bounds. -/
theorem admitFrom_accepted : ∀ (p : Typed V) (catalog : BodyAnalysis.FunctionContracts p.headers.fns)
    (bounds : List (Place × Nat)) (definitions : List (Definition V)) (q : Typed V)
    (bounds' : List (Place × Nat)),
    Defs.Accepted p.defs bounds → admitFrom p catalog bounds definitions = .ok (q, bounds') →
      Defs.Accepted q.defs bounds'
  | p, catalog, bounds, [], q, bounds', accepted, h => by cases h; exact accepted
  | p, catalog, bounds, definition :: rest, q, bounds', accepted, h => by
      obtain ⟨⟨e, mine, later'⟩, checked, later⟩ := ok_of_bind h
      apply admitFrom_accepted (p.add e) later' (mine ++ bounds) rest q bounds' _ later
      have pass := (checkDefinitionWith_ok checked).2
      cases e <;> exact ⟨mine, bounds, pass, accepted, rfl⟩

/-- Admission: every definition checked in order, then the association resolved in the program.
What it returns carries that its program is assured with its annotation, by the theorem of the
check of facts for a program. -/
def admit (named : NamedProgram V) (association : Association) :
    Except (List (AdmissionRefusal V)) (Admitted V) :=
  match admitted : admitFrom .empty (.empty V) [] named.definitions with
  | .error refusals => .error refusals
  | .ok (program, bounds) =>
      ((resolve program association).mapError (List.map AdmissionRefusal.association)).map fun resolved =>
        let accepted :=
          admitFrom_accepted .empty (.empty V) [] named.definitions program bounds rfl admitted
        ⟨program, ⟨bounds⟩, resolved, typed_program_sound program accepted⟩

/-- What admission gives: the program that its checks give, with its bounds as the annotation,
and the association resolved in it. -/
theorem admit_ok {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    (h : admit named assoc = .ok a) :
    admitFrom .empty (.empty V) [] named.definitions = .ok (a.program, a.annotation.bounds) ∧
      resolve a.program assoc = .ok a.association := by
  unfold admit at h
  split at h
  · cases h
  · rename_i program bounds admitted
    obtain ⟨resolved, found, same⟩ := ok_of_map h
    cases same
    refine ⟨admitted, ?_⟩
    cases resolvedAt : resolve program assoc with
    | ok _ => simpa [resolvedAt, Except.mapError] using found
    | error _ => simp [resolvedAt, Except.mapError] at found

end

end Zkc.Core
