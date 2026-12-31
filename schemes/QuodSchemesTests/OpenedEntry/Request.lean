module

import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Soundness
import DemonstrandumTests.Support.KernelRfl

/-!
# The names at which the goals of the opened entry are stated

A goal takes the scheme and a position, with names as the only input of the registry. A request that
is not the assembly's names denotes no set of models, and the claim is false at every position
(`denied`). A goal that the model does not cover is not stated even at the assembly's names.
-/

namespace QuodSchemesTests.OpenedEntry.Request

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry

/-- The names of the hash of the line, and those of the hash of the tree. -/
def lineNames : ServiceName := request.services[0]
def treeNames : ServiceName := request.services[1]

example : request.services = [lineNames, treeNames] := rfl

/-- A request denotes no model, and no goal of the scheme holds at it. -/
def denied (bad : ModelRequest) : Prop :=
  assembly.registry.denotes (.ofNames bad) = none ∧ ∀ position, ¬ statement bad position

theorem reject_request {bad : ModelRequest} (different : bad ≠ request) : denied bad := by
  have refused : assembly.resolve bad = none := Assembly.refused (by rwa [names])
  refine ⟨?_, fun _ => Assembly.false_of_refused distinct refused⟩
  rw [Assembly.denotes_ofNames distinct, names]
  exact ite_eq_right fun known => different known.1

/-- The assembly's names with another for the hash of the line. -/
def withLine (line : ServiceName) : ModelRequest :=
  { request with services := [line, treeNames] }

/-- The assembly's names with another for the port of the hash of the line. -/
def withPort (change : PortName → PortName) : ModelRequest :=
  withLine { lineNames with ports := lineNames.ports.map change }

example : withLine lineNames = request ∧ withPort id = request := by decide +kernel

-- At the assembly's names both goals hold.
example : statement request ⟨0, by decide⟩ := Soundness.sound_holds
example : statement request ⟨1, by decide⟩ := Prover.complete_holds

-- Another unit, fresh sampling, a service that is missing or there twice, and the two in the other
-- order; a hash that captures the wire, and a problem that the assembly has not.
example : denied { request with units := [⟨key% "always.equal", 1⟩] } :=
  reject_request (by decide +kernel)
example : denied (withLine { lineNames with ideal := key% "sample" }) :=
  reject_request (by decide +kernel)
example : denied { request with services := [lineNames] } := reject_request (by decide +kernel)
example : denied { request with services := [lineNames, treeNames, treeNames] } :=
  reject_request (by decide +kernel)
example : denied { request with services := [treeNames, lineNames] } :=
  reject_request (by decide +kernel)
example : denied (withPort ({ · with operation := Core.send.key })) :=
  reject_request (by decide +kernel)
example : denied { request with problems := [key% "extra"] } :=
  reject_request (by decide +kernel)

-- The version of the unit that has a port, the name of a service and of the class that it charges,
-- and what a port gives of an answer and answers are the assembly's too.
example : denied (withPort fun port => { port with owner := { port.owner with version := 0 } }) :=
  reject_request (by decide +kernel)
example : denied (withLine { lineNames with instanceName := key% "fresh" }) :=
  reject_request (by decide +kernel)
example : denied (withLine { lineNames with charge := key% "free" }) :=
  reject_request (by decide +kernel)
example : denied (withPort ({ · with projection := key% "empty" })) :=
  reject_request (by decide +kernel)
example : denied (withPort ({ · with operation := .ofKind key% "field" .query })) :=
  reject_request (by decide +kernel)

/-! ## What the model does not cover

An error cannot name a count that no service of the model charges, or a reduction that it has
not. -/

/-- The scheme with another error in its goal of soundness. -/
def erring (error : Error) : CheckedScheme :=
  { scheme with goals := [{ goal with error }] }

example : model.covers overLine (erring goal.error) ⟨0, Nat.zero_lt_one⟩ = true := by
  decide +kernel

theorem uncovered : model.covers overLine (erring (.count key% "wrong")) ⟨0, Nat.zero_lt_one⟩ =
    false := by decide +kernel
example : model.covers overLine (erring (.advantage 0)) ⟨0, Nat.zero_lt_one⟩ = false := by
  decide +kernel
example : model.covers overLine (erring (.ratio (.literal 1) (.literal 0))) ⟨0, Nat.zero_lt_one⟩ =
    false := by decide +kernel

example : ¬ assembly.statement overLine request (erring (.count key% "wrong"))
    ⟨0, Nat.zero_lt_one⟩ := by
  rw [Assembly.statement_iff distinct]
  rintro ⟨-, -, -, covered, -⟩
  exact Bool.false_ne_true (uncovered.symm.trans covered)

-- A service is necessary for code that asks its operation: with that of the line alone the model
-- does not run the verifier.
example : model.runsCode false [] verifierCode = true ∧
    ({ model with ideals := model.ideals.take 1 } : Model vocabulary).runsCode false []
      verifierCode = false := by decide +kernel

end QuodSchemesTests.OpenedEntry.Request
