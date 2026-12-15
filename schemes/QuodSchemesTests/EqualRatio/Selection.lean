module

import QuodSchemes.EqualRatio.Soundness
import QuodSchemes.EqualRatio.Completeness
import QuodSchemes.EqualRatio.Installation
import DemonstrandumTests.Support.KernelRfl

/-!
A goal takes the approved scheme and a position, with names as the only input of the registry.
A request that is not the assembly's names denotes no set of models, and the claim is false at
every position. A scheme that the model does not cover is not stated even at the approved
request.
-/

namespace QuodSchemesTests.EqualRatio.Selection

open Demonstrandum Quod.Datum QuodSchemes.EqualRatio
open QuodLibrary.Hash (typed challenge)

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F] [Fintype F]

private def binding : ServiceName := ⟨cache, Ideal.oracleKey, oracle, [typed]⟩

private def denied (bad : ModelRequest) : Prop :=
  (assembly F).registry.denotes (.ofNames bad) = none ∧
    ∀ position, ¬ statement F bad position

private theorem reject_request (bad : ModelRequest) (different : bad ≠ request) :
    denied F bad := by
  have refused : (assembly F).resolve bad = none :=
    Assembly.refused (by rwa [names])
  refine ⟨?_, fun _ => Assembly.false_of_refused (distinct F) refused⟩
  rw [Assembly.denotes_ofNames (distinct F), names]
  exact ite_eq_right fun known => different known.1

example : statement F request ⟨0, Nat.zero_lt_two⟩ := Soundness.sound F
example : statement F request ⟨1, Nat.one_lt_two⟩ := Completeness.complete_holds F

-- Substituted arithmetic, fresh sampling, missing and duplicated ports,
-- capture of the wire, and an unapproved problem.
example : denied F { request with units :=
    [⟨key% "always.equal", 1⟩, QuodLibrary.Hash.declarations.name] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services := [{ binding with ideal := key% "sample" }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services := [] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services := [binding, binding] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services :=
    [{ binding with ports := [{ typed with operation := Core.send.key }] }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with problems := [key% "extra"] } :=
  reject_request F _ (by decide +kernel)

-- Version, state, budget, input and table access are also fixed.
example : denied F { request with services := [{ binding with ports :=
    [{ typed with owner := { typed.owner with version := 0 } }] }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services :=
    [{ binding with instanceName := key% "fresh" }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services := [{ binding with charge := key% "free" }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services :=
    [{ binding with ports := [{ typed with projection := key% "empty" }] }] } :=
  reject_request F _ (by decide +kernel)
example : denied F { request with services := [{ binding with ports :=
    [{ typed with operation := .ofKind (key% "field") .query }] }] } :=
  reject_request F _ (by decide +kernel)

-- A different scheme with a zero denominator is admitted and its request is the assembly's,
-- but its model does not cover the goal: it is not stated, even at the approved request.
omit [Fintype F] in
theorem uncovered :
    (model F).covers Deployments.transcriptAndChannel (scheme 0) ⟨0, Nat.zero_lt_two⟩ = false := by
  kernel_rfl

omit [Fintype F] in
example : ¬ (assembly F).statement request (scheme 0) ⟨0, Nat.zero_lt_two⟩ := by
  rw [Assembly.statement_iff (distinct F)]
  rintro ⟨-, -, -, covered, -⟩
  exact Bool.false_ne_true ((uncovered F).symm.trans covered)

-- Registering a valid service is necessary for code using its operation.
-- An error cannot name a counter or reduction outside this installation.
omit [Fintype F] in
example : ({ model F with ideals := [] } : Model vocabulary).runsCode false [] linkedVerify =
    false := by kernel_rfl

omit [Fintype F] in
example : (model F).covers Deployments.transcriptAndChannel { scheme 5 with goals := [
    { goal 5 with error := .count (key% "wrong") }] } ⟨0, Nat.zero_lt_one⟩ = false := by
  kernel_rfl

omit [Fintype F] in
example : (model F).covers Deployments.transcriptAndChannel { scheme 5 with goals := [
    { goal 5 with error := .advantage 0 }] } ⟨0, Nat.zero_lt_one⟩ = false := by
  kernel_rfl

end QuodSchemesTests.EqualRatio.Selection
