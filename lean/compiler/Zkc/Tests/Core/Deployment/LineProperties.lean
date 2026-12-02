import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Core.Program.OccurrenceLemmas
import Zkc.Core.Program.LineTag

/-!
Kernel-checked structural, injectivity, and projection properties over deployment lines,
preserved in audited `ZkcCoreTests` while concrete finite-model execution regressions run
natively in `zkc-core-tests`.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- Two schemes with one identity have one declaration (`schemeIdentity_injective`, by the
encoder's injectivity). -/
theorem identity_determines_declaration (a₁ a₂ : Admitted deployVocab)
    (declaration₁ declaration₂ : Declaration)
    (same : schemeIdentity deployEncoder a₁ declaration₁ =
      schemeIdentity deployEncoder a₂ declaration₂) :
    declaration₁ = declaration₂ :=
  (schemeIdentity_injective deployEncoder deployEncoder_injective a₁ a₂ declaration₁
    declaration₂ same).1

/-- By `encodePlace_injective`: two iterations of a loop and two attempts of a retry have
distinct place encodings. -/
theorem places_of_two_iterations_and_of_two_attempts :
    encodePlace (⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence) ≠
        encodePlace (⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩ : Occurrence) ∧
      encodePlace (⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence) ≠
        encodePlace (⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩ : Occurrence) :=
  ⟨fun same => absurd (encodePlace_injective same) (by decide),
    fun same => absurd (encodePlace_injective same) (by decide)⟩

/-- The three keys of a scheme's own lines are pairwise distinct. -/
theorem lines_keys_differ :
    Lines.tellsProver ≠ Lines.tellsVerifier ∧ Lines.tellsVerifier ≠ Lines.transports ∧
      Lines.tellsProver ≠ Lines.transports := by
  decide

/-- Representative mapping from `Resolution.Check` variants to Core `Rule` identifiers. -/
theorem checks_map_to_the_cores_rules :
    [Resolution.Check.written, .message, .scope, .layoutUnit, .sessionTag, .law,
      .lawOperands].map (·.rule) =
      [.callee, .protocol, .attempt, .linear, .literal, .row, .operands] := by
  decide

/-- The key of the tests' grind: that of the first grind of a scheme. -/
def grindKey : Key := LineTag.key (.grind 0) .line

/-- The Schnorr fixtures' challenge is guarded. -/
def guardedChallenge (site : Site) : Bool := decide (site = ⟨[], ⟨13⟩⟩)

/-- The grind of the tests, for a scheme. -/
def grindOf (L : Lines deployVocab) : Line deployModel L.prover L.verifier :=
  Grind.line guardedChallenge () dScalar grindKey L.apart

/-- A key of another line than the scheme's telling line, for each role. -/
def otherTeller : Key := LineTag.key (.grind 1) .prover
def otherTellerOfVerifier : Key := LineTag.key (.grind 1) .verifier

/-- The keys of the lines are pairwise distinct via `LineTag.key_injective`. -/
theorem line_keys_apart :
    grindKey ≠ Lines.tellsProver ∧ grindKey ≠ Lines.tellsVerifier ∧
      grindKey ≠ Lines.transports ∧ otherTeller ≠ Lines.tellsProver ∧ otherTeller ≠ grindKey :=
  ⟨fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide)⟩

noncomputable section

/-- The two roles of the Schnorr scheme are roles of its entry. -/
theorem schnorr_roles_of_entry :
    schnorrLines.prover < schnorrLines.entry.roles ∧
      schnorrLines.verifier < schnorrLines.entry.roles := by
  decide +kernel

/-- Each role under its side of the Schnorr lines is a projection of the protocol under them,
in both the asking world and the derived world. -/
example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_prover_projects deployModel (.asked idealServiceKey) values

example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_verifier_projects deployModel (.asked idealServiceKey) values

example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_prover_projects deployModel .derived values

example (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.own_verifier_projects deployModel .derived values

/-- Projection and blame theorems instantiated on the list with a grind line above the scheme's
telling line. -/
example (world : Challenge) (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.prover_projects deployModel
    (grindOf schnorrLines :: schnorrLines.lines deployModel world values) values

example (world : Challenge) (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.verifier_projects deployModel
    (grindOf schnorrLines :: schnorrLines.lines deployModel world values) values

example (ls : List (Line deployModel schnorrLines.prover schnorrLines.verifier))
    (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.protocol_blames deployModel ls schnorr_roles_of_entry.1 schnorr_roles_of_entry.2
    values

end

end Zkc.Core.Tests.Deployment
