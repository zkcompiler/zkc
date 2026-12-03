import Zkc.Tests.Core.Deployment.WitnessFixtures
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Core.Program.OccurrenceLemmas
import Zkc.Core.Program.LineTag
import Zkc.Core.Statements
import Zkc.Core.Format.Theorems
import Zkc.Core.Scheme.Theorems
import Zkc.Core.Run.Theorems
import Zkc.Core.Admission.RoleValidity

/-!
Kernel-checked structural, injectivity, and projection properties over deployment lines,
preserved in audited `ZkcCoreTests` while concrete finite-model execution regressions run
natively in `zkc-core-tests`.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-! ## The functions that are built, and the statements that they meet -/

/-- The functions of the core at the fixtures' encoder. The two entries that are not built
(`eraseRole`, `schedule`) are given trivially; no statement below reads them. -/
def builtFunctions : Functions deployVocab where
  elaborate := elaborateProgram
  eraseRole := fun {_} _ {_} {_} _ => .mk [] [] []
  format := canonicalFormat
  admit := admit
  check := check
  resolve := Declaration.resolve deployEncoder
  identity := schemeIdentity deployEncoder
  run := fun M r _ p source limit => runProcess M source r p limit
  schedule := fun _ _ _ _ _ _ _ => ([], fun _ => .limit)

/-- **The four statements about the format, a scheme's resolution and identity and the executor
that are proved**, at those functions. `Statements.deployedSafe` is not proved. -/
theorem built_statements :
    Statements.formats builtFunctions ∧ Statements.resolveKeeps builtFunctions ∧
      Statements.identityReads builtFunctions ∧ Statements.executorRuns builtFunctions :=
  ⟨canonicalFormat_formats builtFunctions rfl,
    declarationResolve_resolveKeeps deployEncoder builtFunctions rfl,
    schemeIdentity_identityReads deployEncoder builtFunctions rfl,
    runProcess_executorRuns builtFunctions fun _ _ _ _ _ _ => rfl⟩

/-- **A role of the fixtures' program is safe against every valid reply**
(`rolesSafe_validReply`): on valid inputs it never stops `undefined` and returns valid values,
at every protocol of the admitted suite and every role, whatever valid value an effect is
answered with. -/
theorem suite_roles_safe_on_valid_replies {hdr : ProtocolHeader deployVocab}
    (callee : Member admittedSuite.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV deployModel r) hdr.ins) (valid : args.All (RV.Valid deployModel r)) :
    (roleMeaning deployModel admittedSuite.program callee r path args).Every
      (ValidReply deployModel) (fun outs => outs.All (RV.Valid deployModel r))
      (· ≠ .undefined) :=
  rolesSafe_validReply deployModel admittedSuite_ok callee r path args valid

/-- The canonical format of a pair of a scalar and a point of the fixtures' model is lawful on
the values that cross (`canonicalFormat_lawful`), which here are the valid ones: the type has
no natural and no length. -/
theorem canonical_format_of_a_pair :
    (canonicalFormat deployModel deployCodecs
      (.tuple (.cons dScalar (.cons dPoint .nil)))).Lawful
      (deployModel.Valid (.tuple (.cons dScalar (.cons dPoint .nil)))) :=
  canonicalFormat_lawful deployModel deployCodecs (.tuple (.cons dScalar (.cons dPoint .nil)))

/-- The valid pair `(7, 13)` is written as two bytes and read back, by the law. -/
theorem canonical_pair_reads_back :
    ∃ bytes, (canonicalFormat deployModel deployCodecs
        (.tuple (.cons dScalar (.cons dPoint .nil)))).write ((7 : Nat), ((13 : Nat), ())) =
          .ok bytes ∧
      ∀ rest, (canonicalFormat deployModel deployCodecs
        (.tuple (.cons dScalar (.cons dPoint .nil)))).read (bytes ++ rest) =
          .ok (((7 : Nat), ((13 : Nat), ())), rest) :=
  canonical_format_of_a_pair.readsBack _
    ⟨(by decide : (7 : Nat) < 11), (by decide : (13 : Nat) < 23), trivial⟩

/-- A `nat` at `2^64` does not cross, and the canonical format refuses to write it. -/
theorem canonical_nat_unfit :
    (canonicalFormat deployModel deployCodecs .nat).write (2 ^ 64) = .error .unfit :=
  rfl

/-! ## The identity, the places and the keys of the lines -/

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

/-- The key of the tests' grind: that of the first grind of a scheme. -/
def grindKey : Key := LineTag.key (.grind 0) .line

/-- The Schnorr fixtures' challenge is guarded. -/
def guardedChallenge (site : Site) : Bool := decide (site = ⟨[], ⟨13⟩⟩)

/-- The grind of the tests, for a scheme. -/
def grindOf (L : Lines deployVocab) : Line deployModel L.prover L.verifier :=
  Grind.line guardedChallenge DeployLaw.scalar dScalar grindKey L.apart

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
