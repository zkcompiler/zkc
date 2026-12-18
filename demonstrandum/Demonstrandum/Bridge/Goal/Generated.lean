module

public import Demonstrandum.Statement.Template
public import Demonstrandum.Semantics.Checked.Effects
import Demonstrandum.Semantics.Checked.EffectBound
import Demonstrandum.Bridge.Program.Restrict

/-!
# The generated programs of a scheme, as the proof of a goal takes them

A proof of a goal of a scheme starts from what the statement layer computes of the scheme at a
registry of deployments: that it has no setup, the verifier and the prover that the registry
reads its deployment into, and the types of the calling convention of the games. These are
facts of data, the same for every goal of the scheme, and a proof names them once:

* `CheckedScheme.GeneratedVerifier` is what the games of soundness and of knowledge read;
* `CheckedScheme.GeneratedProver` is what the game of completeness offline reads, and gives the
  first (`CheckedScheme.GeneratedProver.verifier`), since the convention of the prover is the
  convention of the games.

The programs and the types are parameters and not fields: the premises about what the programs
mean are stated at them.

The programs that projection gives of the claim's stage are checked code, so each performs only
the operations of its interface, at every interpretation, naturals and arguments
(`CheckedScheme.hearer_only`, `CheckedScheme.decision_only`, `CheckedScheme.speaker_only`), and
a decision whose interface is empty is how it ends (`CheckedScheme.decision_ends`). What a proof
owes of the interfaces is therefore their lists of keys, which the kernel decides.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {v : Vocabulary}

namespace CheckedScheme

/-- **The generated verifier of a scheme with no setup**, at a registry of deployments: the
registry reads the scheme's deployment into the verifier, and the calling convention of the
games has the types. -/
structure GeneratedVerifier (scheme : CheckedScheme) (v : Vocabulary) (deployments : Deployments)
    (verify : Resolved) (inputs : GameInputs) : Prop where
  /-- The scheme has no setup stage. -/
  bare : scheme.setupStage = none
  /-- The verifier that the registry reads the deployment into. -/
  generated : scheme.verifier v deployments = some verify
  /-- The types of the calling convention of the games. -/
  convention : scheme.inputs v deployments = some inputs

/-- **The generated verifier and prover of a scheme with no setup**, run offline, at a registry
of deployments: the registry reads the scheme's deployment into the two programs, the deployment
is not over a channel, and the calling convention of the prover has the types. -/
structure GeneratedProver (scheme : CheckedScheme) (v : Vocabulary) (deployments : Deployments)
    (verify prove : Resolved) (inputs : GameInputs) : Prop where
  /-- The scheme has no setup stage. -/
  bare : scheme.setupStage = none
  /-- The verifier that the registry reads the deployment into. -/
  generated : scheme.verifier v deployments = some verify
  /-- The prover that the registry reads the deployment into. -/
  proving : scheme.prover v deployments = some prove
  /-- The honest run is offline. -/
  offline : scheme.deployment.coins ≠ .channel
  /-- The types of the calling convention of the prover, which are those of the games. -/
  convention : scheme.proverInputs v deployments = some inputs

/-- The generated verifier of a scheme whose prover is generated: the convention of the prover is
the convention of the games. -/
theorem GeneratedProver.verifier {scheme : CheckedScheme} {deployments : Deployments}
    {verify prove : Resolved} {inputs : GameInputs}
    (programs : scheme.GeneratedProver v deployments verify prove inputs) :
    scheme.GeneratedVerifier v deployments verify inputs :=
  ⟨programs.bare, programs.generated, (proverInputs_valued programs.convention).1⟩

end CheckedScheme

/-- The program of a role performs only the operations of its interface: it is the restriction
of checked code, which has the code's meaning and its signature. -/
theorem ResolvedDescription.roleProgram_only (I : Interpretation v) {stage : ResolvedDescription}
    {request : Request} {role : Resolved} (found : stage.roleProgram? v request = some role)
    (naturals : List Nat) (arguments : List (Val I.carrier)) :
    Effects.Only role.signature.interface.keys (meaning I role naturals arguments) := by
  obtain ⟨projected, projects, rfl⟩ := ResolvedDescription.roleProgram_spec.mp found
  have checked := (ResolvedDescription.program_spec.mp projects).2
  rw [meaning_restrict I checked, Resolved.signature_restrict]
  exact Effects.of_checked I false projected checked naturals arguments

namespace CheckedScheme

variable {scheme : CheckedScheme}

/-- **The hearer of a scheme performs only the operations of its interface.** -/
theorem hearer_only (I : Interpretation v) {hearing : Resolved}
    (heard : scheme.hearer v = some hearing) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    Effects.Only hearing.signature.interface.keys (meaning I hearing naturals arguments) := by
  obtain ⟨stage, -, found⟩ := Option.bind_eq_some_iff.mp heard
  obtain ⟨-, -, -, -, checked⟩ := ResolvedDescription.hearer_spec found
  exact Effects.of_checked I false hearing checked naturals arguments

/-- **The decision of a scheme performs only the operations of its interface.** -/
theorem decision_only (I : Interpretation v) {decision : Resolved}
    (decided : scheme.decision v = some decision) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    Effects.Only decision.signature.interface.keys (meaning I decision naturals arguments) := by
  obtain ⟨stage, -, found⟩ := Option.bind_eq_some_iff.mp decided
  exact ResolvedDescription.roleProgram_only I found naturals arguments

/-- **The speaking group's program of a scheme performs only the operations of its
interface.** -/
theorem speaker_only (I : Interpretation v) {speaker : Resolved}
    (spoke : scheme.speaker v = some speaker) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    Effects.Only speaker.signature.interface.keys (meaning I speaker naturals arguments) := by
  obtain ⟨stage, -, found⟩ := Option.bind_eq_some_iff.mp spoke
  exact ResolvedDescription.roleProgram_only I found naturals arguments

/-- **A decision that asks nothing is how it ends**: a value, or an exit. -/
theorem decision_ends (I : Interpretation v) {decision : Resolved}
    (decided : scheme.decision v = some decision)
    (quiet : decision.signature.interface.keys = []) (naturals : List Nat)
    (arguments : List (Val I.carrier)) :
    ∃ outcome : Except Ending (Val I.carrier),
      meaning I decision naturals arguments = orEnd outcome :=
  Effects.orEnd_of_only (quiet ▸ decision_only I decided naturals arguments)

end CheckedScheme

end

end Demonstrandum
