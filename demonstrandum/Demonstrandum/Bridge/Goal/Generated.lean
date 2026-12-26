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

**What a scheme names once.** Three programs are what projection gives of the claim's stage: the
hearer, the decision and the program of the roles that speak (`StagePrograms`). A scheme with this
stage has them as its hearer, its decision and its speaker (`StagePrograms.scheme_hearer`,
`StagePrograms.scheme_decision`, `StagePrograms.scheme_speaker`), and the laws of what projection
gives start from the same three equations. Which verifier and prover a reader makes of them is for
the unit that supplies the reader. The calling conventions then follow from types
(`CheckedScheme.GeneratedVerifier.of_types`, `CheckedScheme.GeneratedVerifier.prover`): those of the
two programs, and those of the relation (`CheckedScheme.RelationTyped`). The other way, a convention
gives the types of the programs (`CheckedScheme.GeneratedVerifier.types`,
`CheckedScheme.GeneratedProver.types`, in `Demonstrandum.Publication`).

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

/-- **What projection gives of a stage, as a scheme runs it**, in a vocabulary: the live program of
the public verifiers called at a claim, the decision, and the program of the roles that speak. -/
structure StagePrograms (v : Vocabulary) (stage : ResolvedDescription)
    (hearer decision speaker : Resolved) : Prop where
  /-- Projection gives the hearer. -/
  heard : stage.hearer? v = some hearer
  /-- Projection gives the decision. -/
  decided : stage.roleProgram? v .decide = some decision
  /-- Projection gives the program of the roles that speak. -/
  spoke : stage.roleProgram? v (.live (CheckedScheme.speakers stage.source.signature)) =
    some speaker

namespace StagePrograms

variable {stage : ResolvedDescription} {hearer decision speaker : Resolved}
  (programs : StagePrograms v stage hearer decision speaker) {scheme : CheckedScheme}
  (last : scheme.claimStage = some stage)
include programs last

/-- The hearer of a scheme whose claim's stage has these programs. -/
theorem scheme_hearer : scheme.hearer v = some hearer := by
  rw [CheckedScheme.hearer, last]
  exact programs.heard

/-- The decision of a scheme whose claim's stage has these programs. -/
theorem scheme_decision : scheme.decision v = some decision := by
  rw [CheckedScheme.decision, last]
  exact programs.decided

/-- The speaker of a scheme whose claim's stage has these programs. -/
theorem scheme_speaker : scheme.speaker v = some speaker := by
  rw [CheckedScheme.speaker, last]
  exact programs.spoke

end StagePrograms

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

/-! ### The calling conventions, from types -/

/-- **What the games read of the relation of a scheme**, at the type of a claim and that of a
witness: at the naturals of the scheme the relation takes the two and gives a Boolean, the two are
data, and there is a claim. -/
structure RelationTyped (scheme : CheckedScheme) (claim witness : GroundTy) : Prop where
  /-- The relation takes a claim and a witness. -/
  takes : parametersAt scheme.relation scheme.naturals = [claim, witness]
  /-- The relation gives a Boolean. -/
  gives : scheme.relation.signature.result.eval scheme.naturals [] [] = .bool
  /-- The claim and the witness are data. -/
  data : GroundTy.isDataAll [claim, witness] = true
  /-- The type of the claim has a value. -/
  valued : claim.hasValue = true

/-- **The generated verifier of a scheme, from its type.** At the naturals of the scheme it takes a
tag, a claim and a proof and gives the empty tuple, the relation is typed at the claim, and a proof
is data that has a value. The calling convention of the games then has these types. -/
theorem GeneratedVerifier.of_types {scheme : CheckedScheme} {deployments : Deployments}
    {verify : Resolved} {claim proof witness : GroundTy} (bare : scheme.setupStage = none)
    (generated : scheme.verifier v deployments = some verify)
    (takes : parametersAt verify scheme.naturals = [.bytes, claim, proof])
    (gives : verify.signature.result.eval scheme.naturals [] [] = .tuple [])
    (relation : scheme.RelationTyped claim witness) (data : proof.isData = true)
    (valued : proof.hasValue = true) :
    scheme.GeneratedVerifier v deployments verify ⟨claim, proof, witness⟩ := by
  have empty : scheme.contextAt = [] := by simp [contextAt, context, bare]
  have both := relation.data
  simp only [GroundTy.isDataAll, Bool.and_true, Bool.and_eq_true] at both
  refine ⟨bare, generated, ?_⟩
  simp only [inputs, generated, Option.bind_eq_bind, Option.bind_some, takes, gives, empty,
    List.length_nil, List.drop_zero, List.take_zero, relation.takes, relation.gives, claimAt,
    List.isEmpty_nil, ↓reduceIte, GroundTy.sameAll, GroundTy.same_self, GroundTy.isDataAll, both,
    data, relation.valued, valued, Bool.and_self]

/-- **The generated prover beside the generated verifier, from its type.** The scheme's deployment
is not over a channel. At the naturals of the scheme the prover takes a tag, a claim and a witness
and gives a proof, of the types that the games have, and there is a witness. The calling convention
of the prover then has these types. -/
theorem GeneratedVerifier.prover {scheme : CheckedScheme} {deployments : Deployments}
    {verify prove : Resolved} {claim proof witness : GroundTy}
    (programs : scheme.GeneratedVerifier v deployments verify ⟨claim, proof, witness⟩)
    (proving : scheme.prover v deployments = some prove)
    (offline : scheme.deployment.coins ≠ .channel)
    (takes : parametersAt prove scheme.naturals = [.bytes, claim, witness])
    (gives : prove.signature.result.eval scheme.naturals [] [] = proof)
    (valued : witness.hasValue = true) :
    scheme.GeneratedProver v deployments verify prove ⟨claim, proof, witness⟩ := by
  have empty : scheme.contextAt = [] := by simp [contextAt, context, programs.bare]
  refine ⟨programs.bare, programs.generated, proving, offline, ?_⟩
  simp only [proverInputs, programs.convention, proving, Option.bind_eq_bind, Option.bind_some,
    takes, gives, empty, List.length_nil, List.drop_zero, List.take_zero, GroundTy.sameAll,
    GroundTy.same_self, valued, Bool.and_self, ↓reduceIte]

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
