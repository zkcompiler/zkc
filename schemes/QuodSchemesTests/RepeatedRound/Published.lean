module

public import DemonstrandumTests.Statement.Published
public import QuodSchemes.RepeatedRound.Published
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.World.Worlds
import Demonstrandum.Semantics.Signature
import Demonstrandum.Statement.Published.Laws
import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.Provers

/-!
# What is published of the repeated round, and what is not

The library publishes the scheme at two rounds and challenges of a whole byte. The same statements
hold at one round with challenges below three and below four, and at two rounds with challenges
below four, each at the digest of its instance.

**What is refused.** Of each thing that a statement asks there is an instance, or a statement, that
lacks it and has the others:

- a pin, a purpose, a format, a slot, a capacity or a language that is another than that of the
  verifier or of the catalogue, a transcript or a channel, and a verifier that is no line;
- a deployment that names a function for its hash that is not known;
- a deployment that the catalogue means nothing by, since two services of it answer one operation,
  or since the unit under a name has the record that is pinned and no meaning;
- a verifier that is no program of the model: unchecked, at another number of naturals than it
  takes, of other types, or one that draws a coin in public;
- a verifier of which a run stops;
- a prover that asks what nothing answers, that may say something to a verifier or draw its coin, or
  that takes a witness of another type;
- a primitive type of the witness that the statement takes for another than the model does, by
  itself or in a handle;
- a relation that every claim has a witness in, or none, and a bound that is not below one where
  nothing is asked.

The reading of the two published statements is the model's at every key, so they hold too where they
say it of every primitive type (`sound_throughout`, `complete_throughout`).

The bound of a published statement is one of the players that hash too: at one line it is read off
the statement (`bounded_once`).

**Two trivial programs.** A verifier that accepts everything (`accepting`) has everything that is
asked of an instance at the scheme's own deployment, and it is sound at no relation and no bound
(`accepting_refuted`). A prover that says nothing (`muted`) is a program of the scheme's model, and
the scheme's verifier is complete with it at no relation and no bound (`muted_refuted`).
-/

namespace QuodSchemesTests.RepeatedRound.Published

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Statement.Published
open QuodLibrary
open QuodLibrary.Transport (lineEntry)
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Published
open QuodSchemes.RepeatedRound.Protocol (challenge)

@[expose] public section

/-! ## At other counts of rounds and top values -/

/-- The instance at one round and challenges below three. -/
theorem digest_threes : (deployed 1 2).digest =
    0xe8a6481d62c020ad7cb01244d37a1e97876cd122d6780cb311ccfba5951315d6 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- The instance at one round and challenges below four. -/
theorem digest_fours : (deployed 1 3).digest =
    0x534450754cf646eace3c28cf5de28dd3b63dffa1fcea268ffee29ad0a041b230 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

/-- The instance at two rounds and challenges below four. -/
theorem digest_twice : (deployed 2 3).digest =
    0x567c8e7b7495bc54b2626db395bdbe81966c9862d128c56c8445beeeab052774 := by
  rw [Quod.Datum.Instance.digest, Quod.Datum.Instance.record, deployed, verifier_number]
  decide +kernel

theorem sound_threes : Sound QuodLibrary.catalogue
    0xe8a6481d62c020ad7cb01244d37a1e97876cd122d6780cb311ccfba5951315d6
    plainCarriers .bool (.bounded 3) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 1) * (17 / 16 * (1 / 3)) :=
  ⟨deployed 1 2, digest_threes, by simpa using sound 1 (top := 2) (by decide) (by decide)⟩

theorem sound_fours : Sound QuodLibrary.catalogue
    0x534450754cf646eace3c28cf5de28dd3b63dffa1fcea268ffee29ad0a041b230
    plainCarriers .bool (.bounded 4) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 1) * (17 / 16 * (1 / 4)) :=
  ⟨deployed 1 3, digest_fours, by simpa using sound 1 (top := 3) (by decide) (by decide)⟩

theorem sound_twice : Sound QuodLibrary.catalogue
    0x567c8e7b7495bc54b2626db395bdbe81966c9862d128c56c8445beeeab052774
    plainCarriers .bool (.bounded 4) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + 2) * (17 / 16 * (1 / 4)) :=
  ⟨deployed 2 3, digest_twice, sound 2 (top := 3) (by decide) (by decide)⟩

theorem complete_threes : Complete QuodLibrary.catalogue
    0xe8a6481d62c020ad7cb01244d37a1e97876cd122d6780cb311ccfba5951315d6
    0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
    plainCarriers .bool (.bounded 3) (fun claim _ => claim = true) fun _ => 0 :=
  ⟨deployed 1 2, proverCode, digest_threes, prover_number, complete 1 (top := 2) (by decide)⟩

theorem complete_fours : Complete QuodLibrary.catalogue
    0x534450754cf646eace3c28cf5de28dd3b63dffa1fcea268ffee29ad0a041b230
    0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
    plainCarriers .bool (.bounded 4) (fun claim _ => claim = true) fun _ => 0 :=
  ⟨deployed 1 3, proverCode, digest_fours, prover_number, complete 1 (top := 3) (by decide)⟩

theorem complete_twice : Complete QuodLibrary.catalogue
    0x567c8e7b7495bc54b2626db395bdbe81966c9862d128c56c8445beeeab052774
    0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
    plainCarriers .bool (.bounded 4) (fun claim _ => claim = true) fun _ => 0 :=
  ⟨deployed 2 3, proverCode, digest_twice, prover_number, complete 2 (top := 3) (by decide)⟩

-- The general theorems ask that a slot of one byte reduces to the size, which it does not to every
-- size. Nothing is said here of the instances at those sizes.
example : reduces 1 (254 + 1) = false := by decide

/-! ## What is not well formed -/

/-- Nothing is published of an instance: it is sound at no types, relation and bound, and complete
with no prover. -/
def Unpublished (whole : Quod.Datum.Instance) : Prop :=
  ∀ (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal),
    ¬ whole.Sound QuodLibrary.catalogue types claim witness relation bound ∧
      ∀ prover, ¬ whole.Complete QuodLibrary.catalogue prover types claim witness relation bound

theorem unpublished {whole : Quod.Datum.Instance}
    (refused : whole.wellFormed QuodLibrary.catalogue = false) : Unpublished whole :=
  fun _ _ _ _ _ => ⟨Instance.not_sound_of_refused refused,
    fun _ => Instance.not_complete_of_refused refused⟩

/-- The published instance with another deployment. -/
def under (deployment : ClosedDeployment) : Quod.Datum.Instance :=
  { deployed 2 255 with deployment := deployment }

/-- The published instance with another verifier. -/
def running (verifier : Resolved) : Quod.Datum.Instance :=
  { deployed 2 255 with verifier := verifier }

/-- The deployment that choices close to at the library's catalogue, at blocks of one coin. -/
def closing (choices : DeploymentChoices) : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records 1).getD deployment

/-- The scheme's two programs in the line at a purpose, a format and the bytes of a slot. -/
def lined (purpose : List UInt8) (format width : Nat) : Resolved :=
  let signature := Repeated.description.signature
  lineEntry purpose format width 1 hearer decision 2
    [signature.claim, signature.transcript, signature.output] []

-- The published instance is the scheme's two programs in the line at purpose 2, format 0 and slots
-- of one byte, and it is well formed.
example : running (lined [2] 0 1) = deployed 2 255 := rfl
example : (deployed 2 255).wellFormed QuodLibrary.catalogue = true := formed 2 255

-- Another pin: another digest of the declarations, and another of the meaning.
example : Unpublished (under { deployment with
    pins := deployment.pins.map fun pin => { pin with declarations := 0 } }) :=
  unpublished (by decide +kernel)
example : Unpublished (under { deployment with
    pins := deployment.pins.map fun pin => { pin with meaning := pin.meaning + 1 } }) :=
  unpublished (by decide +kernel)

/-- The deployment at another purpose, closed. -/
def elsewhere : ClosedDeployment := closing { Rounds.choices with carrier := .line [3] lineUse }

-- Another purpose in the deployment alone, and in the verifier alone. With both it is another
-- instance, well formed, with another digest.
example : elsewhere.closed QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under elsewhere) := unpublished (by decide +kernel)
example : Unpublished (running (lined [3] 0 1)) := unpublished (by decide +kernel)
example : ({ running (lined [3] 0 1) with deployment := elsewhere } :
    Quod.Datum.Instance).wellFormed QuodLibrary.catalogue = true := by decide +kernel
example : (under elsewhere).digest ≠ (deployed 2 255).digest := by
  rw [digest_bytes, Quod.Datum.Instance.digest, Quod.Datum.Instance.record, under, deployed,
    verifier_number]
  decide +kernel

/-- The deployment in another format. Closing takes no choices in it. -/
def reformatted : ClosedDeployment :=
  { deployment with choices := { Rounds.choices with format := 1 } }

-- Another format in the deployment alone, in the verifier alone, and in both.
example : Unpublished (under reformatted) := unpublished (by decide +kernel)
example : Unpublished (running (lined [2] 1 1)) := unpublished (by decide +kernel)
example : Unpublished { running (lined [2] 1 1) with deployment := reformatted } :=
  unpublished (by decide +kernel)

/-- The deployment at slots of two bytes, closed. -/
def widened : ClosedDeployment :=
  closing { Rounds.choices with carrier := .line purpose { lineUse with arguments := [2] } }

-- Another slot in the deployment alone, and in the verifier alone.
example : widened.closed QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under widened) := unpublished (by decide +kernel)
example : Unpublished (running (lined [2] 0 2)) := unpublished (by decide +kernel)

/-- The deployment closed at blocks of two coins. The verifier asks its hash for blocks of one. -/
def paired : ClosedDeployment :=
  (Rounds.choices.close QuodLibrary.catalogue.records 2).getD deployment

-- Another capacity in the deployment alone.
example : paired.closed QuodLibrary.catalogue.records = true ∧ paired.capacity = 2 := by
  decide +kernel
example : Unpublished (under paired) := unpublished (by decide +kernel)

/-- The deployment with another name for the hash of the line, closed. -/
def naming (function : Key) : ClosedDeployment :=
  closing { Rounds.choices with
    carrier := .line purpose { lineUse with implementations := [.named function] } }

-- Another name in the deployment alone: the name of the function without its last letter, the name
-- of another function of the same hash, and the empty name. Closing takes each.
example : naming key% "sha2-256.mgf1" = deployment := by decide +kernel
example : [key% "sha2-256.mgf", key% "sha2-256", .ofBytes .empty].all (fun name =>
    (naming name).closed QuodLibrary.catalogue.records && (naming name).choices != Rounds.choices) =
      true := by decide +kernel
example : Unpublished (under (naming key% "sha2-256.mgf")) := unpublished (by decide +kernel)
example : Unpublished (under (naming key% "sha2-256")) := unpublished (by decide +kernel)
example : Unpublished (under (naming (.ofBytes .empty))) := unpublished (by decide +kernel)

/-- The deployment at slots of 32 bytes and blocks of so many, closed. -/
def spread (capacity : Nat) : ClosedDeployment :=
  (({ Rounds.choices with carrier := .line purpose { lineUse with arguments := [32] } } :
    DeploymentChoices).close QuodLibrary.catalogue.records capacity).getD deployment

/-- The published instance at that deployment, with the scheme's two programs in its line. -/
def spreading (capacity : Nat) : Quod.Datum.Instance :=
  let signature := Repeated.description.signature
  { deployed 2 255 with
    deployment := spread capacity
    verifier := lineEntry purpose 0 32 capacity hearer decision 2
      [signature.claim, signature.transcript, signature.output] [] }

-- The function that the deployment names has 2 ^ 37 bytes at an input. An instance whose hash of a
-- line gives as many is well formed. One whose hash gives a slot more is not, and its deployment is
-- closed and carries its verifier.
example : (spreading (2 ^ 32)).wellFormed QuodLibrary.catalogue = true := by decide +kernel
example : (spread (2 ^ 32 + 1)).closed QuodLibrary.catalogue.records = true ∧
    QuodLibrary.catalogue.carries (spread (2 ^ 32 + 1)).choices (2 ^ 32 + 1)
      (spreading (2 ^ 32 + 1)).verifier = true := by decide +kernel
example : Unpublished (spreading (2 ^ 32 + 1)) := unpublished (by decide +kernel)

-- A transcript and a channel, each closed with no pin.
example : (closing { Rounds.choices with carrier := .transcript }).closed
    QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under (closing { Rounds.choices with carrier := .transcript })) :=
  unpublished (by decide +kernel)
example : Unpublished (under (closing { Rounds.choices with carrier := .channel })) :=
  unpublished (by decide +kernel)

-- Another language, and a verifier that is no line.
example : Unpublished { deployed 2 255 with language := languageVersion + 1 } :=
  unpublished (by decide +kernel)
example : Unpublished (running decision) := unpublished (by decide +kernel)

/-! ## A deployment that means nothing -/

/-- What the second unit declares: nothing. -/
def nothing : UnitData := ⟨⟨key% "doubling", 1⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩

/-- A unit that declares nothing and answers the hash of the line, beside the transport. -/
def doubling : CatalogueUnit where
  record := ⟨nothing.name, .protocol, [], [], [], [key% "queries"], fun _ _ _ => some nothing, 0⟩
  meaning := fun use _ => some {
    declarations := nothing
    functions := fun _ _ => ()
    services := (Transport.placed 1 1 use.key).services }
  lawful := by
    rintro _ _ _ ⟨⟩
    exact {
      declared := rfl
      counted := fun I _ served => by
        obtain ⟨_, rfl⟩ := Transport.services_of_placed I served
        rfl
      provided := fun _ _ _ _ inside => absurd inside List.not_mem_nil
      apart := fun I _ served _ inside => by
        obtain ⟨found, rfl⟩ := Transport.services_of_placed I served
        obtain rfl := List.mem_singleton.mp inside
        exact Transport.linePort_apart I found }

/-- The library's catalogue with that unit. -/
def doubled : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [doubling]

/-- The scheme's deployment with a use of that unit. -/
def twofold : DeploymentChoices :=
  { Rounds.choices with uses := [⟨key% "second", nothing.name, [], []⟩] }

/-- The published instance at that deployment. -/
def answeredTwice : Quod.Datum.Instance :=
  under ((twofold.close doubled.records 1).getD deployment)

-- It is well formed there, and the units make an assembly that is not valid: two services answer
-- one operation. So the deployment means nothing.
example : answeredTwice.wellFormed doubled = true := by decide +kernel
example : ((twofold.all.mapM (doubled.place 1)).bind fun placed =>
    (PlacedUnit.assembly? twofold.kinds placed).map (·.valid)) = some false := by decide +kernel
theorem doubled_means_nothing : (doubled.assembly answeredTwice.deployment.choices
    answeredTwice.deployment.capacity).isSome = false := by decide +kernel
-- The choices close, and the scheme has no instance at them.
example : (twofold.close doubled.records 1).isSome = true ∧
    ((scheme 1 3).deployed doubled QuodLibrary.provers twofold).isSome = false := by decide +kernel

example (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ answeredTwice.Sound doubled types claim witness relation bound ∧
      ∀ prover, ¬ answeredTwice.Complete doubled prover types claim witness relation bound := by
  have never {v : Vocabulary} {a : Assembly v} (runs : answeredTwice.RunsAt doubled claim a) :
      False := by
    have means := doubled_means_nothing
    rw [runs.meant] at means
    cases means
  exact ⟨fun ⟨_, _, _, _, runs, _⟩ => never runs, fun _ ⟨_, _, _, _, runs, _⟩ => never runs⟩

/-! ## A catalogue that has the record and another meaning -/

/-- A unit with the record of another, that means nothing. -/
def mute (unit : CatalogueUnit) : CatalogueUnit where
  record := unit.record
  meaning := fun _ _ => none
  lawful := fun _ _ _ means => nomatch means

-- What a statement is of is the unit, and not its record alone. The scheme's deployment names one
-- unit, the transport. A catalogue with this one behind two that mean nothing, and before another
-- of its name, has the statement.
example : (deployed 2 255).Sound
    [mute QuodLibrary.HashTree.unit, mute QuodLibrary.Arithmetic.unit, Transport.unit,
      mute Transport.unit] plainCarriers .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) :=
  (sound 2 (top := 255) (by decide) (by decide)).at_units fun use inside => by
    obtain rfl := List.mem_singleton.mp (show use ∈ [_] from inside)
    rfl
-- With the record of the transport and no meaning the deployment closes as before, and nothing is
-- said of the instance.
example : (deployed 2 255).deployment.closed (Catalogue.records [mute Transport.unit]) = true := by
  decide +kernel
example (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ (deployed 2 255).Sound [mute Transport.unit] types claim witness relation bound := by
  rintro ⟨-, -, _, _, runs, -⟩
  have none : Catalogue.assembly [mute Transport.unit] (deployed 2 255).deployment.choices
      (deployed 2 255).deployment.capacity = none := rfl
  exact nomatch none.symm.trans runs.meant

/-! ## A verifier that is no program of the model -/

/-- Code of the two naturals, with no family, slot or package. -/
def plain (parameters : List Ty) (result : Ty) (interface : List OperationKey)
    (statements : List Statement) : Resolved :=
  .mk {
    vocabulary := ⟨[], [], [], []⟩
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨2, parameters, result, ⟨interface, []⟩⟩
    body := .mk statements 0 } 0 [] [] [] []

/-- A hearer that hears nothing. -/
def silent : Resolved := plain [.bool] Core.unit [] [.compute Core.unit (.tuple [])]

/-- The scheme's line around a hearer that hears nothing and a decision with a result and these
statements, which asks the given operations. -/
def deciding (result : Ty) (queries : List OperationKey) (statements : List Statement) : Resolved :=
  lineEntry purpose 0 1 1 silent (plain [.bool, Core.unit] result queries statements) 2
    [.bool, Core.unit, result] []

/-- What gives the empty tuple. -/
def accept : List Statement := [.compute Core.unit (.tuple [])]

/-- A verifier that takes a claim of a type, at the scheme's deployment, and is no program of the
scheme's model. -/
def NoProgram (naturals : List Nat) (verifier : Resolved) (claim : GroundTy) : Prop :=
  ¬ deployedAssembly.model.IsProgram verifier naturals [.bytes, claim, .bytes] (.tuple [])

/-- Nothing is published of an instance at the scheme's deployment, at claims of a type, whose
verifier is no program of the scheme's model from them. -/
theorem unrun {whole : Quod.Datum.Instance} (same : whole.deployment = deployment)
    {claim : GroundTy} (none : NoProgram whole.naturals whole.verifier claim) (types : Carriers)
    (witness : GroundTy) (relation : Relates types claim witness) (bound : Budget → ENNReal) :
    ¬ whole.Sound QuodLibrary.catalogue types claim witness relation bound ∧
      ∀ prover, ¬ whole.Complete QuodLibrary.catalogue prover types claim witness relation bound :=
  ⟨fun holds => none (holds.at_meant (by rw [same]; exact meant)).1.verifies,
    fun _ holds => none (holds.at_meant (by rw [same]; exact meant)).1.verifies⟩

/-- A verifier that the model does not run is no program of it. -/
theorem noProgram {naturals : List Nat} {verifier : Resolved} {claim : GroundTy}
    (stands : deployedAssembly.model.runsCode false naturals verifier = false) :
    NoProgram naturals verifier claim :=
  fun program => Bool.false_ne_true (stands.symm.trans program.1)

/-- Whether a verifier at the scheme's deployment is well formed and has the types of a verifier of
a Boolean claim, at naturals. -/
def shaped (naturals : List Nat) (verifier : Resolved) : Bool :=
  ({ running verifier with naturals := naturals } : Quod.Datum.Instance).wellFormed
      QuodLibrary.catalogue &&
    decide (parametersAt verifier naturals = [.bytes, .bool, .bytes]) &&
    decide (verifier.signature.result.eval naturals [] [] = .tuple [])

-- One natural in place of two.
example : shaped [2] verifierCode = true := by decide +kernel
example : NoProgram [2] verifierCode .bool := noProgram (by decide +kernel)

/-- A verifier that gives a Boolean the type of the empty tuple. -/
def unchecked : Resolved := deciding Core.unit [] [.compute Core.unit (.boolean true)]

example : shaped [2, 255] unchecked = true ∧ unchecked.checked vocabulary = false := by
  decide +kernel
example : NoProgram [2, 255] unchecked .bool := noProgram (by decide +kernel)

-- The scheme's verifier at claims of another type.
example : NoProgram [2, 255] verifierCode .nat := fun program => nomatch program.2.2.1

/-- A verifier whose value is a Boolean: false would count as an acceptance. -/
def answering : Resolved := deciding .bool []
  [.compute .bool (.function Core.dataEq.key ⟨[], [.bool]⟩ [1, 1])]

example : deployedAssembly.model.runsCode false [2, 255] answering = true ∧
    parametersAt answering [2, 255] = [.bytes, .bool, .bytes] := by decide +kernel
example : NoProgram [2, 255] answering .bool := fun program => nomatch program.2.2.2

/-- The line around a decision that draws a coin in public. It is no checked code: the line leaves
no operation of an interaction to its two programs. -/
def tossing : Resolved := deciding Core.unit [Core.coin.key]
  (.op .bool Core.coin.key ⟨[], [.bool]⟩ [] :: accept)

example : shaped [2, 255] tossing = true ∧ tossing.checked vocabulary = false := by decide +kernel
example : NoProgram [2, 255] tossing .bool := noProgram (by decide +kernel)

/-! ## A verifier that stops -/

/-- The carriers of the scheme's model. -/
abbrev carrier : Carriers := deployedAssembly.model.interpretation.carrier

/-- The scheme's line around a decision that stops. -/
def stopping : Resolved := deciding Core.unit [] (.exit .stop :: accept)

/-- Of the false claim and no proof it gives a stop. -/
theorem stopping_stops : deployedAssembly.model.runs stopping [2, 255]
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, false, ByteArray.empty, ())) =
      pure (.error .stop) := by
  rw [Model.runs, show meaning deployedAssembly.model.interpretation stopping [2, 255]
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, false, ByteArray.empty, ())) =
      exit .stop from eq_exit_of_exitAt (by kernel_rfl)]
  exact Execution.run_exit _ _

-- It is well formed, and a program of the model.
example : (running stopping).wellFormed QuodLibrary.catalogue = true := by decide +kernel
example : deployedAssembly.model.IsProgram stopping [2, 255] [.bytes, .bool, .bytes] (.tuple []) :=
  ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- **Nothing is published of a verifier that stops**, as it is not total: it is sound at no types,
relation and bound, and complete with no prover. The game of soundness does not refuse it: a run
that stops counts for no one. -/
theorem stopping_refused (types : Carriers) (witness : GroundTy)
    (relation : Relates types .bool witness) (bound : Budget → ENNReal) :
    ¬ (running stopping).Sound QuodLibrary.catalogue types .bool witness relation bound ∧
      ∀ prover, ¬ (running stopping).Complete QuodLibrary.catalogue prover types .bool witness
        relation bound := by
  have never (runs : (running stopping).RunsAt QuodLibrary.catalogue .bool deployedAssembly) :
      False := by
    refine runs.total (ByteArray.empty, false, ByteArray.empty, ())
      deployedAssembly.model.world.initial
      (.error .stop, deployedAssembly.model.world.initial) ?_ rfl
    change _ ∈ support ((deployedAssembly.model.runs stopping [2, 255] _).run _)
    rw [stopping_stops]
    exact mem_support_pure_iff _ _ |>.mpr rfl
  exact ⟨fun holds => never (holds.at_meant meant).1, fun _ holds => never (holds.at_meant meant).1⟩

/-! ## Primitive types, relations and bounds -/

-- Neither the claim nor the witness names a primitive type, so the statements are the same at every
-- reading of these types.
example (others : Carriers) : (deployed 2 255).Sound QuodLibrary.catalogue others .bool
    (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) :=
  (sound 2 (top := 255) (by decide) (by decide)).at_types trivial trivial
example (others : Carriers) : (deployed 2 255).Complete QuodLibrary.catalogue proverCode others
    .bool (.bounded 256) (fun claim _ => claim = true) fun _ => 0 :=
  (complete 2 (top := 255) (by decide)).at_types trivial trivial

/-- **The published soundness says it of every primitive type too**: its reading gives each the type
that the model gives it, by definition. -/
theorem sound_throughout : SoundThroughout QuodLibrary.catalogue (deployed 2 255) plainCarriers
    .bool (.bounded 256) (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) :=
  (soundThroughout_iff meant).mpr ⟨sound 2 (top := 255) (by decide) (by decide), rfl⟩

/-- **And so does the published completeness.** -/
theorem complete_throughout : CompleteThroughout QuodLibrary.catalogue (deployed 2 255) proverCode
    plainCarriers .bool (.bounded 256) (fun claim _ => claim = true) fun _ => 0 :=
  (completeThroughout_iff meant).mpr ⟨complete 2 (top := 255) (by decide), rfl⟩

/-- The scheme's relation holds of a true claim and a witness of any type, so the instance is sound
at every type of witnesses that has a value. To the library's catalogue a primitive type is the type
of one value here. -/
theorem matched {witness : GroundTy} (some : El carrier witness) :
    (deployed 2 255).Sound QuodLibrary.catalogue plainCarriers .bool witness
    (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) := by
  have holds := sound 2 (top := 255) (by decide) (by decide)
  obtain ⟨runs, code, computed, bounded⟩ := holds.at_meant meant
  have holding (type : GroundTy) (stated : Bool) (known : El carrier type) :
      inRelation deployedAssembly.model.interpretation (scheme 2 255).relation [2, 255] .bool type
        stated known ↔ stated = true := by
    have value := relation_meaning (I := deployedAssembly.model.interpretation) 2 255 stated
      (encode _ type known)
    refine ⟨fun same => ?_, fun same => value.trans (congrArg pure (congrArg Val.bool same))⟩
    have both := value.symm.trans same
    rw [OracleComp.pure_inj] at both
    injection both
  refine ⟨⟨false, fun _ => Bool.false_ne_true⟩, holds.below, _, _, runs, (scheme 2 255).relation,
    ⟨.refl _ _, .refl _ _, holding witness⟩, ?_⟩
  have one (stated : Bool) :
      (∃ known : El carrier witness, inRelation deployedAssembly.model.interpretation
        (scheme 2 255).relation [2, 255] .bool witness stated known) ↔
      ∃ known : El carrier (.bounded 256), inRelation deployedAssembly.model.interpretation code
        [2, 255] .bool (.bounded 256) stated known :=
    ⟨fun ⟨known, held⟩ => ⟨(0 : Fin 256),
        (computed.iff _ _).mpr ((holding witness _ known).mp held)⟩,
      fun ⟨known, held⟩ => ⟨some, (holding witness _ some).mpr ((computed.iff _ _).mp held)⟩⟩
  have games : deployedAssembly.model.sound (deployed 2 255).verifier (scheme 2 255).relation
      (deployed 2 255).naturals .bool .bytes witness =
        deployedAssembly.model.sound (deployed 2 255).verifier code (deployed 2 255).naturals .bool
          .bytes (.bounded 256) := by
    unfold Model.sound
    refine congrArg _ (funext fun given => congrArg _ (funext fun outcome => ?_))
    exact congrArg (fun held => pure (accepts outcome && held))
      (decide_eq_decide.mpr (not_congr (one given.2.1)))
  exact games ▸ bounded

/-- **A statement that takes a primitive type which the witness names for another than the model
does** does not hold, at any claim, any relation and any bound, nor does one of completeness, with
any prover. -/
theorem unmatched {types : Carriers} {claim witness : GroundTy}
    (other : ¬ AgreeOn types plainCarriers witness) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ (deployed 2 255).Sound QuodLibrary.catalogue types claim witness relation bound ∧
      ∀ prover, ¬ (deployed 2 255).Complete QuodLibrary.catalogue prover types claim witness
        relation bound := by
  refine ⟨fun holds => ?_, fun prover holds => ?_⟩
  · obtain ⟨-, _, ⟨-, same, -⟩, -⟩ := holds.at_meant meant
    exact other same
  · obtain ⟨-, -, _, ⟨-, same, -⟩, -⟩ := holds.at_meant meant
    exact other same

/-- A reading of the primitive types that takes one of them for the truth values, and is that of the
model at every other. -/
def onlyAt (key : Key) : Carriers := fun other => if other = key then Bool else Unit

/-- The truth values are not the type of one value. -/
theorem apart : Bool ≠ Unit := fun same => Bool.false_ne_true
  ((same ▸ (inferInstance : Subsingleton Unit) : Subsingleton Bool).elim false true)

/-- A handle of four things of a primitive type. Its values are names, and none is of that type. -/
abbrev handed : GroundTy := .handle key% "vector" [4] [.primitive key% "field"]

-- A primitive type that the witness is of, and one that the witness is a handle of.
example (bound : Budget → ENNReal) : ¬ (deployed 2 255).Sound QuodLibrary.catalogue
    (onlyAt key% "field") .bool (.primitive key% "field") (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := .primitive key% "field") apart _ _).1
example (bound : Budget → ENNReal) : ¬ (deployed 2 255).Sound QuodLibrary.catalogue
    (onlyAt key% "field") .bool handed (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := handed) (fun same => apart same.1) _ _).1
-- The same of completeness, with the scheme's own prover.
example (bound : Budget → ENNReal) : ¬ (deployed 2 255).Complete QuodLibrary.catalogue proverCode
    (onlyAt key% "field") .bool (.primitive key% "field") (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := .primitive key% "field") apart _ _).2 _
-- The two statements of soundness at a reading that is another at a type that neither names.
example : (deployed 2 255).Sound QuodLibrary.catalogue (onlyAt key% "digest") .bool
    (.primitive key% "field") (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) :=
  (matched (witness := .primitive key% "field") ()).at_types trivial rfl
example : (deployed 2 255).Sound QuodLibrary.catalogue (onlyAt key% "digest") .bool handed
    (fun claim _ => claim = true)
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) :=
  (matched (witness := handed) ⟨0⟩).at_types trivial ⟨rfl, trivial⟩

-- At that reading the published statement holds, as at every other. It does not where it says of
-- every primitive type that the model takes it for the same.
example (bound : Budget → ENNReal) : ¬ SoundThroughout QuodLibrary.catalogue (deployed 2 255)
    (onlyAt key% "digest") .bool (.bounded 256) (fun claim _ => claim = true) bound := fun holds =>
  have same : onlyAt key% "digest" = carrier := ((soundThroughout_iff meant).mp holds).2
  apart (congrFun same key% "digest")
example (bound : Budget → ENNReal) : ¬ CompleteThroughout QuodLibrary.catalogue (deployed 2 255)
    proverCode (onlyAt key% "digest") .bool (.bounded 256) (fun claim _ => claim = true) bound :=
  fun holds =>
    have same : onlyAt key% "digest" = carrier := ((completeThroughout_iff meant).mp holds).2
    apart (congrFun same key% "digest")

/-- A relation that speaks by itself of a primitive type which neither the claim nor the witness
names: the claim is true, and that type has two values. -/
def speaking (types : Carriers) : Relates types .bool (.bounded 256) := fun claim _ =>
  claim = true ∧ ∃ one other : El types (.primitive key% "digest"), one ≠ other

/-- **It speaks of what the statement gives that type, and not of the model's.** With the truth
values for it the statement holds, and to the model it has one value. -/
theorem speaks : (deployed 2 255).Sound QuodLibrary.catalogue (onlyAt key% "digest") .bool
    (.bounded 256) (speaking (onlyAt key% "digest"))
    fun budget => (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (256 : Nat))) := by
  have holds := (sound 2 (top := 255) (by decide) (by decide)).at_types
    (others := onlyAt key% "digest") trivial trivial
  have two : ∃ one other : El (onlyAt key% "digest") (.primitive key% "digest"), one ≠ other :=
    ⟨(true : Bool), (false : Bool), Bool.false_ne_true.symm⟩
  have same : (fun (claim : Bool) (_ : Fin 256) => claim = true) =
      speaking (onlyAt key% "digest") :=
    funext fun _ => funext fun _ => propext ⟨fun held => ⟨held, two⟩, And.left⟩
  exact same ▸ holds
example (claim : Bool) (known : Fin 256) : ¬ speaking plainCarriers claim known :=
  fun ⟨_, _, _, other⟩ => other (Subsingleton.elim (α := Unit) _ _)

-- Where every claim has a witness no claim is false, and where none has one no claim is proved.
example (bound : Budget → ENNReal) : ¬ (deployed 2 255).Sound QuodLibrary.catalogue plainCarriers
    .bool (.bounded 256) (fun _ _ => True) bound :=
  fun holds => holds.unrelated.elim fun _ none => none (0 : Fin 256) trivial
example (bound : Budget → ENNReal) : ¬ (deployed 2 255).Complete QuodLibrary.catalogue proverCode
    plainCarriers .bool (.bounded 256) (fun _ _ => False) bound :=
  fun holds => holds.related.elim fun _ some => some.elim fun _ => id

-- A bound of one says nothing, and is no bound of a statement.
example : ¬ (deployed 2 255).Sound QuodLibrary.catalogue plainCarriers .bool (.bounded 256)
    (fun claim _ => claim = true) fun _ => 1 := fun holds => lt_irrefl _ holds.below
example : ¬ (deployed 2 255).Complete QuodLibrary.catalogue proverCode plainCarriers .bool
    (.bounded 256) (fun claim _ => claim = true) fun _ => 1 := fun holds => lt_irrefl _ holds.below

/-- **The bound is one of the players that hash too**: a player of at most one line makes the
verifier accept the false claim with a chance of at most three guesses of a challenge, its own and
those of the two rounds. -/
theorem bounded_once : ∃ code, Computes deployedAssembly.model.interpretation code [2, 255]
      (types := plainCarriers) (claim := .bool) (witness := .bounded 256)
      (fun claim _ => claim = true) ∧
    ∀ player, (deployedAssembly.model.sound verifierCode code [2, 255] .bool .bytes
        (.bounded 256)).within (fun _ => 1) player →
      (deployedAssembly.model.sound verifierCode code [2, 255] .bool .bytes
        (.bounded 256)).advantage player ≤ (1 + 2) * (17 / 16 * (1 / 256)) := by
  obtain ⟨-, code, computed, bounded⟩ :=
    (sound 2 (top := 255) (by decide) (by decide)).at_meant meant
  refine ⟨code, computed, fun player within => (bounded (fun _ => 1) player within).trans_eq ?_⟩
  norm_num

/-! ## A verifier that accepts everything -/

/-- The scheme's line around a hearer that hears nothing and a decision that accepts. -/
def accepting : Resolved := deciding Core.unit [] accept

/-- Everything that is asked of an instance holds of it, at the scheme's own deployment, naturals
and type of a claim, so the game alone refuses it. -/
theorem accepting_runsAt :
    (running accepting).RunsAt QuodLibrary.catalogue .bool deployedAssembly where
  formed := by decide +kernel
  meant := meant
  verifies := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩
  total := deployedAssembly.model.total_of_stopFree accepting [2, 255] .bool .bytes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel)

/-- It accepts no bytes for every claim. -/
theorem accepting_accepts (stated : Bool) : deployedAssembly.model.runs accepting [2, 255]
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, stated, ByteArray.empty, ())) =
      pure (.ok (.tuple [])) := by
  rw [Model.runs, show meaning deployedAssembly.model.interpretation accepting [2, 255]
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, stated, ByteArray.empty, ())) =
      pure (.tuple []) by cases stated <;> kernel_rfl]
  rfl

/-- **A verifier that accepts everything is sound at no types, relation and bound.** -/
theorem accepting_refuted (types : Carriers) (witness : GroundTy)
    (relation : Relates types .bool witness) (bound : Budget → ENNReal) :
    ¬ (running accepting).Sound QuodLibrary.catalogue types .bool witness relation bound :=
  Instance.not_sound_of_accepts meant fun stated => ⟨ByteArray.empty, ByteArray.empty,
    fun ended member => by
      change _ ∈ support ((deployedAssembly.model.runs accepting [2, 255] _).run _) at member
      erw [accepting_accepts stated] at member
      rw [show ended = (.ok (.tuple []), deployedAssembly.model.world.initial) from
        (mem_support_pure_iff _ _).mp member]
      rfl⟩

/-- The same at its digest: whoever proves a published statement there has a collision. -/
theorem accepting_published {types : Carriers} {witness : GroundTy}
    {relation : Relates types .bool witness} {bound : Budget → ENNReal}
    (holds : Sound QuodLibrary.catalogue (running accepting).digest types .bool witness relation
      bound) :
    ∃ other : Quod.Datum.Instance, CollisionIn other.inputs (running accepting).inputs :=
  holds.holds_or_collides.resolve_left (accepting_refuted _ _ _ _)

/-! ## What the scheme's goals are carried to

The scheme's goals say something of an instance that publishes the scheme (`publishes`): of the
generated verifier, at the scheme's naturals, and of the relation that the scheme's code
computes. -/

/-- The scheme at two rounds and challenges of a whole byte is not published by an instance, at a
relation. -/
def Apart (whole : Quod.Datum.Instance) (relation : Relates plainCarriers .bool (.bounded 256)) :
    Prop :=
  ¬ Publishes assembly (scheme 2 255) QuodLibrary.catalogue whole relation

-- The verifier that accepts everything, of which everything holds that is asked of an instance.
example (relation : Relates plainCarriers .bool (.bounded 256)) :
    Apart (running accepting) relation := fun tied =>
  absurd (Option.some.inj ((programs 2 255 read).generated.symm.trans tied.verifier.generated))
    (by decide +kernel : verifierCode ≠ accepting)
-- The generated verifier at another count of rounds.
example (relation : Relates plainCarriers .bool (.bounded 256)) :
    Apart (deployed 1 255) relation := fun tied => absurd tied.naturals (by decide)
-- The relation in which every claim has a witness.
example : Apart (deployed 2 255) fun _ _ => True := fun tied =>
  have same := (tied.computes.2.2 false (0 : Fin 256)).symm.trans
    ((computes 2 255).2.2 false (0 : Fin 256))
  Bool.false_ne_true (same.mp trivial)

/-! ## A prover that says nothing -/

/-- A prover whose proof has no bytes. -/
def muted : Resolved :=
  plain [.bytes, .bool, challenge 1] .bytes [] [.compute .bytes (.bytes ByteArray.empty)]

/-- It is a program of the scheme's model, with the types of the scheme's prover. -/
theorem muted_proves : deployedAssembly.model.IsProgram muted [2, 255] [.bytes, .bool, .bounded 256]
    .bytes := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- The honest run ends in a rejection, at every claim and every witness: the verifier finds no
value of the first round. -/
theorem muted_rejected (stated : Bool) (known : Fin 256) :
    deployedAssembly.model.honest verifierCode muted [2, 255] .bytes
      [encode carrier .bytes ByteArray.empty, encode carrier .bool stated]
      (encode carrier (.bounded 256) known) = pure false := by
  have said : deployedAssembly.model.runsAt muted [2, 255]
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier (.bounded 256) known]) .bytes = pure (.ok ByteArray.empty) := by
    rw [Model.runsAt, Model.runs, show meaning deployedAssembly.model.interpretation muted [2, 255]
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier (.bounded 256) known]) = pure (.bytes ByteArray.empty) from by kernel_rfl]
    rfl
  have refused : deployedAssembly.model.runs verifierCode [2, 255]
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier .bytes ByteArray.empty]) = pure (.error .reject) := by
    rw [Model.runs, show meaning deployedAssembly.model.interpretation verifierCode [2, 255]
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier .bytes ByteArray.empty]) = exit .reject from
          eq_exit_of_exitAt (by cases stated <;> kernel_rfl)]
    exact Execution.run_exit _ _
  rw [Model.honest, said, pure_bind]
  simp only [refused, map_pure]
  rfl

/-- **With a prover that says nothing the scheme's verifier is complete at no types, relation and
bound.** -/
theorem muted_refuted (types : Carriers) (relation : Relates types .bool (.bounded 256))
    (bound : Budget → ENNReal) : ¬ (deployed 2 255).Complete QuodLibrary.catalogue muted types
      .bool (.bounded 256) relation bound :=
  Instance.not_complete_of_refuses meant fun stated known => ⟨ByteArray.empty,
    fun ended member => by
      change _ ∈
        support ((deployedAssembly.model.honest verifierCode muted [2, 255] .bytes _ _).run _)
          at member
      erw [muted_rejected stated known] at member
      rw [show ended = (false, deployedAssembly.model.world.initial) from
        (mem_support_pure_iff _ _).mp member]⟩

/-- The same at the digests: whoever proves a published statement of this prover has a collision,
among the sequences of bytes of the instance or among those of the prover. -/
theorem muted_published {types : Carriers} {relation : Relates types .bool (.bounded 256)}
    {bound : Budget → ENNReal} (holds : Complete QuodLibrary.catalogue (deployed 2 255).digest
      muted.number types .bool (.bounded 256) relation bound) :
    (∃ other : Quod.Datum.Instance, CollisionIn other.inputs (deployed 2 255).inputs) ∨
      ∃ other : Resolved, CollisionIn other.inputs muted.inputs :=
  holds.holds_or_collides.resolve_left (muted_refuted _ _ _)

/-- A prover that may ask for a message, which no service of the model gives. -/
def asking : Resolved := plain [.bytes, .bool, challenge 1] .bytes [Core.receive.key]
  [.compute .bytes (.bytes ByteArray.empty)]

theorem asking_unanswered : deployedAssembly.model.runsCode false [2, 255] asking = false := by
  decide +kernel

example : asking.checked vocabulary = true := by decide +kernel
example (types : Carriers) (relation : Relates types .bool (.bounded 256))
    (bound : Budget → ENNReal) : ¬ (deployed 2 255).Complete QuodLibrary.catalogue asking types
      .bool (.bounded 256) relation bound :=
  fun holds => Bool.false_ne_true (asking_unanswered.symm.trans (holds.at_meant meant).2.1.1)

/-- A prover that may draw the coin of a verifier. -/
def drawing : Resolved := plain [.bytes, .bool, challenge 1] .bytes [Core.coin.key]
  [.op .bool Core.coin.key ⟨[], [.bool]⟩ [], .compute .bytes (.bytes ByteArray.empty)]

/-- A prover that may say something to a verifier: its claim. -/
def saying : Resolved := plain [.bytes, .bool, challenge 1] .bytes [Core.send.key]
  [.op Core.unit Core.send.key ⟨[], [.bool]⟩ [1], .compute .bytes (.bytes ByteArray.empty)]

/-- Nothing is published of a prover that does not run alone. -/
theorem role_refused {prover : Resolved} (role : prover.alone = false) (types : Carriers)
    (relation : Relates types .bool (.bounded 256)) (bound : Budget → ENNReal) :
    ¬ (deployed 2 255).Complete QuodLibrary.catalogue prover types .bool (.bounded 256) relation
      bound :=
  fun holds => Bool.false_ne_true (role.symm.trans (holds.at_meant meant).2.1.2.1)

-- The model runs the two and answers what they ask, and neither runs alone.
example : deployedAssembly.model.runsCode false [2, 255] drawing = true ∧
    deployedAssembly.model.runsCode false [2, 255] saying = true := by decide +kernel
example : drawing.alone = false ∧ saying.alone = false := by decide +kernel

-- The scheme's own prover, where the statement gives a witness another type than it takes.
example (relation : Relates plainCarriers .bool .nat) (bound : Budget → ENNReal) :
    ¬ (deployed 2 255).Complete QuodLibrary.catalogue proverCode plainCarriers .bool .nat relation
      bound :=
  fun holds => nomatch (holds.at_meant meant).2.1.2.2.1

end

end QuodSchemesTests.RepeatedRound.Published
