module

public import QuodSchemesTests.OpenedEntry.Published
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.World.Worlds
import Demonstrandum.Semantics.Signature
import Demonstrandum.Statement.Published.Laws
import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.Provers

/-!
# Of which instances nothing is published

Of each thing that a statement asks of an instance there is here one that lacks it and has the
others. All but the last two are the published instance of the opened entry with one thing changed:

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
  itself or in a handle.

The bound of a published statement is one of the players that hash too: at one line it is read off
the statement (`bounded_once`).

**Two trivial programs.** A verifier that accepts everything (`accepting`) has everything that is
asked of an instance at the scheme's own deployment, and it is sound at no relation and no bound
(`accepting_refuted`). A prover that says nothing (`muted`) is a program of the scheme's model, and
the scheme's verifier is complete with it at no relation and no bound (`muted_refuted`).
-/

namespace QuodSchemesTests.OpenedEntry.Refused

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Statement.Published
open QuodLibrary.Transport (lineRoot verifierInHand)
open QuodSchemes.OpenedEntry QuodSchemes.OpenedEntry.Published
open QuodSchemesTests.OpenedEntry.Published (Zeros vectorOf bound means carrier)

@[expose] public section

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
  { deployed with deployment := deployment }

/-- The published instance with another verifier. -/
def running (verifier : Resolved) : Quod.Datum.Instance :=
  { deployed with verifier := verifier }

/-- The deployment that choices close to at the library's catalogue, at blocks of three coins. -/
def closing (choices : DeploymentChoices) : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records 3).getD deployment

/-- A hearer and a decision in the scheme's verifier in hand, at a purpose, a format and the bytes
of a slot. -/
def inHand (purpose : List UInt8) (format width : Nat) (hearer decision : Resolved)
    (types : List Ty) : Resolved :=
  verifierInHand vocabulary uses (lineRoot purpose) format width 3 hearer decision setupsReader 0
    types

/-- The scheme's two programs there. -/
def lined (purpose : List UInt8) (format width : Nat) : Resolved :=
  inHand purpose format width hearer decision [.bool, transcript, Core.unit]

-- The published instance is the scheme's two programs in the line at purpose 3, format 0 and slots
-- of 32 bytes, and it is well formed.
example : running (lined [3] 0 32) = deployed := by
  unfold running lined inHand deployed verifierCode
  rfl
example : deployed.wellFormed QuodLibrary.catalogue = true := by decide +kernel

-- Another pin: another digest of the declarations, and another of the meaning.
example : Unpublished (under { deployment with
    pins := deployment.pins.map fun pin => { pin with declarations := 0 } }) :=
  unpublished (by decide +kernel)
example : Unpublished (under { deployment with
    pins := deployment.pins.map fun pin => { pin with meaning := pin.meaning + 1 } }) :=
  unpublished (by decide +kernel)

/-- The deployment at another purpose, closed. -/
def elsewhere : ClosedDeployment := closing { choices with carrier := .line [4] lineUse }

-- Another purpose in the deployment alone, and in the verifier alone. With both it is another
-- instance, well formed, with another digest.
example : elsewhere.closed QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under elsewhere) := unpublished (by decide +kernel)
example : Unpublished (running (lined [4] 0 32)) := unpublished (by decide +kernel)
example : ({ running (lined [4] 0 32) with deployment := elsewhere } :
    Quod.Datum.Instance).wellFormed QuodLibrary.catalogue = true := by decide +kernel
example : (under elsewhere).digest ≠ deployed.digest := by
  rw [digest_opening, Quod.Datum.Instance.digest, Quod.Datum.Instance.record, under, deployed,
    verifier_number]
  decide +kernel

/-- The deployment in another format. Closing takes no choices in it. -/
def reformatted : ClosedDeployment :=
  { deployment with choices := { choices with format := 1 } }

-- Another format in the deployment alone, in the verifier alone, and in both.
example : Unpublished (under reformatted) := unpublished (by decide +kernel)
example : Unpublished (running (lined [3] 1 32)) := unpublished (by decide +kernel)
example : Unpublished { running (lined [3] 1 32) with deployment := reformatted } :=
  unpublished (by decide +kernel)

/-- The deployment at slots of 33 bytes, closed. -/
def widened : ClosedDeployment :=
  closing { choices with carrier := .line purpose { lineUse with arguments := [33] } }

-- Another slot in the deployment alone, and in the verifier alone.
example : widened.closed QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under widened) := unpublished (by decide +kernel)
example : Unpublished (running (lined [3] 0 33)) := unpublished (by decide +kernel)

/-- The deployment closed at blocks of four coins. The verifier asks its hash for blocks of
three. -/
def wider : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records 4).getD deployment

-- Another capacity in the deployment alone.
example : wider.closed QuodLibrary.catalogue.records = true ∧ wider.capacity = 4 := by
  decide +kernel
example : Unpublished (under wider) := unpublished (by decide +kernel)

/-- The deployment with another name for the hash of the line, closed. -/
def naming (function : Key) : ClosedDeployment :=
  closing { choices with
    carrier := .line purpose { lineUse with implementations := [.named function] } }

-- Another name in the deployment alone: the name of the function without its last letter, the name
-- of another function of the same hash, and the empty name. Closing takes each.
example : naming key% "sha2-256.mgf1" = deployment := by decide +kernel
example : [key% "sha2-256.mgf", key% "sha2-256", .ofBytes .empty].all (fun name =>
    (naming name).closed QuodLibrary.catalogue.records && (naming name).choices != choices) =
      true := by decide +kernel
example : Unpublished (under (naming key% "sha2-256.mgf")) := unpublished (by decide +kernel)
example : Unpublished (under (naming key% "sha2-256")) := unpublished (by decide +kernel)
example : Unpublished (under (naming (.ofBytes .empty))) := unpublished (by decide +kernel)

/-- The deployment at blocks of so many coins, closed. -/
def spread (capacity : Nat) : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records capacity).getD deployment

/-- The published instance at that deployment, with what this makes of the scheme's two programs. -/
def spreading (capacity : Nat) : Quod.Datum.Instance :=
  { deployed with
    deployment := spread capacity
    verifier := ((QuodLibrary.catalogue.inside choices 3 verifierCode).bind
      (QuodLibrary.catalogue.verifier choices capacity)).getD verifierCode }

-- The function that the deployment names has 2 ^ 37 bytes at an input. An instance whose hash of a
-- line gives as many is well formed. One whose hash gives a slot more is not, and its deployment is
-- closed and carries its verifier.
example : (spreading (2 ^ 32)).wellFormed QuodLibrary.catalogue = true := by decide +kernel
example : (spread (2 ^ 32 + 1)).closed QuodLibrary.catalogue.records = true ∧
    QuodLibrary.catalogue.carries (spread (2 ^ 32 + 1)).choices (2 ^ 32 + 1)
      (spreading (2 ^ 32 + 1)).verifier = true := by decide +kernel
example : Unpublished (spreading (2 ^ 32 + 1)) := unpublished (by decide +kernel)

-- A transcript and a channel, each closed.
example : (closing { choices with carrier := .transcript }).closed
    QuodLibrary.catalogue.records = true := by decide +kernel
example : Unpublished (under (closing { choices with carrier := .transcript })) :=
  unpublished (by decide +kernel)
example : Unpublished (under (closing { choices with carrier := .channel })) :=
  unpublished (by decide +kernel)

-- Another language, and a verifier that is no line.
example : Unpublished { deployed with language := languageVersion + 1 } :=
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
    services := (QuodLibrary.Transport.placed slot 3 use.key).services }
  lawful := by
    rintro _ _ _ ⟨⟩
    exact {
      declared := rfl
      counted := fun I _ served => by
        obtain ⟨_, rfl⟩ := QuodLibrary.Transport.services_of_placed I served
        rfl
      provided := fun _ _ _ _ inside => absurd inside List.not_mem_nil
      apart := fun I _ served _ inside => by
        obtain ⟨found, rfl⟩ := QuodLibrary.Transport.services_of_placed I served
        obtain rfl := List.mem_singleton.mp inside
        exact QuodLibrary.Transport.linePort_apart I found }

/-- The library's catalogue with that unit. -/
def doubled : Demonstrandum.Catalogue := QuodLibrary.catalogue ++ [doubling]

/-- The scheme's deployment with a use of that unit. -/
def twofold : DeploymentChoices :=
  { choices with uses := [⟨key% "second", nothing.name, [], []⟩] }

/-- The published instance at that deployment. -/
def answeredTwice : Quod.Datum.Instance :=
  under ((twofold.close doubled.records 3).getD deployment)

-- It is well formed there, and the units make an assembly that is not valid: two services answer
-- one operation. So the deployment means nothing.
example : answeredTwice.wellFormed doubled = true := by decide +kernel
example : ((twofold.all.mapM (doubled.place 3)).bind fun placed =>
    (PlacedUnit.assembly? twofold.kinds placed).map (·.valid)) = some false := by decide +kernel
theorem doubled_means_nothing : (doubled.assembly answeredTwice.deployment.choices
    answeredTwice.deployment.capacity).isSome = false := by decide +kernel
-- The choices close, and the scheme has no instance at them.
example : (twofold.close doubled.records 3).isSome = true ∧
    (scheme.deployed doubled QuodLibrary.provers twofold).isSome = false := by decide +kernel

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

/-- The transport and the tree, among units that mean nothing: two that the deployment does not
name, before them, and one under the name of each, behind it. -/
def among : Demonstrandum.Catalogue :=
  [mute QuodLibrary.Flat.unit, mute QuodLibrary.Arithmetic.unit, QuodLibrary.Transport.unit,
    mute QuodLibrary.Transport.unit, QuodLibrary.HashTree.unit, mute QuodLibrary.HashTree.unit]

-- What a statement is of is the units, and not their records alone. This catalogue has the
-- statement.
example : deployed.Sound among plainCarriers .bool vectorOf Zeros bound :=
  sound.at_units <| by
    rw [show deployed.deployment.choices.all = [lineUse, treeUse.use] by decide +kernel,
      Catalogue.Agree, List.forall_mem_cons, List.forall_mem_singleton]
    exact ⟨rfl, rfl⟩

/-- The two units of the deployment, the transport with no meaning. -/
def mutedLine : Demonstrandum.Catalogue :=
  [mute QuodLibrary.Transport.unit, QuodLibrary.HashTree.unit]

-- With the record of the transport and no meaning the deployment closes as before, and nothing is
-- said of the instance.
example : deployed.deployment.closed (Catalogue.records mutedLine) = true := by
  decide +kernel
example (types : Carriers) (claim witness : GroundTy) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ deployed.Sound mutedLine types claim witness relation bound := by
  rintro ⟨-, -, _, _, runs, -⟩
  have none : (Catalogue.assembly mutedLine deployed.deployment.choices
      deployed.deployment.capacity).isSome = false := by decide +kernel
  rw [runs.meant] at none
  cases none

/-! ## A verifier that is no program of the model -/

/-- Code of no natural, with no family, slot or package. -/
def plain (parameters : List Ty) (result : Ty) (interface : List OperationKey)
    (statements : List Statement) : Resolved :=
  .mk {
    vocabulary := ⟨[], [], [], []⟩
    families := []
    interfaces := []
    slots := []
    packages := []
    signature := ⟨0, parameters, result, ⟨interface, []⟩⟩
    body := .mk statements 0 } 0 [] [] [] []

/-- A hearer that hears nothing. -/
def silent : Resolved := plain [.bool] Core.unit [] [.compute Core.unit (.tuple [])]

/-- The scheme's line around a hearer that hears nothing and a decision with a result and these
statements, which asks the given operations. -/
def deciding (result : Ty) (queries : List OperationKey) (statements : List Statement) : Resolved :=
  inHand purpose 0 slot silent (plain [.bool, Core.unit] result queries statements)
    [.bool, Core.unit, result]

/-- What gives the empty tuple. -/
def accept : List Statement := [.compute Core.unit (.tuple [])]

/-- A verifier that takes a claim of a type, at the scheme's deployment, and is no program of the
scheme's model. -/
def NoProgram (naturals : List Nat) (verifier : Resolved) (claim : GroundTy) : Prop :=
  ¬ assembly.model.IsProgram verifier naturals [.bytes, claim, .bytes] (.tuple [])

/-- Nothing is published of an instance at the scheme's deployment, at claims of a type, whose
verifier is no program of the scheme's model from them. -/
theorem unrun {whole : Quod.Datum.Instance} (same : whole.deployment = deployment)
    {claim : GroundTy} (none : NoProgram whole.naturals whole.verifier claim) (types : Carriers)
    (witness : GroundTy) (relation : Relates types claim witness) (bound : Budget → ENNReal) :
    ¬ whole.Sound QuodLibrary.catalogue types claim witness relation bound ∧
      ∀ prover, ¬ whole.Complete QuodLibrary.catalogue prover types claim witness relation bound :=
  ⟨fun holds => none (holds.at_meant (by rw [same]; exact means)).1.verifies,
    fun _ holds => none (holds.at_meant (by rw [same]; exact means)).1.verifies⟩

/-- A verifier that the model does not run is no program of it. -/
theorem noProgram {naturals : List Nat} {verifier : Resolved} {claim : GroundTy}
    (stands : assembly.model.runsCode false naturals verifier = false) :
    NoProgram naturals verifier claim :=
  fun program => Bool.false_ne_true (stands.symm.trans program.1)

/-- Whether a verifier at the scheme's deployment is well formed and has the types of a verifier of
a Boolean claim, at naturals. -/
def shaped (naturals : List Nat) (verifier : Resolved) : Bool :=
  ({ running verifier with naturals := naturals } : Quod.Datum.Instance).wellFormed
      QuodLibrary.catalogue &&
    decide (parametersAt verifier naturals = [.bytes, .bool, .bytes]) &&
    decide (verifier.signature.result.eval naturals [] [] = .tuple [])

-- One natural, where the verifier takes none.
example : shaped [2] verifierCode = true := by decide +kernel
example : NoProgram [2] verifierCode .bool := noProgram (by decide +kernel)

/-- A verifier that gives a Boolean the type of the empty tuple. -/
def unchecked : Resolved := deciding Core.unit [] [.compute Core.unit (.boolean true)]

example : shaped [] unchecked = true ∧ unchecked.checked vocabulary = false := by
  decide +kernel
example : NoProgram [] unchecked .bool := noProgram (by decide +kernel)

-- The scheme's verifier at claims of another type.
example : NoProgram [] verifierCode .nat := fun program =>
  absurd program.2.2.1 (by decide +kernel)

/-- A verifier whose value is a Boolean: false would count as an acceptance. -/
def answering : Resolved := deciding .bool []
  [.compute .bool (.function Core.dataEq.key ⟨[], [.bool]⟩ [1, 1])]

example : assembly.model.runsCode false [] answering = true ∧
    parametersAt answering [] = [.bytes, .bool, .bytes] := by decide +kernel
example : NoProgram [] answering .bool := fun program =>
  absurd program.2.2.2 (by decide +kernel)

/-- The line around a decision that draws a coin in public. It is no checked code: the line leaves
no operation of an interaction to its two programs. -/
def tossing : Resolved := deciding Core.unit [Core.coin.key]
  (.op .bool Core.coin.key ⟨[], [.bool]⟩ [] :: accept)

example : shaped [] tossing = true ∧ tossing.checked vocabulary = false := by decide +kernel
example : NoProgram [] tossing .bool := noProgram (by decide +kernel)

/-! ## A verifier that stops -/

/-- The scheme's line around a decision that stops. -/
def stopping : Resolved := deciding Core.unit [] (.exit .stop :: accept)

/-- Of the false claim and no proof it gives a stop. -/
theorem stopping_stops : assembly.model.runs stopping []
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, false, ByteArray.empty, ())) =
      pure (.error .stop) := by
  rw [Model.runs, show meaning assembly.model.interpretation stopping []
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, false, ByteArray.empty, ())) =
      exit .stop from eq_exit_of_exitAt (by kernel_rfl)]
  exact Execution.run_exit _ _

-- It is well formed, and a program of the model.
example : (running stopping).wellFormed QuodLibrary.catalogue = true := by decide +kernel
theorem stopping_verifies :
    assembly.model.IsProgram stopping [] [.bytes, .bool, .bytes] (.tuple []) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Nothing is published of a verifier that stops**, as it is not total: it is sound at no types,
relation and bound, and complete with no prover. The game of soundness does not refuse it: a run
that stops counts for no one. -/
theorem stopping_refused (types : Carriers) (witness : GroundTy)
    (relation : Relates types .bool witness) (bound : Budget → ENNReal) :
    ¬ (running stopping).Sound QuodLibrary.catalogue types .bool witness relation bound ∧
      ∀ prover, ¬ (running stopping).Complete QuodLibrary.catalogue prover types .bool witness
        relation bound := by
  have never (runs : (running stopping).RunsAt QuodLibrary.catalogue .bool assembly) :
      False := by
    refine runs.total (ByteArray.empty, false, ByteArray.empty, ())
      assembly.model.world.initial
      (.error .stop, assembly.model.world.initial) ?_ rfl
    change _ ∈ support ((assembly.model.runs stopping [] _).run _)
    rw [stopping_stops]
    exact mem_support_pure_iff _ _ |>.mpr rfl
  exact ⟨fun holds => never (holds.at_meant means).1,
    fun _ holds => never (holds.at_meant means).1⟩

/-! ## Primitive types -/

/-- **A statement that takes a primitive type which the witness names for another than the model
does** does not hold, at any claim, any relation and any bound, nor does one of completeness, with
any prover. -/
theorem unmatched {types : Carriers} {claim witness : GroundTy}
    (other : ¬ AgreeOn types carrier witness) (relation : Relates types claim witness)
    (bound : Budget → ENNReal) :
    ¬ deployed.Sound QuodLibrary.catalogue types claim witness relation bound ∧
      ∀ prover, ¬ deployed.Complete QuodLibrary.catalogue prover types claim witness
        relation bound := by
  refine ⟨fun holds => ?_, fun prover holds => ?_⟩
  · obtain ⟨-, _, ⟨-, same, -⟩, -⟩ := holds.at_meant means
    exact other same
  · obtain ⟨-, -, _, ⟨-, same, -⟩, -⟩ := holds.at_meant means
    exact other same

/-- A reading of the primitive types that takes one of them for the truth values, and is that of the
model at every other that this deployment does not name. -/
def onlyAt (key : Key) : Carriers := fun other => if other = key then Bool else Unit

/-- The truth values are not the type of one value. -/
theorem apart : Bool ≠ Unit := fun same => Bool.false_ne_true
  ((same ▸ (inferInstance : Subsingleton Unit) : Subsingleton Bool).elim false true)

/-- To the model a primitive type that no unit supplies is the type of one value. -/
theorem carrier_other : carrier key% "field" = Unit := rfl

theorem apart_field : ¬ AgreeOn (onlyAt key% "field") carrier (.primitive key% "field") :=
  fun same => apart (show Bool = Unit from same.trans carrier_other)

/-- A handle of four things of a primitive type. Its values are names, and none is of that type. -/
abbrev handed : GroundTy := .handle key% "vector" [4] [.primitive key% "field"]

-- A primitive type that the witness is of, and one that the witness is a handle of.
example (bound : Budget → ENNReal) : ¬ deployed.Sound QuodLibrary.catalogue
    (onlyAt key% "field") .bool (.primitive key% "field") (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := .primitive key% "field")
    apart_field _ _).1
example (bound : Budget → ENNReal) : ¬ deployed.Sound QuodLibrary.catalogue
    (onlyAt key% "field") .bool handed (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := handed)
    (fun same => apart_field same.1) _ _).1
-- The same of completeness, with the scheme's own prover.
example (bound : Budget → ENNReal) : ¬ deployed.Complete QuodLibrary.catalogue proverCode
    (onlyAt key% "field") .bool (.primitive key% "field") (fun claim _ => claim = true) bound :=
  (unmatched (types := onlyAt key% "field") (witness := .primitive key% "field")
    apart_field _ _).2 _

/-- A relation that speaks by itself of a primitive type which neither the claim nor the witness
names: it is the published one, and that type has two values. -/
def speaking (types : Carriers) : Relates types .bool vectorOf := fun claim entries =>
  Zeros claim entries ∧ ∃ one other : El types (.primitive key% "neither"), one ≠ other

/-- **It speaks of what the statement gives that type, and not of the model's.** With the truth
values for it the statement holds, and to the model it has one value. -/
theorem speaks : deployed.Sound QuodLibrary.catalogue (onlyAt key% "neither") .bool
    vectorOf (speaking (onlyAt key% "neither")) bound := by
  have holds := sound.at_types (others := onlyAt key% "neither") trivial fun _ => trivial
  have two : ∃ one other : El (onlyAt key% "neither") (.primitive key% "neither"), one ≠ other :=
    ⟨(true : Bool), (false : Bool), Bool.false_ne_true.symm⟩
  have same : (fun (claim : Bool) (entries : Fin 4 → Nat) => Zeros claim entries) =
      speaking (onlyAt key% "neither") :=
    funext fun _ => funext fun _ => propext ⟨fun held => ⟨held, two⟩, And.left⟩
  exact same ▸ holds
example (claim : Bool) (known : Fin 4 → Nat) : ¬ speaking plainCarriers claim known :=
  fun ⟨_, _, _, other⟩ => other (Subsingleton.elim (α := Unit) _ _)

/-- **The bound is one of the players that hash too**: a player of at most one line that asks no
hash of the tree makes the verifier accept the false claim with a chance of at most five guesses of
the natural, its own and four more, and the loss of the tree at six queries. -/
theorem bounded_once : ∃ code, Computes assembly.model.interpretation code []
      (types := plainCarriers) (claim := .bool) (witness := vectorOf) Zeros ∧
    ∀ player, (assembly.model.sound verifierCode code [] .bool .bytes
        vectorOf).within (fun charge => if charge = lineCharge then 1 else 0) player →
      (assembly.model.sound verifierCode code [] .bool .bytes vectorOf).advantage player ≤
        ((1 : Nat) + 4) * (((2 ^ 128 + 1) ^ 3 : Nat) / (2 ^ 384 : Nat) * (1 / (2 ^ 128 : Nat))) +
          ((0 : Nat) + 6) * (3 * ((0 : Nat) + 6) + ((1 : Nat) * 2 + 2)) *
            (1 / (2 ^ 256 : Nat)) := by
  obtain ⟨-, code, computed, bounded⟩ := sound.at_meant means
  exact ⟨code, computed, fun player within => bounded _ player within⟩

/-! ## A verifier that accepts everything -/

/-- The scheme's line around a hearer that hears nothing and a decision that accepts. -/
def accepting : Resolved := deciding Core.unit [] accept

/-- Everything that is asked of an instance holds of it, at the scheme's own deployment, naturals
and type of a claim, so the game alone refuses it. -/
theorem accepting_runsAt :
    (running accepting).RunsAt QuodLibrary.catalogue .bool assembly where
  formed := by decide +kernel
  meant := means
  verifies := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  total := assembly.model.total_of_stopFree accepting [] .bool .bytes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel)

/-- It accepts no bytes for every claim. -/
theorem accepting_accepts (stated : Bool) : assembly.model.runs accepting []
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, stated, ByteArray.empty, ())) =
      pure (.ok (.tuple [])) := by
  rw [Model.runs, show meaning assembly.model.interpretation accepting []
    (encodeAll carrier [.bytes, .bool, .bytes] (ByteArray.empty, stated, ByteArray.empty, ())) =
      pure (.tuple []) by cases stated <;> kernel_rfl]
  rfl

/-- **A verifier that accepts everything is sound at no types, relation and bound.** -/
theorem accepting_refuted (types : Carriers) (witness : GroundTy)
    (relation : Relates types .bool witness) (bound : Budget → ENNReal) :
    ¬ (running accepting).Sound QuodLibrary.catalogue types .bool witness relation bound :=
  Instance.not_sound_of_accepts means fun stated => ⟨ByteArray.empty, ByteArray.empty,
    fun ended member => by
      change _ ∈ support ((assembly.model.runs accepting [] _).run _) at member
      erw [accepting_accepts stated] at member
      rw [show ended = (.ok (.tuple []), assembly.model.world.initial) from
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

/-- The scheme is not published by an instance, at a relation. -/
def Apart (whole : Quod.Datum.Instance) (relation : Relates plainCarriers .bool vectorOf) : Prop :=
  ¬ Publishes assembly overLine scheme QuodLibrary.catalogue whole relation

-- The verifier that accepts everything, of which everything holds that is asked of an instance.
example (relation : Relates plainCarriers .bool vectorOf) :
    Apart (running accepting) relation := fun tied =>
  absurd (Option.some.inj (programs.generated.symm.trans tied.verifier.generated))
    (by decide +kernel : verifierCode ≠ accepting)
-- The generated verifier at a natural, of which the scheme has none.
example (relation : Relates plainCarriers .bool vectorOf) :
    Apart { deployed with naturals := [1] } relation := fun tied =>
  absurd tied.naturals (by decide)
-- The relation in which every claim has a witness.
example : Apart deployed fun _ _ => True := fun tied =>
  have same := (tied.computes.2.2 false (fun _ => (0 : Nat))).symm.trans
    (computes.2.2 false (fun _ => (0 : Nat)))
  Bool.false_ne_true (same.mp trivial).1

/-! ## A prover that says nothing -/

/-- A prover whose proof has no bytes. -/
def muted : Resolved :=
  plain [.bytes, .bool, vector] .bytes [] [.compute .bytes (.bytes ByteArray.empty)]

/-- It is a program of the scheme's model, with the types of the scheme's prover. -/
theorem muted_proves : assembly.model.IsProgram muted [] [.bytes, .bool, vectorOf]
    .bytes := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- The honest run ends in a rejection, at every claim and every witness: the verifier finds no
root. -/
theorem muted_rejected (stated : Bool) (known : Fin 4 → Nat) :
    assembly.model.honest verifierCode muted [] .bytes
      [encode carrier .bytes ByteArray.empty, encode carrier .bool stated]
      (encode carrier vectorOf known) = pure false := by
  have said : assembly.model.runsAt muted []
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier vectorOf known]) .bytes = pure (.ok ByteArray.empty) := by
    rw [Model.runsAt, Model.runs, show meaning assembly.model.interpretation muted []
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier vectorOf known]) = pure (.bytes ByteArray.empty) from by kernel_rfl]
    rfl
  have refused : assembly.model.runs verifierCode []
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier .bytes ByteArray.empty]) = pure (.error .reject) := by
    rw [Model.runs, show meaning assembly.model.interpretation verifierCode []
      ([encode carrier .bytes ByteArray.empty, encode carrier .bool stated] ++
        [encode carrier .bytes ByteArray.empty]) = exit .reject from
          eq_exit_of_exitAt (by cases stated <;> kernel_rfl)]
    exact Execution.run_exit _ _
  rw [Model.honest, said, pure_bind]
  simp only [refused, map_pure]
  rfl

/-- **With a prover that says nothing the scheme's verifier is complete at no types, relation and
bound.** -/
theorem muted_refuted (types : Carriers) (relation : Relates types .bool vectorOf)
    (bound : Budget → ENNReal) : ¬ deployed.Complete QuodLibrary.catalogue muted types
      .bool vectorOf relation bound :=
  Instance.not_complete_of_refuses means fun stated known => ⟨ByteArray.empty,
    fun ended member => by
      change _ ∈
        support ((assembly.model.honest verifierCode muted [] .bytes _ _).run _) at member
      erw [muted_rejected stated known] at member
      rw [show ended = (false, assembly.model.world.initial) from
        (mem_support_pure_iff _ _).mp member]⟩

/-- The same at the digests: whoever proves a published statement of this prover has a collision,
among the sequences of bytes of the instance or among those of the prover. -/
theorem muted_published {types : Carriers} {relation : Relates types .bool vectorOf}
    {bound : Budget → ENNReal} (holds : Complete QuodLibrary.catalogue deployed.digest
      muted.digestNumber types .bool vectorOf relation bound) :
    (∃ other : Quod.Datum.Instance, CollisionIn other.inputs deployed.inputs) ∨
      ∃ other : Resolved, CollisionIn other.inputs muted.inputs :=
  holds.holds_or_collides.resolve_left (muted_refuted _ _ _)

/-- A prover that may ask for a message, which no service of the model gives. -/
def asking : Resolved := plain [.bytes, .bool, vector] .bytes [Core.receive.key]
  [.compute .bytes (.bytes ByteArray.empty)]

theorem asking_unanswered : assembly.model.runsCode false [] asking = false := by
  decide +kernel

example : asking.checked vocabulary = true := by decide +kernel
example (types : Carriers) (relation : Relates types .bool vectorOf)
    (bound : Budget → ENNReal) : ¬ deployed.Complete QuodLibrary.catalogue asking types
      .bool vectorOf relation bound :=
  fun holds => Bool.false_ne_true (asking_unanswered.symm.trans (holds.at_meant means).2.1.1)

/-- A prover that may draw the coin of a verifier. -/
def drawing : Resolved := plain [.bytes, .bool, vector] .bytes [Core.coin.key]
  [.op .bool Core.coin.key ⟨[], [.bool]⟩ [], .compute .bytes (.bytes ByteArray.empty)]

/-- A prover that may say something to a verifier: its claim. -/
def saying : Resolved := plain [.bytes, .bool, vector] .bytes [Core.send.key]
  [.op Core.unit Core.send.key ⟨[], [.bool]⟩ [1], .compute .bytes (.bytes ByteArray.empty)]

/-- Nothing is published of a prover that does not run alone. -/
theorem role_refused {prover : Resolved} (role : prover.alone = false) (types : Carriers)
    (relation : Relates types .bool vectorOf) (bound : Budget → ENNReal) :
    ¬ deployed.Complete QuodLibrary.catalogue prover types .bool vectorOf relation
      bound :=
  fun holds => Bool.false_ne_true (role.symm.trans (holds.at_meant means).2.1.2.1)

-- The model runs the two and answers what they ask, and neither runs alone.
example : assembly.model.runsCode false [] drawing = true ∧
    assembly.model.runsCode false [] saying = true := by decide +kernel
example : drawing.alone = false ∧ saying.alone = false := by decide +kernel

-- The scheme's own prover, where the statement gives a witness another type than it takes.
example (relation : Relates plainCarriers .bool .nat) (bound : Budget → ENNReal) :
    ¬ deployed.Complete QuodLibrary.catalogue proverCode plainCarriers .bool .nat relation
      bound :=
  fun holds => absurd (holds.at_meant means).2.1.2.2.1 (by decide +kernel)

end

end QuodSchemesTests.OpenedEntry.Refused
