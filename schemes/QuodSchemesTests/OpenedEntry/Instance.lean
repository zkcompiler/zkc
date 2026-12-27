module

import Demonstrandum.Publication
import Demonstrandum.Publication.Installed
import Demonstrandum.Publication.Verdict
import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.RestsOn
import QuodLibrary.Provers
import QuodLibrary.Transport.Installed
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Relation
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemesTests.OpenedEntry.Catalogue
import QuodSchemesTests.OpenedEntry.Programs
import Quod.Codec.Instance
meta import QuodSchemesTests.OpenedEntry.Catalogue
meta import QuodSchemesTests.OpenedEntry.Programs
meta import Quod.Codec.Instance

/-!
# The opened entry as an instance

The deployment that the scheme names as data (`QuodSchemes.OpenedEntry.choices`): the library's line
at the scheme's purpose with blocks of three coins, the library's tree over a hash of its own as the
commitment to the kind of the entries, and the unit that declares the kind. The catalogue of the
library with that one unit (`QuodSchemesTests.OpenedEntry.Catalogue`) gives the scheme's vocabulary
and its model there, by computation in the kernel (`meant`, `model_eq`), closing writes out a pin
for each use (`closes`), and **the scheme's code and these choices are all that the instance is made
of** (`made`): the deployment makes the scheme's verifier and prover, with the check of the
commitment that it names, and what the scheme itself says of a deployment is not read
(`made_other`).

A deployment is refused where the tree has the key of no kind, where the kind has no commitment or
another commitment stands beside its own, where two uses declare the kind, where a use of the kind
has the key of its commitment, where the tree or the unit of the kind stands in another part, where
the tree's hash has no name, where a digest or a slot has no bytes, and at a catalogue that has not
its units.

**A meaning does not say that a deployment is closed.** The tree among the units of the protocol
gives the same uses in the same order, and so the same meaning, and closing refuses it
(`misplaced_means`).

**Closing does not say that a deployment carries a verifier.** With the library's flat hash, the
payload in the clear or a tree of other digests in the place of the tree the deployment closes and
means something. The scheme has another verifier there, and this one is not carried. At blocks of
fewer coins than the scheme draws in one it closes, and the scheme is not admitted.

**The two goals are published of the instance** by the theorems that publish those of the schemes
over the line alone (`publishes`, `sound`, `complete`), and so is the law of the verdict
(`verdict_iff`). The verifier here opens a commitment and makes handles, the error of soundness
counts the queries of two hashes, and the passage from a goal to an instance is the same.

**What the units of the deployment are to a theorem.** Each is installed in what the catalogue means
(`installed`). The services are a table of the line's hash and the tree's (`table_means`), and the
classes that they charge are the two names that closing keeps apart (`charged`). The scheme's
soundness is proved at a table of its own, which counts the queries of the tree under another class
(`QuodSchemes.OpenedEntry.table`); the model of the two is one (`model_eq`).
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open Catalogue (catalogue kindEntry)
open QuodLibrary (provers)

/-! The digest that each record has is that of the unit's meaning. -/

#meanings_recorded catalogue

/-- What the deployment places: the transport, the tree and the kind. -/
def units : List PlacedUnit := (choices.all.mapM (catalogue.place 3)).get (by decide +kernel)

theorem together : PlacedUnit.Together units := .of_found (by decide +kernel)

/-- What the catalogue means by the deployment: the library of its units, with the draws and the
services of the scheme's assembly. -/
def meaning : Assembly vocabulary :=
  ⟨PlacedUnit.library together, assembly.sampling, assembly.services⟩

/-- **The catalogue gives a meaning over the scheme's vocabulary.** -/
theorem meant : catalogue.assembly choices 3 = some ⟨vocabulary, meaning⟩ :=
  Catalogue.assembly_of_together (placed := units) rfl together (services := assembly.services) rfl
    (PlacedUnit.sampling_eq together (fun _ => rfl) assembly.sampling) (by decide +kernel)

/-- **Its model is the one that the scheme is stated at.** -/
theorem model_eq : meaning.model = assembly.model := rfl

/-! ## Closing -/

/-- The closed deployment, with the pin of the line, of the tree and of the kind. -/
def deployment : ClosedDeployment where
  choices := choices
  capacity := 3
  pins := [
    ⟨0x5e704103431135df15549e5c157535158dd6ba26d37982520fbad32af9cdcf85,
      QuodLibrary.Transport.record.meaning⟩,
    ⟨0x779ab6f9de9373ccd10722cba8dead4cb71291332a0905c4ba32d985d98aa386,
      QuodLibrary.HashTree.record.meaning⟩,
    ⟨0xd5c927a57fb36b822df646634cd3dff0c722b4fecadbf9396d661dfce11bebba,
      kindEntry.record.meaning⟩]

/-- **The deployment is made from the choices of the text.** -/
theorem deployment_choices : deployment.choices = choices := rfl

/-- The digests of the declarations and of the meanings are those of the catalogue. -/
theorem closes : choices.close catalogue.records 3 = some deployment := by decide +kernel

theorem closed : deployment.closed catalogue.records = true :=
  DeploymentChoices.closed_of_close closes

/-- Whether choices close at the catalogue, at blocks of three coins. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 3).isSome

/-- The deployment with the given commitments and units of the protocol beside the line. -/
def beside (commitments uses : List UnitUse) : DeploymentChoices :=
  { choices with commitments := commitments, uses := uses }

-- The tree under a key of no kind, the kind without a commitment, a second tree under a key of no
-- kind, and the tree with no kind.
example : closable (beside [{ treeUse with key := key% "vectors" }] [kindUse]) = false := by
  decide +kernel
example : closable (beside [] [kindUse]) = false := by decide +kernel
example : closable (beside [treeUse, { treeUse with key := key% "entries_second" }] [kindUse]) =
    false := by decide +kernel
example : closable (beside [treeUse] []) = false := by decide +kernel
-- The kind declared by two uses, and by a use under the key of its commitment.
example : closable (beside [treeUse] [kindUse, { kindUse with key := key% "entry_kind_second" }]) =
    false := by decide +kernel
example : closable (beside [treeUse] [{ kindUse with key := treeUse.key }]) = false := by
  decide +kernel
-- Digests of no bytes, and slots of no bytes. Neither has a meaning.
example : [beside [{ treeUse with arguments := [0] }] [kindUse],
    { choices with carrier := .line purpose { lineUse with arguments := [0] } }].map (fun choices =>
      (closable choices, (catalogue.assembly choices 3).isSome)) =
        [(false, false), (false, false)] := by decide +kernel
-- The two in each other's part, and the tree as the transport of a line.
example : closable (beside [kindUse] [treeUse]) = false := by decide +kernel
example : closable { choices with carrier := .line purpose { treeUse with key := lineUse.key } } =
    false := by decide +kernel
-- No answer to what the tree leaves open.
example : closable (beside [{ treeUse with implementations := [] }] [kindUse]) = false := by
  decide +kernel
-- The catalogue of the library alone, which has not the kind, and the catalogue without the line,
-- without the tree, and whole.
example : [QuodLibrary.catalogue,
    catalogue.filter (·.record.name != QuodLibrary.Transport.record.name),
    catalogue.filter (·.record.name != QuodLibrary.HashTree.record.name), catalogue].map
      (fun catalogue => (choices.close catalogue.records 3).isSome) =
        [false, false, false, true] := by decide +kernel
-- The pins in another order.
example : ({ deployment with pins := deployment.pins.reverse } : ClosedDeployment).closed
    catalogue.records = false := by decide +kernel

/-- The deployment with the tree among the units of the protocol. -/
def misplaced : DeploymentChoices := beside [] [treeUse, kindUse]

theorem misplaced_means (capacity : Nat) :
    catalogue.assembly misplaced capacity = catalogue.assembly choices capacity :=
  Catalogue.assembly_of_all rfl capacity

example : closable misplaced = false := by decide +kernel

/-! ## The instance -/

/-- The opened entry deployed: it has no naturals. -/
def placed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], Programs.verifier⟩

/-- **The instance is what the catalogue makes of the scheme**, with its prover. -/
theorem made : scheme.deployed catalogue provers choices = some (placed, Programs.prover) := by
  decide +kernel

/-- Nothing of the deployment that the scheme itself says is read. -/
theorem made_other : { scheme with deployment := .direct }.deployed catalogue provers choices =
    some (placed, Programs.prover) := by decide +kernel

/-- The deployment carries the scheme's verifier. -/
theorem carried : catalogue.carries choices 3 Programs.verifier = true :=
  (Bool.and_eq_true_iff.mp (CheckedScheme.of_deployed made).1).2

/-- The list of what makes provers has a unit of the catalogue. -/
theorem provers_beside : provers.Beside catalogue := by
  intro entry inside
  obtain rfl := List.mem_singleton.mp inside
  rfl

/-- The prover is what the deployment makes of the scheme's decision and of its program that
speaks. -/
theorem prover_made : catalogue.prover provers choices 3 Opening.description.signature decision
    speaker = some Programs.prover := by decide +kernel

/-- What the services of the deployment answer. -/
def served : List OperationKey := meaning.model.ideals.flatMap (·.provides)

/-- **The prover asks** these services, what the programs of the tree ask to commit and to present,
and what the program that speaks asks. -/
theorem prover_asks : ∀ key ∈ Programs.prover.signature.interface.keys, key ∈ served ∨
    (∃ uses, catalogue.uses vocabulary choices 3 = some uses ∧ ∃ use ∈ uses,
      key ∈ use.code.commit.signature.interface.keys ∨
        key ∈ use.code.present.signature.interface.keys) ∨
    key ∈ speaker.signature.interface.keys :=
  Catalogue.asks_of_prover provers_beside meant prover_made

-- Here the services answer all of it, the hash of the line and the two of the tree. They do not
-- answer what the program that speaks says and hears, which the prover asks nobody.
example : Programs.prover.signature.interface.keys.all served.contains = true ∧
    speaker.signature.interface.keys.any served.contains = false := by decide +kernel

-- Its digest, by compiled code.
/-- info: 0xf0b8b35879f05fd1c5cf3ece07d3df4d030c885645e56c21f3c697a7ab782f8b -/
#guard_msgs in
#eval show IO Unit from IO.println ("0x" ++ Bytes.hex ⟨placed.digest.write.toArray⟩)

/-! ## Deployments that close and carry another verifier, or none -/

-- Another purpose, and the format in which no deployment closes.
example : [choices, { choices with carrier := .line [4] lineUse }, { choices with format := 1 }].map
    (catalogue.carries · 3 Programs.verifier) = [true, false, false] := by decide +kernel

/-- Another commitment to the kind: the library's flat hash of 32 bytes, the payload in the clear,
and the tree with digests of 16 bytes. -/
def flatUse : UnitUse := { treeUse with unit := QuodLibrary.Flat.record.name }
def clearUse : UnitUse := ⟨treeUse.key, QuodLibrary.Clear.record.name, [], []⟩
def shortUse : UnitUse := { treeUse with arguments := [16] }

/-- Whether the deployment with a commitment closes, whether the scheme has an instance there and
that has the verifier of the tree, and whether the deployment carries the verifier of the tree. -/
def seen (commitment : UnitUse) : Bool × Option Bool × Bool :=
  let choices := beside [commitment] [kindUse]
  (closable choices,
    (scheme.deployed catalogue provers choices).map (·.1.verifier == Programs.verifier),
    catalogue.carries choices 3 Programs.verifier)

example : [treeUse, flatUse, clearUse, shortUse].map seen =
    (true, some true, true) :: List.replicate 3 (true, some false, false) := by decide +kernel

/-- Whether the scheme is admitted at what the choices of its text mean at a capacity; none where
they mean nothing. -/
def admits (capacity : Nat) : Option Bool :=
  (catalogue.assembly choices capacity).map fun meant => (scheme.over choices capacity).admitted
    meant.1 (catalogue.registry provers choices capacity meant.2.library.interpretation.ranks.sizes)

-- A capacity below the widest block.
example : [0, 1, 2, 3].map (fun capacity =>
    ((choices.close catalogue.records capacity).isSome, admits capacity)) =
      [(true, some false), (true, some false), (true, some false), (true, some true)] := by
  decide +kernel

/-! ## What is published of it -/

/-- The relation: the claim is true and the four naturals of the witness are zero. -/
def Zeros (claim : Bool) (witness : Fin 4 → Nat) : Prop := claim = true ∧ ∀ place, witness place = 0

/-- What the instance and the scheme at its assembly have in common. -/
theorem publishes : Publishes assembly scheme catalogue placed (types := plainCarriers)
    (claim := .bool) (witness := .sequence 4 fun _ => .nat) Zeros where
  formed := (CheckedScheme.deployed_formed made).1
  meant := ⟨meaning, meant, model_eq⟩
  verifier := (programs found).verifier
  alone := by decide +kernel
  rightly := by decide +kernel
  naturals := rfl
  computes := ⟨trivial, fun _ => trivial, Relation.relates_iff⟩

/-- **Soundness of the instance**, at the goal's error: the guess at each line hashed, and the loss
of the tree. -/
theorem sound : placed.Sound catalogue plainCarriers .bool (.sequence 4 fun _ => .nat) Zeros
    Soundness.errorValue :=
  publishes.sound Soundness.sound_holds rfl Soundness.errorAt_goal
    ⟨false, fun _ related => Bool.false_ne_true related.1⟩
    (((Soundness.errorWith_mono slot digest size (Nat.zero_le _) (Nat.zero_le _)).trans
      Soundness.errorOf_real).trans_lt (ENNReal.inv_lt_one.mpr (by norm_num)))

/-- **Completeness of the instance and the generated prover**, with no error. -/
theorem complete : placed.Complete catalogue Programs.prover plainCarriers .bool
    (.sequence 4 fun _ => .nat) Zeros fun _ => 0 :=
  publishes.complete Prover.complete_holds rfl (programs found) (CheckedScheme.deployed_alone made)
    Prover.errorAt_complete ⟨true, fun _ => (0 : Nat), rfl, fun _ => rfl⟩ zero_lt_one

/-- **The bytes of a claim have a verdict with every proof, and no other bytes have one.** -/
theorem verdict_iff (bytes proof : List UInt8) :
    (placed.verdict catalogue bytes proof).isSome ↔ placed.IsClaim catalogue .bool bytes :=
  sound.verdict_isSome_iff bytes proof

/-! ## What the units of the deployment are to a theorem over the line -/

/-- **Each unit that the deployment uses is installed in what it means.** -/
theorem installed : ∀ use ∈ choices.all, ∃ unit, catalogue.place 3 use = some unit ∧
    unit.Installed meaning :=
  fun _ => Catalogue.installed_of_assembly meant

/-- The flat hash, which the deployment does not use, is not installed there: its hash is declared
nowhere. -/
theorem flat_absent : ¬ ((QuodLibrary.Flat.placed 32 treeUse.key).Installed meaning) :=
  fun stands => Bool.false_ne_true ((by decide +kernel :
    vocabulary.holds (QuodLibrary.Flat.placed 32 treeUse.key).declarations.fragment =
      false).symm.trans stands.holds)

/-- **The classes that the services charge are the names that closing keeps apart**: the queries of
the line and those of the tree. -/
theorem charged : meaning.model.ideals.map (·.service.charge) = [lineCharge, hashCharge] :=
  (Catalogue.charges_of_assembly meant (Option.some_get (by decide +kernel :
    (choices.found catalogue.records 3).isSome = true)).symm).trans (by decide +kernel)

/-- **What the deployment means is a table of the line's hash and the tree's**, which is counted
under the class at which it is charged. -/
theorem table_means : ∃ (lineFound : _) (hash : Opening.HashService
      meaning.library.interpretation), hash.charge = hashCharge ∧ hash.counted = hash.charge ∧
    (Opening.ServiceTable.mk (X := ByteArray) (Seed := QuodLibrary.Transport.Seed slot 3)
      meaning.library meaning.sampling key% "line" lineCharge [QuodLibrary.Transport.port slot 3]
      (QuodLibrary.Transport.linePort _ lineFound) [hash]).assembly = meaning := by
  obtain ⟨lineFound, hashes, counted, is, -⟩ :=
    QuodLibrary.Transport.table_of_means (catalogue := catalogue) rfl (choices := choices) rfl meant
  have one : hashes.length = 1 := by
    have both : (hashes.map Opening.HashService.service).length + 1 = 2 :=
      congrArg (fun a : Assembly vocabulary => a.services.length) is
    exact (List.length_map _).symm.trans (Nat.succ.inj both)
  obtain ⟨hash, rfl⟩ := List.length_eq_one_iff.mp one
  have same := congrArg (fun a : Assembly vocabulary => a.model.ideals.map (·.service.charge)) is
  have both : [lineCharge, hash.charge] = [lineCharge, hashCharge] := same.trans charged
  exact ⟨lineFound, hash, (List.cons.inj (List.cons.inj both).2).1,
    counted hash List.mem_cons_self, is⟩

end QuodSchemesTests.OpenedEntry.Instance
