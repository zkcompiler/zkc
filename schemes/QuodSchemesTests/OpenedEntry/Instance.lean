module

import Demonstrandum.Publication
import DemonstrandumTests.Support.RestsOn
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

The deployment that the scheme names as data (`QuodSchemes.OpenedEntry.choices`): a line at the
scheme's purpose with blocks of three coins, the tree over a hash of its own as the commitment to
the kind of the entries, and the unit that declares the kind. The catalogue with those units
(`QuodSchemesTests.OpenedEntry.Catalogue`) gives the scheme's vocabulary and assembly at it, by
computation in the kernel (`meant`), and closing it writes out a pin for each use (`closes`).

A deployment is refused where the tree has the key of no kind, where the kind has no commitment or
another commitment stands beside its own, where two uses declare the kind, where the tree or the
unit of the kind stands in another part, where the tree's hash has no name, where a digest or a slot
has no bytes, and at a catalogue that has not its units.

**A meaning does not say that a deployment is closed.** The tree among the units of the protocol
gives the same uses in the same order, and so the same meaning, and closing refuses it
(`misplaced_means`).

**Closing does not say that a deployment is that of the scheme.** Over the library's transport,
whose readers serve no commitment, it closes and has a meaning, and the scheme is not admitted there
(`unread`). So it is at blocks of fewer coins than the scheme's verifier draws in one.

**The two goals are published of the instance** by the theorems that publish those of the schemes
over the line alone (`publishes`, `sound`, `complete`). The verifier here opens a commitment and
makes handles, the error of soundness counts the queries of two hashes, and the passage from a goal
to an instance is the same.
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open Catalogue (catalogue lineUnit treeUnit kindEntry)

/-! The digest that each record has is that of the unit's meaning. -/

#meanings_recorded catalogue

/-- What the deployment places: the transport, the tree and the kind. -/
def units : List PlacedUnit := (choices.all.mapM (catalogue.place 3)).get (by decide +kernel)

theorem together : PlacedUnit.Together units := .of_found rfl

/-- **The catalogue gives the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : catalogue.assembly choices 3 = some ⟨vocabulary, assembly⟩ :=
  Catalogue.assembly_of_together (placed := units) rfl together rfl
    (services := assembly.services) rfl
    (PlacedUnit.sampling_eq together (fun _ => rfl) assembly.sampling) assembly_valid

/-! ## Closing -/

/-- The closed deployment, with the pin of the line, of the tree and of the kind. -/
def deployment : ClosedDeployment where
  choices := choices
  capacity := 3
  pins := [
    ⟨0x5e704103431135df15549e5c157535158dd6ba26d37982520fbad32af9cdcf85,
      lineUnit.record.meaning⟩,
    ⟨0x779ab6f9de9373ccd10722cba8dead4cb71291332a0905c4ba32d985d98aa386,
      treeUnit.record.meaning⟩,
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
-- The kind declared by two uses.
example : closable (beside [treeUse] [kindUse, { kindUse with key := key% "entry_kind_second" }]) =
    false := by decide +kernel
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
-- The library's units with two of the scheme's three, without the line, the tree or the kind, and
-- with the three.
example : [[treeUnit, kindEntry], [lineUnit, kindEntry], [lineUnit, treeUnit],
    [lineUnit, treeUnit, kindEntry]].map (fun units =>
      (choices.close (QuodLibrary.catalogue ++ units).records 3).isSome) =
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

/-! ## Deployments that close and are not the scheme's -/

/-- Whether the scheme is admitted at what choices mean at a capacity; none where they mean
nothing. -/
def admits (choices : DeploymentChoices) (capacity : Nat := 3) : Option Bool :=
  (catalogue.assembly choices capacity).map fun meant =>
    scheme.admitted meant.1 meant.2.deployments

example : admits choices = some true := by decide +kernel
-- A capacity below the widest block.
example : [0, 1, 2].map (fun capacity =>
    ((choices.close catalogue.records capacity).isSome, admits choices capacity)) =
      [(true, some false), (true, some false), (true, some false)] := by decide +kernel

/-- The deployment over the library's transport. -/
def unread : DeploymentChoices :=
  { choices with
    carrier := .line purpose { lineUse with unit := QuodLibrary.Transport.record.name } }

example : closable unread = true ∧ admits unread = some false := by decide +kernel

/-! ## The instance -/

/-- The opened entry deployed: it has no naturals. -/
def placed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], Programs.verifier⟩

-- Its digest, by compiled code.
/-- info: 0xfb169668ef471d03c9e8181a107e3f566c338b171399454dbaab98f7973e2edc -/
#guard_msgs in
#eval show IO Unit from IO.println ("0x" ++ Bytes.hex ⟨placed.digest.write.toArray⟩)

/-! ## What is published of it -/

/-- The relation: the claim is true and the four naturals of the witness are zero. -/
def Zeros (claim : Bool) (witness : Fin 4 → Nat) : Prop := claim = true ∧ ∀ place, witness place = 0

/-- What the instance and the scheme at its assembly have in common. -/
theorem publishes : Publishes assembly scheme catalogue placed (types := plainCarriers)
    (claim := .bool) (witness := .sequence 4 fun _ => .nat) Zeros where
  formed := by decide +kernel
  meant := ⟨assembly, meant, rfl⟩
  verifier := (programs found).verifier
  alone := by decide +kernel
  rightly := by decide +kernel
  naturals := rfl
  computes := ⟨rfl, Relation.relates_iff⟩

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
  publishes.complete Prover.complete_holds rfl (programs found) (by decide +kernel)
    Prover.errorAt_complete ⟨true, fun _ => (0 : Nat), rfl, fun _ => rfl⟩ zero_lt_one

end QuodSchemesTests.OpenedEntry.Instance
