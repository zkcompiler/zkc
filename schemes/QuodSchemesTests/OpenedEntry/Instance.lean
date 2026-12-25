module

import DemonstrandumTests.Support.RestsOn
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

A deployment is refused where the tree has the key of no kind, where the kind has no commitment,
where the tree or the unit of the kind stands in another part, where the tree's hash has no name,
and at a catalogue that has not its units. Closing does not refuse a kind that two uses declare, and
the deployment then has no meaning, since a vocabulary declares a name once.
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open Catalogue (catalogue treeUnit kindEntry)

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
    ⟨0x8e47754aefd9f911b819b52fa9433d9d6750a42172b9cf735ab477295210cd62,
      QuodLibrary.Transport.record.meaning⟩,
    ⟨0x3f87be725d79e3aec6c727bdf7182beaa201c779fa806353d46a94903f703307,
      treeUnit.record.meaning⟩,
    ⟨0xd5c927a57fb36b822df646634cd3dff0c722b4fecadbf9396d661dfce11bebba,
      kindEntry.record.meaning⟩]

/-- **The deployment is made from the choices that the scheme names.** -/
theorem chosen : deployment.choices = QuodSchemes.OpenedEntry.choices := rfl

/-- The digests of the declarations and of the meanings are those of the catalogue. -/
theorem closes : choices.close catalogue.records 3 = some deployment := by decide +kernel

theorem closed : deployment.closed catalogue.records = true :=
  DeploymentChoices.closed_of_close closes

/-- Whether choices close at the catalogue, at blocks of three coins. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 3).isSome

/-- The deployment with the given commitments and units of the protocol beside the line. -/
def beside (commitments uses : List UnitUse) : DeploymentChoices :=
  { choices with commitments := commitments, uses := uses }

-- The tree under a key of no kind, the kind without a commitment, and the tree with no kind.
example : closable (beside [{ treeUse with key := key% "tree" }] [kindUse]) = false := by
  decide +kernel
example : closable (beside [] [kindUse]) = false := by decide +kernel
example : closable (beside [treeUse] []) = false := by decide +kernel
-- The two in each other's part, and the tree as the transport of a line.
example : closable (beside [kindUse] [treeUse]) = false := by decide +kernel
example : closable { choices with carrier := .line purpose { treeUse with key := lineUse.key } } =
    false := by decide +kernel
-- No answer to what the tree leaves open.
example : closable (beside [{ treeUse with implementations := [] }] [kindUse]) = false := by
  decide +kernel
-- The library's catalogue has no unit of the tree.
example : (choices.close QuodLibrary.catalogue.records 3).isSome = false := by decide +kernel
-- The pins in another order.
example : ({ deployment with pins := deployment.pins.reverse } : ClosedDeployment).closed
    catalogue.records = false := by decide +kernel

/-- A second use of the unit of the kind, under a key of its own. -/
def twice : DeploymentChoices := beside [treeUse] [kindUse, { kindUse with key := key% "messages" }]

-- It closes, and means nothing: the two uses declare one name twice.
example : closable twice = true := by decide +kernel
example : (catalogue.assembly twice 3).isNone = true := by decide +kernel

/-! ## The instance -/

/-- The opened entry deployed: it has no naturals. -/
def placed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], Programs.verifier⟩

-- Its digest, by compiled code. Nothing is published of the instance.
/-- info: 0x0effb6af462a90b7517f7e13d9b5c5f223a90f3091224bf34b9111d4f0f5a46d -/
#guard_msgs in
#eval show IO Unit from IO.println ("0x" ++ Bytes.hex ⟨placed.digest.write.toArray⟩)

end QuodSchemesTests.OpenedEntry.Instance
