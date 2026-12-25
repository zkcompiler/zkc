module

import DemonstrandumTests.Support.RestsOn
import QuodSchemesTests.OpenedEntry.Catalogue
import QuodSchemesTests.OpenedEntry.Programs
import Quod.Codec.Instance

/-!
# The opened entry as an instance

The deployment of the opened entry as data: a line at the scheme's purpose with blocks of three
coins, the tree over a hash of its own, and the kind of the entries. The catalogue with those units
(`QuodSchemesTests.OpenedEntry.Catalogue`) gives the scheme's vocabulary and assembly at it, by
computation in the kernel (`meant`), and closing it writes out a pin for each use (`closes`).

A deployment is refused where its uses are out of order, where two have one key, where a unit of a
commitment stands as the transport, and at a catalogue that has not its units; one unit used under
two keys is not refused by closing, and has no meaning, since a vocabulary declares a name once.
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open Catalogue (catalogue treeUnit kindEntry)

/-! The hash that each record has is the hash of the unit's meaning. -/

#meanings_recorded catalogue

/-- What computes the two hashes of the deployment. -/
def sha : Implementation := .named key% "sha2-256.mgf1"

/-- The use of the transport: chunks of one byte. -/
def line : UnitUse := ⟨key% "line", ⟨key% "transport", 1⟩, [1], [sha]⟩

/-- The use of the tree: digests of one byte, at slots of one byte, two handles and openings. -/
def tree : UnitUse := ⟨key% "tree", treeUnit.record.name, [1, 1, 1, 1], [sha]⟩

/-- The use of the kind of the entries. -/
def entries : UnitUse := ⟨key% "entries", kindEntry.record.name, [], []⟩

/-- The deployment with the given uses beside the line. -/
def beside (uses : List UnitUse) : DeploymentChoices := ⟨0, .line purpose line, uses⟩

def choices : DeploymentChoices := beside [tree, entries]

/-- **The catalogue gives the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : catalogue.assembly choices 3 = some ⟨vocabulary, assembly⟩ := rfl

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

/-- The digests of the declarations and the hashes of the meanings are those of the catalogue. -/
theorem closes : choices.close catalogue.records 3 = some deployment := by decide +kernel

theorem closed : deployment.closed catalogue.records = true :=
  DeploymentChoices.closed_of_close closes

/-- Whether choices close at the catalogue, at blocks of three coins. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 3).isSome

-- The uses in another order, one key twice, and no answer to what the tree leaves open.
example : closable (beside [entries, tree]) = false := by decide +kernel
example : closable (beside [tree, { entries with key := tree.key }]) = false := by decide +kernel
example : closable (beside [{ tree with implementations := [] }, entries]) = false := by
  decide +kernel
-- The tree as the transport of a line.
example : closable ⟨0, .line purpose tree, [entries]⟩ = false := by decide +kernel
-- The library's catalogue has no unit of the tree.
example : (choices.close QuodLibrary.catalogue.records 3).isSome = false := by decide +kernel
-- The pins in another order.
example : ({ deployment with pins := deployment.pins.reverse } : ClosedDeployment).closed
    catalogue.records = false := by decide +kernel

/-- A second use of the tree, under a key of its own. -/
def twice : DeploymentChoices := beside [tree, entries, { tree with key := key% "tree.second" }]

-- It closes, and means nothing: the two uses declare one name twice.
example : closable twice = true := by decide +kernel
example : (catalogue.assembly twice 3).isNone = true := by decide +kernel

/-! ## The instance -/

/-- The opened entry deployed: it has no naturals. -/
def placed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], Programs.verifier⟩

end QuodSchemesTests.OpenedEntry.Instance
