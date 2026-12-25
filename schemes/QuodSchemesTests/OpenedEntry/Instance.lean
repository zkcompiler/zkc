module

import DemonstrandumTests.Support.RestsOn
import QuodSchemesTests.OpenedEntry.Catalogue
import QuodSchemesTests.OpenedEntry.Programs
import Quod.Codec.Instance

/-!
# The opened entry as an instance

The deployment of the opened entry as data: a line at the scheme's purpose with blocks of three
coins, the tree over a hash of its own, under the key of the kind that it commits, and the unit of
the kind. The catalogue with those units (`QuodSchemesTests.OpenedEntry.Catalogue`) gives the
scheme's vocabulary and assembly at it, by computation in the kernel (`meant`), and closing it
writes out a pin for each use (`closes`).

A deployment is refused where its uses are out of order, where two have one key, where a unit of a
commitment stands as the transport, and at a catalogue that has not its units. Closing does not say
that a deployment is that of the scheme: over the library's transport, whose readers serve no
commitment, and with the tree under another key than the kind's, it closes, has a meaning, and the
scheme is not admitted there (`unread`, `elsewhere`). A unit used under two keys is not refused by
closing either. The tree declares its hashes under the key of a use, so two uses of it are two trees
(`trees`); the unit of the kind declares one kind, so used twice it has no meaning (`kinds`), since
a vocabulary declares a name once.
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open Catalogue (catalogue lineUnit treeUnit kindEntry)

/-! The digest that each record has is that of the unit's meaning. -/

#meanings_recorded catalogue

/-- What computes the two hashes of the deployment. -/
def sha : Implementation := .named key% "sha2-256.mgf1"

/-- The use of the line: chunks of one byte. -/
def line : UnitUse := ⟨key% "line", lineUnit.record.name, [1], [sha]⟩

/-- The use of the tree, under the key of the kind: digests of one byte. -/
def tree : UnitUse := ⟨entries.key, treeUnit.record.name, [1], [sha]⟩

/-- The use of the unit of the kind. -/
def kind : UnitUse := ⟨key% "entry_kind", kindEntry.record.name, [], []⟩

/-- The deployment with the given uses beside the line. -/
def beside (uses : List UnitUse) : DeploymentChoices := ⟨0, .line purpose line, uses⟩

def choices : DeploymentChoices := beside [tree, kind]

/-- **The catalogue gives the scheme's model**: its vocabulary, and its assembly. -/
theorem meant : catalogue.assembly choices 3 = some ⟨vocabulary, assembly⟩ := rfl

/-! ## Closing -/

/-- The closed deployment, with the pin of the line, of the tree and of the kind. -/
def deployment : ClosedDeployment where
  choices := choices
  capacity := 3
  pins := [
    ⟨0x8e47754aefd9f911b819b52fa9433d9d6750a42172b9cf735ab477295210cd62,
      lineUnit.record.meaning⟩,
    ⟨0x72882e5bda6bd69738fe8fbbcce4b9a3a2d6814ca01679b65230cae2c6402ea1,
      treeUnit.record.meaning⟩,
    ⟨0xd5c927a57fb36b822df646634cd3dff0c722b4fecadbf9396d661dfce11bebba,
      kindEntry.record.meaning⟩]

/-- The digests of the declarations and of the meanings are those of the catalogue. -/
theorem closes : choices.close catalogue.records 3 = some deployment := by decide +kernel

theorem closed : deployment.closed catalogue.records = true :=
  DeploymentChoices.closed_of_close closes

/-- Whether choices close at the catalogue, at blocks of three coins. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 3).isSome

-- The uses in another order, one key twice, and no answer to what the tree leaves open.
example : closable (beside [kind, tree]) = false := by decide +kernel
example : closable (beside [tree, { kind with key := tree.key }]) = false := by decide +kernel
example : closable (beside [{ tree with implementations := [] }, kind]) = false := by
  decide +kernel
-- The tree as the transport of a line.
example : closable ⟨0, .line purpose tree, [kind]⟩ = false := by decide +kernel
-- The library's units with two of the scheme's three, without the line, the tree or the kind, and
-- with the three.
example : [[treeUnit, kindEntry], [lineUnit, kindEntry], [lineUnit, treeUnit],
    [lineUnit, treeUnit, kindEntry]].map (fun units =>
      (choices.close (QuodLibrary.catalogue ++ units).records 3).isSome) =
        [false, false, false, true] := by decide +kernel
-- The pins in another order.
example : ({ deployment with pins := deployment.pins.reverse } : ClosedDeployment).closed
    catalogue.records = false := by decide +kernel

/-! ## Deployments that close and are not the scheme's -/

/-- Whether the scheme is admitted at what choices mean; none where they mean nothing. -/
def admits (choices : DeploymentChoices) : Option Bool :=
  (catalogue.assembly choices 3).map fun meant => scheme.admitted meant.1 meant.2.deployments

example : admits choices = some true := by decide +kernel

/-- The deployment over the library's transport. -/
def unread : DeploymentChoices :=
  { choices with carrier := .line purpose { line with unit := QuodLibrary.Transport.record.name } }

example : closable unread = true ∧ admits unread = some false := by decide +kernel

/-- The deployment with the tree under a key that is no kind's. -/
def elsewhere : DeploymentChoices := beside [{ tree with key := key% "vectors" }, kind]

example : closable elsewhere = true ∧ admits elsewhere = some false := by decide +kernel

/-- The deployment with a second tree, under a key of its own. -/
def trees : DeploymentChoices := beside [tree, kind, { tree with key := key% "entries_second" }]

example : closable trees = true ∧ (catalogue.assembly trees 3).isSome = true := by decide +kernel

/-- The deployment with the unit of the kind used twice. -/
def kinds : DeploymentChoices := beside [tree, kind, { kind with key := key% "entries_second" }]

example : closable kinds = true ∧ (catalogue.assembly kinds 3).isSome = false := by decide +kernel

/-! ## The instance -/

/-- The opened entry deployed: it has no naturals. -/
def placed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], Programs.verifier⟩

end QuodSchemesTests.OpenedEntry.Instance
