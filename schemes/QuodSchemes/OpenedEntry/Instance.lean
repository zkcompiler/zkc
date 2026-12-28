module

public import Demonstrandum.Statement.Published
public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
public import QuodSchemes.OpenedEntry.Generated
public import QuodSchemes.OpenedEntry.Installation
public import QuodSchemes.OpenedEntry.Relation
public import QuodSchemes.Record
import QuodLibrary.Transport.Chosen
import QuodSchemes.Record.Instance

/-!
# The opened entry as an instance

The text says the scheme as one record (`Entry.scheme`). At the library's catalogue, with what makes
provers beside it, the record makes the instance `deployed` and the prover (`made`). The instance is
the deployment that the text chooses, closed at blocks of three coins, which is `deployment`, with
the generated verifier. The scheme has no naturals, so there is one.

The catalogue places the transport and the tree (`units`). What it means by the choices is the
scheme's assembly (`meant`), and what it makes of them is the deployment that the goals of the
scheme are stated at (`overLine_chosen`). So the two programs are the ones that the games run there,
at the types of the claim and of the witness (`programs`): that is so of every record over the line
(`Quod.Datum.Scheme.prover_of_made`).

The scheme's relation computes that the claim is true and each of the four naturals is zero
(`computes`). It is said of the claim and the witness alone: that the tree says its digests in a
primitive type of the deployment is in no statement. This module names no digest, so it builds where
a program is another than the one whose digest is published (`QuodSchemes.OpenedEntry.Published`).
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- The deployment closed at the library's catalogue, at blocks of three coins. -/
def deployment : ClosedDeployment :=
  (choices.close QuodLibrary.catalogue.records 3).get (by decide +kernel)

/-- **The instance**: the scheme has no naturals. -/
def deployed : Quod.Datum.Instance := ⟨languageVersion, deployment, [], verifierCode⟩

/-- What the deployment places: the transport and the tree. -/
def units : List PlacedUnit :=
  (choices.all.mapM (QuodLibrary.catalogue.place 3)).get (by decide +kernel)

end

public section

/-- **The record of the text makes the instance and the prover.** -/
theorem made : Entry.scheme.made [] QuodLibrary.catalogue QuodLibrary.provers =
    some (deployed, proverCode) := by
  decide +kernel

theorem together : PlacedUnit.Together choices.kinds units := .of_found (by decide +kernel)

/-- **What the choices mean**, at blocks of three coins, is the scheme's assembly. -/
theorem meant : QuodLibrary.catalogue.assembly choices 3 = some ⟨vocabulary, assembly⟩ :=
  Catalogue.assembly_of_together (placed := units) rfl together (services := assembly.services) rfl
    (PlacedUnit.sampling_eq together plain sampling) assembly_valid

/-- The scheme's vocabulary is what the two units declare together. -/
theorem vocabulary_placed : PlacedUnit.vocabulary choices.kinds units = vocabulary := by
  decide +kernel

/-- **The deployment that the goals are stated at is the one that the text chooses**: what the
library's catalogue makes of the choices at blocks of three coins. -/
theorem overLine_chosen :
    QuodLibrary.catalogue.deployment QuodLibrary.provers choices 3 = overLine := by
  rw [overLine, ← vocabulary_placed]
  exact QuodLibrary.Transport.deployment_of_commitments rfl rfl (transport := lineUse) rfl rfl rfl
    (Option.some_get _).symm rfl (List.cons_ne_nil _ _)

/-- **The generated verifier and prover** of the scheme: a Boolean claim, the bytes of a proof, and
the vector as the witness. -/
theorem programs : scheme.GeneratedProver vocabulary overLine verifierCode proverCode
    ⟨.bool, .bytes, vector.eval [] [] []⟩ :=
  overLine_chosen ▸ Scheme.prover_of_made rfl made meant rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- **The scheme's relation computes** that the claim is true and each of the four naturals is
zero. -/
theorem computes : Computes assembly.model.interpretation scheme.relation scheme.naturals
    (types := plainCarriers) (claim := .bool) (witness := .sequence 4 fun _ => .nat)
    fun claim (entries : Fin 4 → Nat) => claim = true ∧ ∀ place, entries place = 0 :=
  ⟨trivial, fun _ => trivial, Relation.relates_iff⟩

end

end QuodSchemes.OpenedEntry
