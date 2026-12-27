module

import QuodSchemesTests.OpenedEntry.Programs
import QuodSchemesTests.Support.PrivateCode

/-!
The published verifier of the opened entry, over the line with a commitment, and the private code of
its prover (`QuodSchemesTests.Unmoved`). The wrappers of the commitment declare what the deployment
and the kind of the scheme declare, and so not what the prover mentions. The verifier is the
published one too where the prover asks a hash of the commitment by itself (`leaf`), and where its
witness has a value more (`QuodSchemesTests.OpenedEntry.Types`).

A kind of oracle message is another matter where the protocol declares it: a deployment serves each
kind that a protocol declares, whoever uses it (`kind`). So is a natural of the protocol: the
verifier takes each of them (`natural`).
-/

namespace QuodSchemesTests.OpenedEntry.PrivateCode

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry

theorem unmoved : Unmoved scheme vocabulary assembly.deployments
    Programs.verifier Programs.prover := by
  decide +kernel

/-! ## A hash of the commitment -/

/-- The opened entry whose prover asks the hash of the leaves by itself, of no byte. The published
verifier asks the same operation in the check of its commitment. -/
def asking : CheckedScheme :=
  let leaf := QuodLibrary.HashTree.leafHash entries.key digest
  { scheme with stages := [.mk { Opening.description with
      vocabulary := vocabulary
      signature := performing [leaf.key] Opening.description.signature
      body := .mk [
        .sendOracle 0 entries.key ⟨[], []⟩ 1,
        .coin 1 position, .coin 1 position, .coin 1 target,
        .own 0 (.compute .bytes (.bytes ByteArray.empty)),
        .perform 0 leaf.reply leaf.key ⟨[], []⟩ [0],
        .tell 0 [] [5, 4, 3, 2, 8],
        .shared (.compute unit (.tuple []))] [0, 0, 0] }
      0 [] [] [(accepts.linked, [])] [] []] }

theorem leaf : OfProver asking vocabulary assembly.deployments
    Programs.verifier Programs.prover := by
  decide +kernel

/-! ## A natural more -/

/-- The opened entry whose protocol takes a natural, which the prover alone reads. -/
def counting : CheckedScheme :=
  { scheme with
    stages := [.mk { Opening.description with
      signature := { Opening.description.signature with naturals := 1 }
      body := .mk [
        .own 0 (.compute .nat (.natural (.parameter 0))),
        .sendOracle 0 entries.key ⟨[], []⟩ 2,
        .coin 1 position, .coin 1 position, .coin 1 target,
        .tell 0 [] [3, 2, 1, 0, 7],
        .shared (.compute unit (.tuple []))] [0, 0, 0] }
      0 [] [] [(accepts.linked, [])] [] []]
    relation := match scheme.relation with
      | .mk code naturals families interfaces slots packages =>
        .mk { code with signature := { code.signature with naturals := 1 } }
          naturals families interfaces slots packages
    naturals := [5] }

theorem natural : counting.admitted vocabulary assembly.deployments = true ∧
    another Programs.verifier (counting.verifier vocabulary assembly.deployments) = true := by
  decide +kernel

/-! ## A kind more -/

/-- The kind of the opened entry under another key. Nothing of the scheme mentions it. -/
def otherKind : KindDecl := { entries with key := key% "entries.other" }

/-- The vocabulary of the opened entry with that kind and what a tree declares under its key. -/
def withOther : Vocabulary :=
  let vocabulary := vocabulary
  let tree := QuodLibrary.HashTree.vocabulary otherKind.key digest
  { vocabulary with
    types := vocabulary.types ++ tree.types
    functions := vocabulary.functions ++ tree.functions
    operations := vocabulary.operations ++ tree.operations
    kinds := vocabulary.kinds ++ [otherKind] }

/-- The opened entry whose protocol declares the kind, deployed with other providers too. -/
def providing (others : List ProviderChoice) : CheckedScheme :=
  let scheme := scheme
  { scheme with
    stages := scheme.stages.map fun
      | .mk code naturals sizes types slots packages protocols =>
        .mk { code with vocabulary := { code.vocabulary with
          kinds := code.vocabulary.kinds ++ [otherKind] } }
          naturals sizes types slots packages protocols
    deployment := { scheme.deployment with providers := scheme.deployment.providers ++ others } }

/-- A tree as the provider of the kind. -/
def otherTree : ProviderChoice :=
  ⟨otherKind.key, QuodLibrary.HashTree.commitmentUnit.name, QuodLibrary.HashTree.hashKey⟩

/-- **A kind more in the vocabulary changes nothing, and in the protocol it is served.** Where the
vocabulary alone declares it, the scheme is admitted with the published programs. Where the protocol
does, the scheme is refused without a provider for it, and with one it is admitted, and its
verifier, which opens both kinds, is another program. -/
theorem kind :
    let deployments := assembly.deployments
    (scheme.admitted withOther deployments = true ∧
        scheme.verifier withOther deployments = some Programs.verifier ∧
        scheme.prover withOther deployments = some Programs.prover) ∧
      (providing []).admitted withOther deployments = false ∧
      (providing [otherTree]).admitted withOther deployments = true ∧
      another Programs.verifier
        ((providing [otherTree]).verifier withOther deployments) = true := by
  decide +kernel

end QuodSchemesTests.OpenedEntry.PrivateCode
