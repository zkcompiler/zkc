module

public import QuodLibrary.Clear.Datum
public import QuodLibrary.Flat.Datum
public import QuodLibrary.Transport.Opening.Datum

/-! The commitments of three kinds, the packages that keep them, the two wrappers and the choice
of a unit for each kind, checked.

The kinds are those of the example `halving`, a mask of four entries and two families of vectors
over a natural `m`: a layer of `2 ^ (m + 1)` entries and one of `5 * 2 ^ m`, whose length is no
power of two. The tree serves the three; the flat hash and the payload in the clear serve each
of them. At the mask flat and the two vectors by trees, both packages and both wrappers pass the
language's checks, and so they do with no use, where the wrappers are those of the line alone.

The choice of a unit: four of the eight deployments of the three kinds by the tree and the flat
hash are taken, and a deployment with a kind that has no choice, with a unit that is not there or
with a wrong number of arguments is refused. The payload in the clear is chosen beside two trees
and refused with an argument, and both wrappers pass their checks there.

The controls: the code of a tree at the layout of one length does not serve a kind of another; a
package is refused whose bodies hold a kind that it does not declare held, that declares another
type held, that holds the kind twice, or whose state holds a handle; and the slot of the decision
does not take a decision that hears by itself. -/

namespace QuodLibraryTests.Commitment.Datum

open Quod.Datum QuodLibrary QuodLibrary.Transport QuodLibrary.Commitment

@[expose] public section

/-! ## The kinds of the example `halving` and a kind of layers -/

/-- A kind of vectors of naturals below 97 at a length over the kind's naturals. -/
def vectorKind (key : Key) (naturals : Nat) (length : Size) : KindDecl :=
  { key, statics := ⟨naturals, []⟩, payload := .sequence (.bounded (.literal 97)) length,
    index := .bounded length, answer := .bounded (.literal 97), read := Core.sequenceItem.key,
    readArgs := ⟨[length], [.bounded (.literal 97)]⟩ }

/-- Layers of `2 ^ (m + 1)` entries, `m` the kind's natural. -/
def layerKind : KindDecl :=
  vectorKind key% "codeword" 1 (Size.two ((Size.parameter 0).add (.literal 1)))
/-- A length that is no power of two: `5 * 2 ^ m`. -/
def fifthKind : KindDecl :=
  vectorKind key% "fifths" 1 ((Size.literal 5).mul (Size.two (.parameter 0)))
/-- A mask of four entries. -/
def maskKind : KindDecl := vectorKind key% "mask" 0 (.literal 4)

/-- A vocabulary with the two hashes and the kinds. -/
def exampleVocabulary : Vocabulary :=
  { types := [], functions := [],
    operations := [Flat.payloadHash 32, HashTree.leafHash 32, HashTree.nodeHash 32],
    kinds := [maskKind, fifthKind, layerKind] }

/-- The kind has a layout that fits, and the tree's code at it serves the kind. -/
def treeServes (kind : KindDecl) : Bool :=
  match HashTree.shape? kind with
  | some layout =>
    layout.fits && (HashTree.code 0 32 [] kind layout).serves exampleVocabulary kind
  | none => false

example : treeServes layerKind = true := by decide +kernel
example : treeServes fifthKind = true := by decide +kernel
example : treeServes maskKind = true := by decide +kernel
example : (HashTree.shape? (vectorKind key% "three" 1
    ((Size.parameter 0).mul (.literal 3)))).isNone = true := by decide +kernel
example : (Flat.code 0 32 [] [] layerKind).serves exampleVocabulary layerKind = true := by
  decide +kernel
example : [layerKind, fifthKind, maskKind].map (fun kind =>
    (Clear.code [] [] kind).serves exampleVocabulary kind) = [true, true, true] := by
  decide +kernel
example : (Flat.code 0 32 [] [] maskKind).serves exampleVocabulary maskKind = true := by
  decide +kernel

/-! ## The packages and the wrappers at two commitments and three kinds -/

/-- The mask flat, the two families of vectors by trees; `m` is a natural of two of the kinds. -/
def exampleUses : List Use :=
  let tree (kind : KindDecl) : List Use :=
    (HashTree.shape? kind).toList.map fun layout => ⟨kind, HashTree.code 0 32 [] kind layout⟩
  ⟨maskKind, Flat.code 0 32 [] [] maskKind⟩ :: tree fifthKind ++ tree layerKind

/-- The vocabulary of the example with the line's declarations. -/
def lineVocabulary : Vocabulary :=
  { exampleVocabulary with
    functions := [slot, chunked]
    operations := [Flat.payloadHash 32, hash 32 4, HashTree.leafHash 32,
      HashTree.nodeHash 32] }

/-- The verifier's wrapper at a list of uses. -/
def verifierOf (vocabulary : Vocabulary) (uses : List Use) : Def :=
  verifierDef vocabulary (uses.map (·.kind)) (setupsType uses)
    (checkingPackage vocabulary uses).signature ByteArray.empty 0 32 4

/-- The sender's wrapper at a list of uses, with the operations that its program asks inside. -/
def senderOf (vocabulary : Vocabulary) (uses : List Use) (local_ : List OperationKey := []) :
    Def :=
  senderDef vocabulary (uses.map (·.kind)) (setupsType uses) local_
    (committingPackage vocabulary uses).signature ByteArray.empty 0 32 4

/-- The package and the wrapper of the verifier pass the language's checks. -/
def verifierChecks (vocabulary : Vocabulary) (uses : List Use) : Bool :=
  (checkingPackage vocabulary uses).check.isOk && (verifierOf vocabulary uses).check.isOk

/-- The package and the wrapper of the sender pass the language's checks. -/
def senderChecks (vocabulary : Vocabulary) (uses : List Use) : Bool :=
  (committingPackage vocabulary uses).check.isOk && (senderOf vocabulary uses).check.isOk

example : exampleUses.length = 3 := by decide +kernel
example : (checkingPackage lineVocabulary exampleUses).check = .ok () := by decide +kernel
example : (committingPackage lineVocabulary exampleUses).check = .ok () := by decide +kernel
example : verifierChecks lineVocabulary exampleUses = true := by decide +kernel
example : senderChecks lineVocabulary exampleUses = true := by decide +kernel
-- With no use the packages hold nothing and the wrappers are those of the line alone.
example : verifierChecks (vocabulary 32 4) [] = true := by decide +kernel
example : senderChecks (vocabulary 32 4) [] = true := by decide +kernel

/-! ## The choice of a unit for each kind -/

/-- The tree and the flat hash. -/
def units : List CommitmentUnit := [HashTree.commitmentUnit, Flat.commitmentUnit]

/-- The uses of the example at a unit for each of the mask, the fifths and the layers, each
with the width 32. -/
def choose (mask fifths codeword : Key) : Option (List Use) :=
  uses? units exampleVocabulary 0
    [⟨key% "mask", mask, [32]⟩, ⟨key% "fifths", fifths, [32]⟩, ⟨key% "codeword", codeword, [32]⟩]

-- Any unit at any kind: four of the eight deployments of the same three kinds.
example : [choose key% "flat" key% "tree" key% "tree", choose key% "tree" key% "tree" key% "flat",
    choose key% "flat" key% "flat" key% "flat", choose key% "tree" key% "tree" key% "tree"].map
      Option.isSome = [true, true, true, true] := by decide +kernel
-- Refused: a kind with no choice; a unit that is not there; a wrong number of arguments.
example : [uses? units exampleVocabulary 0 [⟨key% "mask", key% "flat", [32]⟩],
    choose key% "flat" key% "tree" key% "absent",
    uses? units exampleVocabulary 0 [⟨key% "mask", key% "flat", []⟩,
      ⟨key% "fifths", key% "tree", [32]⟩, ⟨key% "codeword", key% "tree", [32]⟩]].map
      Option.isSome = [false, false, false] := by
  decide +kernel

/-! ## What the checks refuse -/

-- The layout of one length in the code of a kind of another.
example : ((HashTree.shape? fifthKind).map fun layout =>
    (HashTree.code 0 32 [] layerKind layout).serves exampleVocabulary layerKind) =
      some false := by
  decide +kernel

/-- The first use of the example alone: the mask, flat. -/
def maskUse : List Use := exampleUses.take 1

/-- The package does not pass the language's checks. -/
def refused (package : Package) : Bool := match package.check with
  | .ok _ => false
  | .error _ => true

-- A package whose bodies hold a kind and which does not declare it (they are then read as bodies
-- that hold nothing, and make no handle); one that declares another type held; one that holds the
-- kind twice; one whose state holds a handle.
example : refused { checkingPackage lineVocabulary maskUse with holds := [] } = true := by
  decide +kernel
example : refused { checkingPackage lineVocabulary maskUse with
    holds := [(maskKind.key, .bool)] } = true := by decide +kernel
example : refused { checkingPackage lineVocabulary maskUse with
    holds := [(maskKind.key, HashTree.digest 32), (maskKind.key, .bool)] } = true := by
  decide +kernel
example : refused { checkingPackage lineVocabulary maskUse with
    state := .handle maskKind.key [] [] } = true := by decide +kernel
-- The decision that would hear by itself is no decision of the wrapper: its slot has queries only.
example : (Signature.fills
    ⟨0, [QuodLibrary.Transport.claim, QuodLibrary.Transport.transcript],
      QuodLibrary.Transport.output, [Core.receive.key]⟩
    ⟨0, [QuodLibrary.Transport.claim, QuodLibrary.Transport.transcript],
      QuodLibrary.Transport.output, keysOf .query [maskKind]⟩) = false := by decide +kernel

/-! ## The payload in the clear beside two trees -/

/-- The three kinds of the example with the first in the clear and two trees. -/
def clearUses : Option (List Use) :=
  uses? (Clear.commitmentUnit :: units) exampleVocabulary 0
    [⟨key% "mask", key% "clear", []⟩, ⟨key% "fifths", key% "tree", [32]⟩,
      ⟨key% "codeword", key% "tree", [32]⟩]

-- Chosen beside two trees; refused with an argument that the unit does not take.
example : [clearUses, uses? (Clear.commitmentUnit :: units) exampleVocabulary 0
    [⟨key% "mask", key% "clear", [32]⟩, ⟨key% "fifths", key% "tree", [32]⟩,
      ⟨key% "codeword", key% "tree", [32]⟩]].map Option.isSome = [true, false] := by
  decide +kernel

-- The wrappers at the payload in the clear beside two trees.
example : clearUses.any (fun uses => verifierChecks lineVocabulary uses &&
    senderChecks lineVocabulary uses) = true := by decide +kernel

end

end QuodLibraryTests.Commitment.Datum
