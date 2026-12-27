module

public import QuodLibrary.Clear.Datum
public import QuodLibrary.Flat.Datum
public import QuodLibrary.HashTree.Datum
public import QuodLibrary.Transport.Opening.Datum
import Quod.Datum.Equality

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
and refused with an argument, and both wrappers pass their checks there. A unit is given what the
kind mentions: the code at a kind of words declares the words and no other type.

Two trees of 16 and of 32 bytes are two uses in one vocabulary: each declares the type of its
digests and the tree's hashes under its own key, the vocabulary is one of units and both packages
pass their checks. Under one key the two declare each twice and the vocabulary is refused.

The items of a kind may be digests that another use says: two kinds, each of the digests of the
other's tree, are both served. A kind of the digests of its own tree is not.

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

/-- The three kinds. -/
def kinds : List KindDecl := [maskKind, fifthKind, layerKind]

/-- The flat hash and the tree at the key of each of the three, at digests of 32 bytes. -/
def hashes : List UnitData :=
  kinds.flatMap fun kind => [Flat.declarations kind.key 32, HashTree.declarations kind.key 32]

/-- What these declare together beside the kinds. -/
def exampleVocabulary : Vocabulary := UnitData.vocabulary kinds hashes

example : UnitData.together kinds hashes = true := by decide +kernel

/-- The kind has a layout that fits, and the tree's code at it serves the kind. -/
def treeServes (kind : KindDecl) : Bool :=
  match HashTree.shape? kind with
  | some layout =>
    layout.fits && (HashTree.code kind.key 0 32 [] kind layout).serves exampleVocabulary kind
  | none => false

example : treeServes layerKind = true := by decide +kernel
example : treeServes fifthKind = true := by decide +kernel
example : treeServes maskKind = true := by decide +kernel
example : (HashTree.shape? (vectorKind key% "three" 1
    ((Size.parameter 0).mul (.literal 3)))).isNone = true := by decide +kernel
example : (Flat.code layerKind.key 0 32 [] [] layerKind).serves exampleVocabulary layerKind =
    true := by
  decide +kernel
example : [layerKind, fifthKind, maskKind].map (fun kind =>
    (Clear.code [] [] kind).serves exampleVocabulary kind) = [true, true, true] := by
  decide +kernel
example : (Flat.code maskKind.key 0 32 [] [] maskKind).serves exampleVocabulary maskKind =
    true := by
  decide +kernel

/-! ## The packages and the wrappers at two commitments and three kinds -/

/-- The mask flat, the two families of vectors by trees; `m` is a natural of two of the kinds. -/
def exampleUses : List Use :=
  let tree (kind : KindDecl) : List Use :=
    (HashTree.shape? kind).toList.map fun layout =>
      ⟨kind, HashTree.code kind.key 0 32 [] kind layout⟩
  ⟨maskKind, Flat.code maskKind.key 0 32 [] [] maskKind⟩ :: tree fifthKind ++ tree layerKind

/-- The vocabulary of the example with the line's declarations. -/
def lineVocabulary : Vocabulary := UnitData.vocabulary kinds (declarations 32 4 :: hashes)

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
    (HashTree.code layerKind.key 0 32 [] layerKind layout).serves exampleVocabulary layerKind) =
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
    holds := [(maskKind.key, (Flat.names maskKind.key).said), (maskKind.key, .bool)] } = true := by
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

/-! ## What a unit is given -/

/-- Vectors of three words. -/
def wordKind : KindDecl where
  key := key% "words"
  statics := ⟨0, []⟩
  payload := .sequence (.primitive key% "word") (.literal 3)
  index := .bounded (.literal 3)
  answer := .primitive key% "word"
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 3], [.primitive key% "word"]⟩

/-- A vocabulary with the kind, its words, types of the keys given and the flat hash. -/
def withWords (others : List Key) : Vocabulary :=
  { Flat.space wordKind.key 32 (⟨key% "word", true⟩ :: others.map (⟨·, true⟩)) [] with
    kinds := [wordKind] }

/-- The uses of the kind in such a vocabulary by the flat hash. -/
def wordUses (others : List Key) : Option (List Use) :=
  uses? units (withWords others) 0 [⟨wordKind.key, key% "flat", [32]⟩]

/-- All that a use is made of. -/
def parts (use : Use) : KindDecl × Vocabulary × List Ty × List Resolved :=
  (use.kind, use.code.vocabulary,
    [use.code.setup, use.code.com, use.code.evidence, use.code.kept],
    [use.code.check, use.code.commit, use.code.present])

-- The code declares the words, which the kind mentions, beside the unit's digests, and not the type
-- that the kind does not mention.
example : (withWords [key% "other"]).check = .ok () := by decide +kernel
example : (wordUses []).map (·.map (·.code.vocabulary.types.map (·.key))) =
    some [[key% "word", (Flat.names wordKind.key).type]] := by decide +kernel
example : (wordUses [key% "other"]).map (·.map parts) = (wordUses []).map (·.map parts) := by
  decide +kernel

/-! ## Two trees of two widths -/

/-- The fifths by a tree of 16 bytes and the layers by a tree of 32, in one vocabulary: the two
uses of the tree declare its hashes and its digests under their own keys. -/
def twoWidths : Vocabulary :=
  UnitData.vocabulary [fifthKind, layerKind]
    [HashTree.declarations fifthKind.key 16, HashTree.declarations layerKind.key 32]

/-- The two trees chosen at their widths. -/
def twoTrees : Option (List Use) :=
  uses? units twoWidths 0 [⟨key% "fifths", key% "tree", [16]⟩, ⟨key% "codeword", key% "tree", [32]⟩]

-- The vocabulary is one of units; the two trees are chosen, and both packages pass the language's
-- checks at them.
example : twoWidths.check = .ok () := by decide +kernel
example : twoTrees.map (·.length) = some 2 := by decide +kernel
example : twoTrees.any (fun uses => (checkingPackage twoWidths uses).check.isOk &&
    (committingPackage twoWidths uses).check.isOk) = true := by decide +kernel
/-- What two trees of two widths under one key declare together: each type, function and hash
twice. -/
def oneKey : Vocabulary :=
  UnitData.vocabulary [fifthKind, layerKind]
    [HashTree.declarations key% "tree" 16, HashTree.declarations key% "tree" 32]

-- The control: the equal keys stand side by side, and the vocabulary is refused for their order.
-- Each of the three lists is refused by itself.
example : [oneKey, { twoWidths with types := oneKey.types },
      { twoWidths with functions := oneKey.functions },
      { twoWidths with operations := oneKey.operations }].map (·.check) =
    [.error (.order "types"), .error (.order "types"), .error (.order "functions"),
      .error (.order "operations")] := by decide +kernel

/-! ## Digests as the items of a kind -/

/-- A kind of three digests that the tree at a key says. -/
def digestKind (key tree : Key) : KindDecl :=
  { vectorKind key 0 (.literal 3) with
    payload := .sequence (HashTree.names tree).said (.literal 3)
    answer := (HashTree.names tree).said
    readArgs := ⟨[.literal 3], [(HashTree.names tree).said]⟩ }

/-- Some kinds with a tree of 32 bytes at the key of each. -/
def withTrees (kinds : List KindDecl) : Vocabulary :=
  UnitData.vocabulary kinds (kinds.map (HashTree.declarations ·.key 32))

/-- Whether these make a vocabulary of units, and whether both packages pass the language's checks
at the trees; none where a tree does not serve its kind. -/
def treesServe (kinds : List KindDecl) : Bool × Option Bool :=
  ((withTrees kinds).check.isOk,
    (uses? units (withTrees kinds) 0 (kinds.map (⟨·.key, key% "tree", [32]⟩))).map fun uses =>
      (checkingPackage (withTrees kinds) uses).check.isOk &&
        (committingPackage (withTrees kinds) uses).check.isOk)

/-- **Two kinds, each of the digests of the other's tree, are served**, and a kind of the digests of
its own tree is not: the code of its commitment would declare the type of a digest twice. -/
theorem trees_of_digests :
    [[digestKind key% "left" key% "right", digestKind key% "right" key% "left"],
      [digestKind key% "left" key% "left"]].map treesServe = [(true, some true), (true, none)] := by
  decide +kernel

end

end QuodLibraryTests.Commitment.Datum
