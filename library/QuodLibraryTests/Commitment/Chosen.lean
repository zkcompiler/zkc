module

public import QuodLibrary.Provers
public import QuodLibraryTests.Commitment.Datum
import Quod.Datum.Equality

/-! The choice of a unit for each kind, at the catalogue of the library and what a prover runs of
its units.

The kinds are those of `QuodLibraryTests.Commitment.Datum`. Four of the eight deployments of the
three kinds by the tree and the flat hash are taken, and one with a unit that is not there or with a
wrong number of arguments is refused. The payload in the clear is chosen beside two trees and
refused with an argument, and both wrappers pass their checks there. A unit is given what the
kind mentions: the code at a kind of words declares the words and no other type.

Two trees of 16 and of 32 bytes are two uses in one vocabulary: each declares the type of its
digests and the tree's hashes under its own key, the vocabulary is one of units and both packages
pass their checks. Under one key the two declare each twice and the vocabulary is refused.

The items of a kind may be digests that another use says: two kinds, each of the digests of the
other's tree, are both served. A kind of the digests of its own tree is not. -/

namespace QuodLibraryTests.Commitment.Chosen

open Quod.Datum Demonstrandum QuodLibrary QuodLibrary.Transport QuodLibrary.Commitment
open QuodLibraryTests.Commitment.Datum (vectorKind maskKind fifthKind layerKind exampleVocabulary
  exampleUses lineVocabulary verifierChecks senderChecks)

@[expose] public section

/-! ## The choice of a unit for each kind -/

/-- Choices that commit to some kinds, in the first format. What carries the proof is not read
here. -/
def choices (commitments : List CommitmentUse) : DeploymentChoices :=
  ⟨0, .channel, commitments, []⟩

/-- The uses that the library's units give for commitments in a vocabulary, each with what a prover
runs of the unit. -/
def chosen (vocabulary : Vocabulary) (commitments : List CommitmentUse)
    (provers : Provers := QuodLibrary.provers) : Option (List CommittingUse) :=
  catalogue.committingUses provers vocabulary (choices commitments) 4

/-- The commitment to a kind by a tree, at the bytes of a digest. -/
def byTree (kind : KindDecl) (width : Nat) : CommitmentUse :=
  ⟨kind, HashTree.record.name, [width], []⟩

/-- The uses of the example at a unit for each of the mask, the fifths and the layers, each
with the width 32. -/
def choose (mask fifths codeword : UnitName) : Option (List CommittingUse) :=
  chosen exampleVocabulary
    [⟨maskKind, mask, [32], []⟩, ⟨fifthKind, fifths, [32], []⟩, ⟨layerKind, codeword, [32], []⟩]

/-- The mask by the flat hash and the two vectors by trees. -/
def mixed : List CommitmentUse :=
  [⟨maskKind, Flat.record.name, [32], []⟩, byTree fifthKind 32, byTree layerKind 32]

-- Any unit at any kind: four of the eight deployments of the same three kinds.
example : let tree := HashTree.record.name
    let flat := Flat.record.name
    [choose flat tree tree, choose tree tree flat, choose flat flat flat, choose tree tree tree].map
      Option.isSome = [true, true, true, true] := by decide +kernel
-- The uses are those of the example, in its vocabulary.
example : chosen exampleVocabulary mixed = some exampleUses := by rfl
-- Refused: a unit that is not there; a version that is not there; a wrong number of arguments; a
-- kind that the vocabulary does not declare.
example : [choose Flat.record.name HashTree.record.name ⟨key% "absent", 1⟩,
    choose { Flat.record.name with version := 2 } HashTree.record.name HashTree.record.name,
    chosen exampleVocabulary [⟨maskKind, Flat.record.name, [], []⟩, byTree fifthKind 32],
    chosen exampleVocabulary [byTree { maskKind with key := key% "other" } 32]].map
      Option.isSome = List.replicate 4 false := by decide +kernel
-- Refused of a prover alone: the uses are those that a verifier has, and nothing makes what a
-- prover runs of the flat hash.
example : (catalogue.uses exampleVocabulary (choices mixed) 4).isSome = true ∧
    (chosen exampleVocabulary mixed [HashTree.proving]).isSome = false := by decide +kernel

/-! ## The payload in the clear beside two trees -/

/-- The three kinds of the example with the first in the clear and two trees. -/
def clearUses : Option (List CommittingUse) :=
  chosen exampleVocabulary
    [⟨maskKind, Clear.record.name, [], []⟩, byTree fifthKind 32, byTree layerKind 32]

-- Chosen beside two trees; refused with an argument that the unit does not take.
example : [clearUses, choose Clear.record.name HashTree.record.name HashTree.record.name].map
    Option.isSome = [true, false] := by decide +kernel

-- The wrappers at the payload in the clear beside two trees.
example : clearUses.any (fun uses => verifierChecks lineVocabulary (checkedUses uses) &&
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
def wordUses (others : List Key) : Option (List CommittingUse) :=
  chosen (withWords others) [⟨wordKind, Flat.record.name, [32], []⟩]

/-- All that a use is made of. -/
def parts (use : CommittingUse) : KindDecl × Vocabulary × List Ty × List Resolved :=
  (use.kind, use.code.vocabulary,
    [use.code.setup, use.code.com, use.code.evidence, use.committing.kept],
    [use.code.check, use.committing.commit, use.committing.present])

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
def twoTrees : Option (List CommittingUse) :=
  chosen twoWidths [byTree fifthKind 16, byTree layerKind 32]

-- The vocabulary is one of units; the two trees are chosen, and both packages pass the language's
-- checks at them.
example : twoWidths.check = .ok () := by decide +kernel
example : twoTrees.map (·.length) = some 2 := by decide +kernel
example : twoTrees.any (fun uses => (checkingPackage twoWidths (checkedUses uses)).check.isOk &&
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
    (chosen (withTrees kinds) (kinds.map (byTree · 32))).map fun uses =>
      (checkingPackage (withTrees kinds) (checkedUses uses)).check.isOk &&
        (committingPackage (withTrees kinds) uses).check.isOk)

/-- **Two kinds, each of the digests of the other's tree, are served**, and a kind of the digests of
its own tree is not: the code of its commitment would declare the type of a digest twice. -/
theorem trees_of_digests :
    [[digestKind key% "left" key% "right", digestKind key% "right" key% "left"],
      [digestKind key% "left" key% "left"]].map treesServe = [(true, some true), (true, none)] := by
  decide +kernel

end

end QuodLibraryTests.Commitment.Chosen
