module

public import QuodLibraryTests.Provider.InHand
public import QuodLibrary.Provider.Compared

/-!
# The comparison of the tree test's verifier in hand with the compiled interaction

The instance of `QuodLibrary.Provider.CommitmentShare.reads` at the table of the line's hash and
the tree's hash (`lawTable`), at the tree's share at the pair and at the verifier in hand of the
tree's test: at every proof, every pair of caches, every line that writes the tagged cell at the
root of the verifier in hand, any count of openings for a label and any prover's side, the
verifier in hand accepts at most as often as the compiled interaction of the tree's provider
over the hearing of wire messages is accepted. Its premises are met there by what the tests
before it give: the table is valid and supplies the line's unit, the pair is a kind of fixed
vectors, the verifier in hand and the test's hearer are checked, the hearer makes no handle,
and the claim is of data. The coins are drawn by the table's uniform sampler (`lawCoins`).

The law of the tree's provider at that verifier, from its positional reading alone
(`QuodLibrary.Provider.CommitmentShare.lawOfReading`): given the reading, the law's two parts
are it and the comparison.

The typed lookup answers only below the count of a state that counts its handles
(`QuodLibrary.Provider.stateAnswer_lt`), at the state of one handle with two openings; the
control is a state whose count is none and that holds a commitment with openings, where the
lookup answers at a name that is not below the count.

The lists of a function over positions: the first result and the loop of a list that holds
nothing from a count on are those of the positions below the count; the controls are lists that
hold something past the count.
-/

namespace QuodLibraryTests.Provider.Compared

open Quod.Datum Quod.Datum.Binders Demonstrandum QuodLibrary.Tree QuodLibrary.Provider
open QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Tree.Provider QuodLibraryTests.Provider.Line
open QuodLibraryTests.Provider.Answers QuodLibraryTests.Provider.Receipt
open QuodLibraryTests.Provider.Handlers QuodLibraryTests.Provider.Hearing
open QuodLibraryTests.Provider.InHand

public section

attribute [local instance] lawCoins

-- The comparison at the tree's share and the verifier in hand of the tree's test: the verifier
-- accepts at most as often as the compiled interaction of the tree's provider, at any prover's
-- side, over the hearing of wire messages.
noncomputable example
    (prover : Hashed.Prover (Asked 1) (Digest 1) (List UInt8) OracleLabel
      (QueryPosition lawTable.library.interpretation) _
      (CoinOf lawTable.library.interpretation))
    (line : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray)
    (writes : line.write = taggedLine L (providerRoot pairCode [] 0 1 1 1 2 stage hearer
      QuodLibraryTests.Tree.Provider.decision pair .nat 2) 0 [] stated)
    (most : OracleLabel → Nat) (ratio : ENNReal) (within : SlotsWithin lawTable ratio)
    (submitted : ElAll L.carrier [.bytes, stated, .bytes])
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    Pr{let accepted ← ((accepts <$> lawTable.model.runs inHand []
        (encodeAll L.carrier _ submitted)).run' (lawTable.state lineCache hashCache))}[
          accepted = true] ≤
      Pr{let accepted ← (((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider
          prover).wireAccepts most
        (taggedNames lawTable 0 hearer QuodLibraryTests.Tree.Provider.decision [] stated)
        (taggedWire lawTable ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
          (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
            ⟨pair.key, [], []⟩) 0
          (hearingUnder pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) stage hearer
            (receiptOf pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) 1 2 pair) 1 2)
          (verdictUnder pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) stage
            (decidingUnder pairCode (Deployment.codeVocabulary
                QuodLibraryTests.Tree.Provider.decision) stage
              QuodLibraryTests.Tree.Provider.decision
              (answersOf pairCode (Deployment.codeVocabulary
                QuodLibraryTests.Tree.Provider.decision) 1 2 pair .nat 2) 1 2)
            1 2) [] stated) line
        (lineSlots lawTable ratio within) (Asked 1 →ₒ Digest 1).randomOracle
        (taggedRead L stated submitted) lineCache hashCache)}[accepted = true] :=
  pairShare.reads prover lawTableValid lawHash rfl (List.Mem.head _) [] 0 1 2 stage hearer
    QuodLibraryTests.Tree.Provider.decision .nat 2 pairShaped inHand inHand_some inHand_checked
    hearer_checked hearer_plain [] rfl stated rfl rfl line writes most ratio within submitted
    lineCache hashCache

-- The law of the tree's provider at the verifier in hand of the tree's test, from its positional
-- reading alone: the comparison is the one above, at the count of two openings of the pair.
noncomputable example
    (prover : Hashed.Prover (Asked 1) (Digest 1) (List UInt8) OracleLabel
      (QueryPosition lawTable.library.interpretation) _
      (CoinOf lawTable.library.interpretation))
    (line : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray)
    (writes : line.write = taggedLine L (providerRoot pairCode [] 0 1 1 1 2 stage hearer
      QuodLibraryTests.Tree.Provider.decision pair .nat 2) 0 [] stated)
    (reading : PositionalReading
      (wireHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
          ⟨pair.key, [], []⟩) 0
        (hearingUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage hearer
          (receiptOf pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) 1 2 pair) 1 2)
        (verdictUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage
          (decidingUnder pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) stage
            QuodLibraryTests.Tree.Provider.decision
            (answersOf pairCode (Deployment.codeVocabulary
              QuodLibraryTests.Tree.Provider.decision) 1 2 pair .nat 2) 1 2)
          1 2) [] stated)
      (compiledHearing lawTable
        ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
        (openingsAt ⟨pair.key, [], []⟩ 2) 0 hearer QuodLibraryTests.Tree.Provider.decision []
        stated)) :
    ProviderCodeLaw lawTable ((treeChecking (chunkOpenings 1) (treeLayout L 0)).provider prover)
      (QuodLibrary.Provider.heardBack L pairShare.comBack pairShare.openedBack
        ⟨pair.key, [], []⟩)
      (openingsAt ⟨pair.key, [], []⟩ 2) 0 hearer QuodLibraryTests.Tree.Provider.decision
      (hearingUnder pairCode (Deployment.codeVocabulary
          QuodLibraryTests.Tree.Provider.decision) stage hearer
        (receiptOf pairCode (Deployment.codeVocabulary
          QuodLibraryTests.Tree.Provider.decision) 1 2 pair) 1 2)
      (verdictUnder pairCode (Deployment.codeVocabulary
          QuodLibraryTests.Tree.Provider.decision) stage
        (decidingUnder pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) stage
          QuodLibraryTests.Tree.Provider.decision
          (answersOf pairCode (Deployment.codeVocabulary
            QuodLibraryTests.Tree.Provider.decision) 1 2 pair .nat 2) 1 2)
        1 2) inHand [] stated line :=
  pairShare.lawOfReading prover lawTableValid lawHash rfl (List.Mem.head _) [] 0 1 2 stage
    hearer QuodLibraryTests.Tree.Provider.decision .nat 2 pairShaped inHand inHand_some
    inHand_checked hearer_checked hearer_plain [] rfl stated rfl rfl line writes reading

-- The typed lookup at the state of one handle with two openings answers only below its count.
example {name asked : Nat} {answer : El L.carrier .nat}
    (looked : stateAnswer agree (stateFilled oneMade twoOpenings) name asked = some answer) :
    name < natOf (firstOf (itemsOf (stateFilled oneMade twoOpenings))) :=
  stateAnswer_lt agree _ (oneMade_counted.filled twoOpenings).1 looked

/-- A state whose count is none and that holds a commitment with openings at each name. -/
@[expose] def uncounted : State :=
  ((0 : Nat), (fun _ => writeOption (some (root 7))),
    (fun _ => heard (opened 0 10) (opened 0 11)), ())

-- Control of the count: the state does not count its handles, and the lookup answers at a name
-- that is not below its count.
example : ¬ Counted uncounted := fun counted =>
  Nat.not_lt_zero 0 ((counted.2 0).mp (by decide))
example : stateAnswer agree uncounted 0 0 = some (10 : Nat) := rfl
example : ¬ 0 < natOf (firstOf (itemsOf uncounted)) := by decide

/-- Three positions that hold a result at the first only. -/
@[expose] def firstOnly : Fin 3 → Option Nat := fun place => if place.val = 0 then some 3 else none

/-- Two positions that hold a result at the second only. -/
@[expose] def secondOnly : Fin 2 → Option Nat := fun place => if place.val = 1 then some 3 else none

-- A list that holds nothing from the count one on has the first result of its first position.
example : (List.ofFn firstOnly).findSome? id =
    (List.ofFn fun place : Fin 1 => firstOnly (Fin.castLE (by decide) place)).findSome? id :=
  findSome_ofFn_first 1 3 firstOnly (by decide) (by decide)

-- Control: a list that holds a result past the count has another first result.
example : (List.ofFn secondOnly).findSome? id ≠
    (List.ofFn fun place : Fin 1 => secondOnly (Fin.castLE (by decide) place)).findSome? id := by
  decide

/-- A step that does nothing at a result of 3 and fails at any other. -/
@[expose] def passesAt (found : Option Nat) : Option PUnit.{1} :=
  if found = some 3 then none else some ⟨⟩

-- A loop whose steps do nothing from the count one on is the loop of its first position.
example : (List.ofFn firstOnly).forM passesAt =
    (List.ofFn fun place : Fin 1 => firstOnly (Fin.castLE (by decide) place)).forM passesAt :=
  forM_ofFn_first passesAt 1 3 firstOnly (by decide) (by decide)

-- Control: a loop with a step that fails past the count is not the loop below the count.
example : (List.ofFn secondOnly).forM passesAt ≠
    (List.ofFn fun place : Fin 1 => secondOnly (Fin.castLE (by decide) place)).forM passesAt := by
  decide

end

end QuodLibraryTests.Provider.Compared
