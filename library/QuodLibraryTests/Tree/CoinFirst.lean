module

import QuodLibraryTests.Tree.Provider

/-! A hearer that draws before it hears, at the tree provider.

The law of the provider's code gives a reading of the hearing of wire messages as the compiled
hearing, by position. The hearer of this module draws its position before it hears the handle.

The law holds at it: with the verifier that the tree's reader gives for this hearer in hand, the
law of the provider's code at the binary hash tree (`treeCodeLaw`) is instantiated, at the
library, the table and the kind of two naturals of `QuodLibraryTests.Tree.Provider`.

The control pairs this hearer with the verifier built for another hearer, the one of
`QuodLibraryTests.Tree.Provider`, which hears the handle before it draws: the hearing of wire
messages of that verifier hears first and the compiled hearing of this hearer draws first, so
the law at this hearer does not hold of the verifier built for the other hearer. -/

namespace QuodLibraryTests.Tree.CoinFirst

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

/-- A hearer that draws its position before it hears the handle. -/
def coinFirst : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcript,
          ⟨[Core.coin.key, .ofKind pair.key .receive], []⟩⟩
        body := .mk [
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .compute transcript (.tuple [0, 1])] 0 } 0 [] [] [] []

/-! ## The law at the hearer that draws first, with its own verifier -/

/-- A coin drawn keeps the kinds fixed by place of what follows it. -/
theorem coin_kindsByPlace (operation : Operation L) {α : Type}
    (after : El L.carrier operation.reply →
      Hearing (Heard (List UInt8) OracleLabel (Name OracleLabel)) (CoinTypeOf joint) (CoinOf L) α)
    (kindAt : _ → Option (Option OracleLabel)) (before : List _)
    (key : operation.declaration.key = Core.coin.key)
    (all : ∀ value, Hearing.KindsByPlace Heard.kind kindAt before (after value)) :
    Hearing.KindsByPlace Heard.kind kindAt before
      (hearingAtBy L (heardChunk L 0) operation after) := by
  obtain ⟨coin, same⟩ := hearingAtBy_coin (heardChunk L 0) operation after key
  rw [same]
  exact all

/-- A coin drawn keeps the bound on the handles heard of what follows it. -/
theorem coin_handlesAtMost (operation : Operation L) {α : Type}
    (after : El L.carrier operation.reply →
      Hearing (Heard (List UInt8) OracleLabel (Name OracleLabel)) (CoinTypeOf joint) (CoinOf L) α)
    (count : Nat) (key : operation.declaration.key = Core.coin.key)
    (all : ∀ value, Hearing.HandlesAtMost count (after value)) :
    Hearing.HandlesAtMost count (hearingAtBy L (heardChunk L 0) operation after) := by
  obtain ⟨coin, same⟩ := hearingAtBy_coin (heardChunk L 0) operation after key
  rw [same]
  exact all

/-- **The kinds of the hearer that draws first are fixed by place**: after its coin, it hears
the commitment of the kind, then nothing more. -/
theorem coinFirst_kinds :
    (namesOf L 0 coinFirst decision [] (stage.claim.eval [] [] [])).KindsByPlace hearerKinds := by
  intro stated
  simp only [namesOf]
  unfold coinFirst
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    refine coin_kindsByPlace _ _ _ _ rfl ?_
    intro value
    simp only [Hearing.bind]
    rw [hearingOfBy_bind]
    split
    · rename_i operation built
      cases built
      rw [hearingOfBy_perform, hearingAtBy_bind]
      unfold hearingAtBy
      rw [ite_eq_left_of_eq_true _ _ (by decide)]
      refine ⟨some pairLabel, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
      · dsimp only
        split
        · rename_i value found
          exact absurd ((heardChunk_handle L 0 pairLabel message other).symm.trans found)
            (by simp)
        · rfl
      · dsimp only
        split
        · simp only [Hearing.bind]
          rfl
        · trivial
    · trivial
  · trivial

/-- The hearer that draws first hears at most one commitment, as many as the receipt keeps
handles. -/
theorem coinFirst_handlesAtMost (stated : El L.carrier (stage.claim.eval [] [] [])) :
    ((namesOf L 0 coinFirst decision [] _).hearing stated).HandlesAtMost 1 := by
  simp only [namesOf]
  unfold coinFirst
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    refine coin_handlesAtMost _ _ _ rfl ?_
    intro value
    simp only [Hearing.bind]
    rw [hearingOfBy_bind]
    split
    · rename_i operation built
      cases built
      rw [hearingOfBy_perform, hearingAtBy_bind]
      unfold hearingAtBy
      rw [ite_eq_left_of_eq_true _ _ (by decide)]
      refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
      · dsimp only
        split
        · simp only [Hearing.bind]
          trivial
        · trivial
    · trivial
  · trivial

/-- The verifier in hand of the hearer that draws first, as the reader gives it. -/
def coinFirstInHand : Resolved :=
  (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage coinFirst decision pair .nat 2).get
    (by decide +kernel)

theorem coinFirstInHand_some : providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage coinFirst
    decision pair .nat 2 = some coinFirstInHand :=
  (Option.some_get _).symm

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def coinFirstLine :
    Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (providerRoot (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage coinFirst
      decision pair .nat 2)
    0 [] stated) (taggedLine_injective L _ 0 [] stated stated_written)

/-- **The law of the provider's code holds at the hearer that draws first**, with its own
verifier in hand. -/
noncomputable def coinFirstLaw : ProviderCodeLaw lawTable lawProvider lawBack lawMost 0
    coinFirst decision
    (hearingUnder pairCode joint stage coinFirst (receiptOf pairCode joint 1 2 pair) 1 2)
    coinFirstInHand [] stated coinFirstLine :=
  treeCodeLaw lawTable lawTableValid lawHash rfl (List.Mem.head _) lawInstalled lawLeaf lawNode
    rfl [] 0 1 2 stage coinFirst decision pair .nat 2 (by decide) coinFirstInHand
    coinFirstInHand_some (by decide +kernel) [] rfl _ rfl
    (by decide +kernel) (by decide +kernel)
    coinFirstLine rfl hearerKinds coinFirst_kinds coinFirst_handlesAtMost unwritten_canonical
    nat_readsBack

/-! ## The control: the verifier built for another hearer -/

-- The hearing of wire messages of the verifier built for the hearer of the provider's test,
-- which hears the handle first, hears first; the compiled hearing of the hearer that draws
-- first draws first.
example : rootNode (wireHearing lawTable lawProvider lawBack 0
    (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
    [] (stage.claim.eval [] [] []) ()) = 2 := by
  decide +kernel
example : rootNode (compiledHearing lawTable lawProvider lawMost 0 coinFirst decision []
    (stage.claim.eval [] [] []) ()) = 3 := by
  decide +kernel

/-- **The control**: the law at the hearer that draws first does not hold of the verifier built
for the hearer that hears first, since the hearing of wire messages of that verifier reads as no
hearing that draws first. -/
theorem coinFirst_otherVerifier_fails
    (law : ProviderCodeLaw lawTable lawProvider lawBack lawMost 0 coinFirst decision
      (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
      inHand [] stated lawLine) : False := by
  have same := rootNode_reads (law.reading.reads ())
  exact absurd same (by decide +kernel)

end QuodLibraryTests.Tree.CoinFirst
