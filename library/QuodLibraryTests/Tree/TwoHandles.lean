module

import QuodLibraryTests.Tree.Provider

/-! The law of the provider's code at the tree, at a hearer of two commitments.

The law of the provider's code at the binary hash tree (`treeCodeLaw`) is instantiated at the
library, the table and the kind of two naturals of `QuodLibraryTests.Tree.Provider`, at a hearer
that hears a plain natural, then two commitments of the kind, then draws a position, and a
decision that asks the second vector at that position. The receipt keeps two handles, as many as
the hearer hears, so the bound on the handles heard is met with no room to spare; what the
hearer hears at a place is fixed by the values heard before it: a plain value, then a
commitment twice, then nothing more. -/

namespace QuodLibraryTests.Tree.TwoHandles

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider
open QuodLibraryTests.Tree.Provider

attribute [local instance] lawCoins statedEquality

/-- The transcript: a plain natural, two handles and a position. -/
def twoTranscript : Ty := .tuple [.nat, pairHandle, pairHandle, .bounded (.literal 2)]

/-- A hearer that hears a plain natural, then two commitments of the pair, then draws. -/
def twoHearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], twoTranscript,
          ⟨[Core.coin.key, Core.receive.key, .ofKind pair.key .receive], []⟩⟩
        body := .mk [
          .op .nat Core.receive.key ⟨[], [.nat]⟩ [],
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .compute twoTranscript (.tuple [3, 2, 1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the second vector at the position drawn. -/
def twoDecision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, twoTranscript], Core.unit, ⟨[.ofKind pair.key .query], []⟩⟩
        body := .mk [
          .compute pairHandle (.project 0 2),
          .compute (.bounded (.literal 2)) (.project 1 3),
          .op .nat (.ofKind pair.key .query) ⟨[], []⟩ [1, 0],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def twoStage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, twoTranscript, ⟨[.ofKind pair.key .query], []⟩⟩

-- The hearer and the decision are checked code, and the hearer makes no handle itself.
example : twoHearer.checked joint = true ∧ twoHearer.makesNoHandle = true ∧
    twoDecision.checked joint = true := by
  decide +kernel

-- The verifier in hand at two handles of two openings each is given, and is checked code.
example : (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 2 2 twoStage twoHearer twoDecision pair
    .nat 2).isSome = true := by decide +kernel
example : ((providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 2 2 twoStage twoHearer twoDecision
    pair .nat 2).map (·.checked joint)) = some true := by decide +kernel

/-- What the hearer hears at a place: a plain value, then two commitments of the pair, then
nothing more. -/
def twoKinds (_ : El L.carrier (twoStage.claim.eval [] [] []))
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some none
  | [_] => some (some pairLabel)
  | [_, _] => some (some pairLabel)
  | _ => none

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

/-- **The hearer's kinds are fixed by place**: a plain value, then a commitment twice, then a
coin. -/
theorem two_kinds :
    (namesOf L 0 twoHearer twoDecision [] (twoStage.claim.eval [] [] [])).KindsByPlace
      twoKinds := by
  intro stated
  simp only [namesOf]
  unfold twoHearer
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
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨none, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
    · dsimp only
      split
      · rename_i value found
        cases message with
        | plain => exact absurd rfl other
        | oracle => exact nomatch found
      · rfl
    · dsimp only
      split
      · rename_i value found
        cases message with
        | oracle => exact nomatch found
        | plain chunk =>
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
              rw [hearingOfBy_bind]
              split
              · rename_i operation built
                cases built
                rw [hearingOfBy_perform, hearingAtBy_bind]
                unfold hearingAtBy
                rw [ite_eq_left_of_eq_true _ _ (by decide)]
                refine ⟨some pairLabel, rfl, fun message' => ⟨fun other => ?_, ?_⟩⟩
                · dsimp only
                  split
                  · rename_i value found
                    exact absurd
                      ((heardChunk_handle L 0 pairLabel message' other).symm.trans found)
                      (by simp)
                  · rfl
                · dsimp only
                  split
                  · simp only [Hearing.bind]
                    rw [hearingOfBy_bind]
                    split
                    · rename_i operation built
                      cases built
                      rw [hearingOfBy_perform, hearingAtBy_bind]
                      refine coin_kindsByPlace _ _ _ _ rfl ?_
                      intro value
                      rfl
                    · trivial
                  · trivial
              · trivial
            · trivial
        · trivial
      · trivial
  · trivial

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

/-- The hearer hears at most two commitments, as many as the receipt keeps handles. -/
theorem two_handlesAtMost (stated : El L.carrier (twoStage.claim.eval [] [] [])) :
    ((namesOf L 0 twoHearer twoDecision [] _).hearing stated).HandlesAtMost 2 := by
  simp only [namesOf]
  unfold twoHearer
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
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          unfold hearingAtBy
          rw [ite_eq_left_of_eq_true _ _ (by decide)]
          refine ⟨fun chunk => ?_,
            fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
          · dsimp only
            split
            · simp only [Hearing.bind]
              rw [hearingOfBy_bind]
              split
              · rename_i operation built
                cases built
                rw [hearingOfBy_perform, hearingAtBy_bind]
                unfold hearingAtBy
                rw [ite_eq_left_of_eq_true _ _ (by decide)]
                refine ⟨fun chunk => ?_,
                  fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
                · dsimp only
                  split
                  · simp only [Hearing.bind]
                    rw [hearingOfBy_bind]
                    split
                    · rename_i operation built
                      cases built
                      rw [hearingOfBy_perform, hearingAtBy_bind]
                      exact coin_handlesAtMost _ _ _ rfl fun _ => trivial
                    · trivial
                  · trivial
              · trivial
            · trivial
        · trivial
      · trivial
    · dsimp only
      split
      · rename_i found
        exact nomatch found
      · trivial
  · trivial

/-- The verifier in hand at two handles of two openings each. -/
def twoInHand : Resolved :=
  (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 2 2 twoStage twoHearer twoDecision pair .nat 2).get
    (by decide +kernel)

theorem twoInHand_some : providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 2 2 twoStage twoHearer
    twoDecision pair .nat 2 = some twoInHand :=
  (Option.some_get _).symm

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def twoLine : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (providerRoot (treeCode 0 1 .nat 2) [] 0 1 1 2 2 twoStage twoHearer
      twoDecision pair .nat 2)
    0 [] stated) (taggedLine_injective L _ 0 [] stated stated_written)

/-- **The law at a hearer of a plain value and two commitments, at two handles.** -/
noncomputable def twoLaw :=
  treeCodeLaw lawTable lawTableValid lawHash rfl (List.Mem.head _) lawInstalled lawLeaf lawNode
    rfl [] 0 2 2 twoStage twoHearer twoDecision pair .nat 2 (by decide) twoInHand
    twoInHand_some (by decide +kernel) [] rfl _ rfl
    (by decide +kernel) (by decide +kernel)
    twoLine rfl twoKinds two_kinds two_handlesAtMost unwritten_canonical nat_readsBack

end QuodLibraryTests.Tree.TwoHandles
