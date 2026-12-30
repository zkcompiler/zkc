module

public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Theory.Compose.Seq

/-!
# A coin follows the joint meaning

`follows_coin`: at a coin of a public verifier the views of the group that has the verifier and of
the reader follow the node's joint meaning, and the two groups stand at every scope that a path
reaches.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- An end of a hearing through a function is the function of an end. -/
theorem done_of_map {CoinType : Type} [DecidableEq CoinType] {Coin : CoinType → Type}
    {α β : Type} {hearing : Hearing Message CoinType Coin α} {change : α → β}
    {path : Path Message CoinType Coin} {last : β}
    (reached : (hearing.map change).advance path = some (.done last)) :
    ∃ value, hearing.advance path = some (.done value) ∧ change value = last := by
  rw [Hearing.advance_map] at reached
  cases found : hearing.advance path with
  | none => simp [found] at reached
  | some rest =>
    rw [found] at reached
    cases rest with
    | done value => exact ⟨value, rfl, by simpa [Hearing.map] using reached⟩
    | reject => simp [Hearing.map] at reached
    | hear _ => simp [Hearing.map] at reached
    | coin _ _ => simp [Hearing.map] at reached

/-- **A coin of a public verifier**: the group that has the verifier draws, the reader is given,
and both follow the node's meaning and stand after it. -/
theorem follows_coin (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (verifier : Nat) (type bound : Ty) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks).view has
      names = .ok (steps, after))
    (theirs : (LayoutNode.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (draws : has verifier = true) (operation : Operation I)
    (stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.coin.key ⟨[], [type]⟩ = some operation)
    (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks)
          indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks)
          indices scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  simp only [LayoutNode.view, draws, ↓reduceIte, GroupLevels.bindAll, List.foldr_cons,
    List.foldr_nil, Holders.heldBy, GroupLevels.bind, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, Bool.false_eq_true] at mine theirs
  obtain ⟨rfl, rfl⟩ := mine
  obtain ⟨rfl, rfl⟩ := theirs
  have means : meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire
      blocks) indices =
        heardWhole fun kept => site.keeping.hearing kept (nodeHearing site.read operation) := by
    simp only [meaning, stands]
  rw [means]
  refine ⟨follows_draw_whole { site with indices := indices } names.levels reader.levels
    names.depth reader.depth type operation stands scope, ?_⟩
  intro path told reached
  obtain ⟨heard, _, rfl⟩ := done_of_map reached
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  exact ⟨⟨rfl, numbered⟩, by simp [pushed, long], ⟨rfl, readerNumbered⟩,
    by simp [pushed, readerLong]⟩

end

end Demonstrandum.Source.Law
