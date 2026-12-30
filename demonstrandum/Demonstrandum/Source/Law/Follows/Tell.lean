module

public import Demonstrandum.Source.Law.Whole.Meaning
public import Demonstrandum.Source.Law.Whole.Positions

/-!
# A told check follows the joint meaning

`follows_tell`: at a told check the views of a group and of the reader follow the node's joint
meaning, where the check is settled at what is kept, and the two groups stand at every scope that a
path reaches.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- A settled reading of a check is judged by whether it passes. -/
theorem judges_self {reading : OptionT Option Unit} (settled : Settled reading) :
    Judges reading (reading = pure ()) () := by
  refine ⟨id, fun differs => ?_⟩
  cases found : reading.run with
  | none => exact absurd found settled
  | some inner =>
    cases inner with
    | none => exact OptionT.ext found
    | some _ => exact absurd (OptionT.ext found) differs

/-- A call of a slot at a group's values and positions is the call at the joint ones. -/
theorem callMeaning_rename (environment : Environment I) (naturals indices : List Nat)
    {names : GroupLevels} {joint held : List (Val I.carrier)}
    (along : Along names.position joint held) (slot : Nat) (static : List Size)
    {arguments renamed : List Nat} (same : arguments.mapM names.position = .ok renamed) :
    callMeaning environment naturals indices held slot static renamed =
      callMeaning environment naturals indices joint slot static arguments := by
  simp only [callMeaning, valuesAt_rename along same]

/-- **A told check**: both groups check at their positions, and both follow the node's meaning,
where the check is settled at what is kept. -/
theorem follows_tell (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (check : Nat) (naturals : List Size) (arguments : List Nat)
    (wire : List Ty) (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.tell check naturals arguments) [] wire blocks).view has names =
      .ok (steps, after))
    (theirs : (LayoutNode.node (.tell check naturals arguments) [] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (scope : Scope I Kept) (fits : Fits names reader scope)
    (settled : Settled (judgedBy I (site.keeping.answers scope.2)
      (callMeaning site.bench.environment site.bench.naturals indices scope.1 check naturals
        arguments >>= checked))) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.tell check naturals arguments) [] wire blocks) indices)
        scope ∧
      ∀ path told,
        (meaning site children (.node (.tell check naturals arguments) [] wire blocks) indices
          scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  obtain ⟨numbered, long, readerNumbered, readerLong⟩ := fits
  cases found : arguments.mapM names.position with
  | error refusal => simp [LayoutNode.view, found, bind, Except.bind] at mine
  | ok held =>
    cases shown : arguments.mapM reader.position with
    | error refusal => simp [LayoutNode.view, shown, bind, Except.bind] at theirs
    | ok seen =>
      simp only [LayoutNode.view, found, shown, GroupLevels.bindAll, List.foldr_nil, bind,
        Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at mine theirs
      obtain ⟨rfl, rfl⟩ := mine
      obtain ⟨rfl, rfl⟩ := theirs
      have along : Along reader.position scope.1 (valuesOf reader.levels scope.1) :=
        (holds_valuesOf reader.levels reader.depth scope.1 readerNumbered readerLong).along
      refine ⟨follows_check_whole { site with indices := indices } names.levels reader.levels
        check naturals held seen _ scope ?_, ?_⟩
      · rw [callMeaning_rename _ _ _ along check naturals shown]
        exact judges_self settled
      · intro path told reached
        simp only [meaning, checkWhole] at reached
        cases path with
        | nil =>
          simp only [Hearing.advance, Option.some.injEq, Hearing.done.injEq] at reached
          subst reached
          exact ⟨numbered, long, readerNumbered, readerLong⟩
        | cons step rest => simp [Hearing.advance] at reached

end

end Demonstrandum.Source.Law
