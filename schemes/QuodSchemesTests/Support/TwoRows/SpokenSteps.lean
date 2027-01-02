module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemesTests.Support.TwoRows.Nodes
public import QuodSchemesTests.Support.TwoRows.Steps

/-!
# The steps of the roles that speak in the protocols of the text `two_rows`, where they run

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

They say what a role computes of values without their lengths.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Scalar I)]
    [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]

/-! ## `Folded` -/

/-- The nodes of `Folded` are seen by the roles that speak. -/
theorem Folded.viewed : (Folded.linked.source.view
    (Demonstrandum.Source.Round.speakers Folded.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- `Folded` calls no protocol. -/
theorem Folded.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Folded.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported PrimeGroup.vocabulary × List Nat))) rfl Folded.linked).trans
      (by decide +kernel)

omit [Declared v] [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 1 of `Folded` a role computes a value. -/
theorem Folded.known1 (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 3 1)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) (((claim.2.1.1, nth claim.2.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit).1, fun j =>
          ((claim.2.1.1, nth claim.2.1.2.1, ()) : GroupElement I × (Nat → GroupElement I) ×
          Unit).2.1 j, ())) :=
  loosened (past I) (shape := .tuple [.primitive key% "group", .sequence (.primitive key% "group")])
      (type := .tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"])
      ⟨rfl, fun _ => rfl, trivial⟩ (computed_part values rfl)

/-- At place 2 of `Folded` a role calls `added`. -/
theorem Folded.known2 (n : Nat) (own : GroupElement I × (Nat → GroupElement I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) (own.1, fun j => own.2.1 j, ())]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.call (.primitive key% "group") 0 [.parameter 0] [0]) =
      pure (encode I.carrier (.primitive key% "group") (added (G := GroupElement I) n own)) :=
  Function.called_eq Declared.holds OfModule.agree (missing := past I)
      (show added.typed.fills PrimeGroup.vocabulary Folded.linked 0 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl ((own.1, fun j => own.2.1 j, ()), ()) values
      (known := (own, ())) (.loose rfl .nil)

omit [Declared v] [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3 of `Folded` a role computes a value. -/
theorem Folded.known3 (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 5 2)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) (((claim.2.2.1.1, nth claim.2.2.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit).1, fun j =>
          ((claim.2.2.1.1, nth claim.2.2.1.2.1, ()) : GroupElement I × (Nat → GroupElement I) ×
          Unit).2.1 j, ())) :=
  loosened (past I) (shape := .tuple [.primitive key% "group", .sequence (.primitive key% "group")])
      (type := .tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"])
      ⟨rfl, fun _ => rfl, trivial⟩ (computed_part values rfl)

/-- At place 4 of `Folded` a role calls `added`. -/
theorem Folded.known4 (n : Nat) (own : GroupElement I × (Nat → GroupElement I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) (own.1, fun j => own.2.1 j, ())]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.call (.primitive key% "group") 0 [.parameter 0] [0]) =
      pure (encode I.carrier (.primitive key% "group") (added (G := GroupElement I) n own)) :=
  Function.called_eq Declared.holds OfModule.agree (missing := past I)
      (show added.typed.fills PrimeGroup.vocabulary Folded.linked 0 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl ((own.1, fun j => own.2.1 j, ()), ()) values
      (known := (own, ())) (.loose rfl .nil)

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 5 of `Folded` a role computes a value. -/
theorem Folded.known5 (n : Nat) (own1 : GroupElement I) (own2 : GroupElement I) (own3 : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0, 4] = some
        [encode I.carrier (.primitive key% "group") own1, encode I.carrier (.primitive key% "group")
        own2, encode I.carrier (.primitive key% "field") own3]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .primitive key% "group",
        .primitive key% "field"]) (.tuple [2, 0, 4])) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .primitive key% "group",
          .primitive key% "field"]) (own1, own2, own3, ())) :=
  computed_tuple values

/-! ## `Sums` -/

/-- The nodes of `Sums` are seen by the roles that speak. -/
theorem Sums.viewed : (Sums.linked.source.view
    (Demonstrandum.Source.Round.speakers Sums.linked)).isOk = true := by decide +kernel

/-! ## `Scalars` -/

/-- The nodes of `Scalars` are seen by the roles that speak. -/
theorem Scalars.viewed : (Scalars.linked.source.view
    (Demonstrandum.Source.Round.speakers Scalars.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- `Scalars` calls no protocol. -/
theorem Scalars.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Scalars.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported PrimeGroup.vocabulary × List Nat))) rfl Scalars.linked).trans
      (by decide +kernel)

/-! ## `Moved` -/

/-- The nodes of `Moved` are seen by the roles that speak. -/
theorem Moved.viewed : (Moved.linked.source.view
    (Demonstrandum.Source.Round.speakers Moved.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- `Moved` calls no protocol. -/
theorem Moved.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Moved.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported PrimeGroup.vocabulary × List Nat))) rfl Moved.linked).trans
      (by decide +kernel)

/-- At place 1 of `Moved` a role computes a value. -/
theorem Moved.known1 (own : Scalar I) (claim : GroupElement I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 3] = some
        [encode I.carrier (.primitive key% "field") own, encode I.carrier (.primitive key% "group")
        claim]) :
    actionMeaning (benchOf I Moved.linked []) [] held
        (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [0, 3])) =
      pure (encode I.carrier (.primitive key% "group") (own • claim : GroupElement I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "group.scale", [.primitive key% "field", .primitive key% "group"],
      .primitive key% "group"⟩) (.at 3 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")))
      (naturals := []) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 0 0 [0, 3]
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")
      (.function key% "group.scale" ⟨[], []⟩ [0, 3]) = true by decide +kernel) rfl rfl
      (own, claim, ()) values (known := (own, claim, ())) (.typed (.typed .nil))

/-! ## `Repeated` -/

/-- The nodes of `Repeated` are seen by the roles that speak. -/
theorem Repeated.viewed : (Repeated.linked.source.view
    (Demonstrandum.Source.Round.speakers Repeated.linked)).isOk = true := by decide +kernel

end

end QuodSchemesTests.Support.TwoRowsRules
