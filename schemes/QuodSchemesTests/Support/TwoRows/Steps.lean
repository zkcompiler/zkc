module

public import Demonstrandum.Source.Unsized.Computed
public import QuodSchemesTests.Support.TwoRows.Decided

/-!
# The steps that everyone takes in the protocols of the text `two_rows`, where they run

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Scalar I)]
    [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]

/-- At place 7 of `Folded` the check passes just where the function is true. -/
theorem Folded.step7 (known : Known I) (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    (message : GroupElement I × GroupElement I × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9, 0] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim, encode
        I.carrier (.tuple [.primitive key% "group", .primitive key% "group",
        .primitive key% "field"]) message]) :
    judgedBy I known (callMeaning (benchOf I Folded.linked [n]).environment
        (benchOf I Folded.linked [n]).naturals [] held 1 [.parameter 0] [9, 0] >>= checked) = pure
        () ↔
      Folded.check (F := Scalar I) (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) (message.1, message.2.1, message.2.2.1, ()) = true :=
  Function.passes_iff Declared.holds OfModule.agree (missing := past I)
      (show Folded.check.typed.fills PrimeGroup.vocabulary Folded.linked 1 = true by decide +kernel)
      known (sizes := [n]) (sizes_tidy rfl) rfl (claim, message, ()) values (.typed (.typed .nil))
      rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 9 of `Folded` everyone computes a value. -/
theorem Folded.step9 (n : Nat) (message : GroupElement I × GroupElement I × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.tuple [.primitive key% "group", .primitive key% "group",
        .primitive key% "field"]) message]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "field") (.project 1 2)) =
      pure (encode I.carrier (.primitive key% "field") message.2.2.1) :=
  computed_part values rfl

/-- At place 10 of `Folded` everyone computes a value. -/
theorem Folded.step10 (n : Nat) (value : Scalar I) (coin : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 1] = some
        [encode I.carrier (.primitive key% "field") value, encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [0, 1])) =
      pure (encode I.carrier (.primitive key% "field") (value + coin : Scalar I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 1 0 [0, 1]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [0, 1]) = true by decide +kernel) rfl rfl
      (value, coin, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 11 of `Folded` everyone computes a value. -/
theorem Folded.step11 (n : Nat) (message : GroupElement I × GroupElement I × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.primitive key% "group", .primitive key% "group",
        .primitive key% "field"]) message]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "group") (.project 3 0)) =
      pure (encode I.carrier (.primitive key% "group") message.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 12 of `Folded` everyone computes a value. -/
theorem Folded.step12 (n : Nat) (message : GroupElement I × GroupElement I × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.primitive key% "group", .primitive key% "group",
        .primitive key% "field"]) message]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "group") (.project 4 1)) =
      pure (encode I.carrier (.primitive key% "group") message.2.1) :=
  computed_part values rfl

/-- At place 13 of `Folded` everyone computes a value. -/
theorem Folded.step13 (n : Nat) (value1 : Scalar I) (value2 : GroupElement I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") value1, encode I.carrier
        (.primitive key% "group") value2]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "group") (value1 • value2 : GroupElement I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "group.scale", [.primitive key% "field", .primitive key% "group"],
      .primitive key% "group"⟩) (.at 3 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 1 0 [2, 0]
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")
      (.function key% "group.scale" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl
      (value1, value2, ()) values (.typed (.typed .nil))

/-- At place 14 of `Folded` everyone computes a value. -/
theorem Folded.step14 (n : Nat) (value1 : GroupElement I) (value2 : GroupElement I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "group") value1, encode I.carrier
        (.primitive key% "group") value2]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "group") (value1 + value2 : GroupElement I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "group.add", [.primitive key% "group", .primitive key% "group"],
      .primitive key% "group"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "group", .primitive key% "group"] (.primitive key% "group")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 1 0 [2, 0]
      [.primitive key% "group", .primitive key% "group"] (.primitive key% "group")
      (.function key% "group.add" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl
      (value1, value2, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 15 of `Folded` everyone computes a value. -/
theorem Folded.step15 (n : Nat) (value1 : GroupElement I) (value2 : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 4] = some
        [encode I.carrier (.primitive key% "group") value1, encode I.carrier
        (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Folded.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .primitive key% "field"]) (.tuple [0, 4])) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .primitive key% "field"])
          (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 16 of `Folded` everyone computes a value. -/
theorem Folded.step16 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Folded.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 0 of `Sums` everyone computes a value. -/
theorem Sums.step0 (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim]) :
    actionMeaning (benchOf I Sums.linked [n]) [] held
        (.compute (.primitive key% "group") (.project 2 0)) =
      pure (encode I.carrier (.primitive key% "group") claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 1 of `Sums` everyone computes a value. -/
theorem Sums.step1 (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim]) :
    actionMeaning (benchOf I Sums.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 3 1)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 2 of `Sums` everyone computes a value. -/
theorem Sums.step2 (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim]) :
    actionMeaning (benchOf I Sums.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 4 2)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) claim.2.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3 of `Sums` everyone computes a value. -/
theorem Sums.step3 (n : Nat) (value1 : GroupElement I)
    (value2 : GroupElement I × (Fin n → GroupElement I) × Unit)
    (value3 : GroupElement I × (Fin n → GroupElement I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 1, 0] = some
        [encode I.carrier (.primitive key% "group") value1, encode I.carrier
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) value2,
        encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) value3]) :
    actionMeaning (benchOf I Sums.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)], .tuple
        [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]])
        (.tuple [2, 1, 0])) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
          (value1, value2, value3, ())) :=
  computed_tuple values

/-- At place 5 of `Sums` the check passes just where the function is true. -/
theorem Sums.step5 (known : Known I) (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    (output : GroupElement I × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [10, 2] = some
        [encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim, encode
        I.carrier (.tuple [.primitive key% "group", .primitive key% "field"]) output]) :
    judgedBy I known (callMeaning (benchOf I Sums.linked [n]).environment
        (benchOf I Sums.linked [n]).naturals [] held 0 [.parameter 0] [10, 2] >>= checked) = pure ()
        ↔
      Sums.check (F := Scalar I) (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) (output.1, output.2.1, ()) = true :=
  Function.passes_iff Declared.holds OfModule.agree (missing := past I)
      (show Sums.check.typed.fills PrimeGroup.vocabulary Sums.linked 0 = true by decide +kernel)
      known (sizes := [n]) (sizes_tidy rfl) rfl (claim, output, ()) values (.typed (.typed .nil))
      rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 6 of `Sums` everyone computes a value. -/
theorem Sums.step6 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Sums.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3 of `Scalars` everyone computes a value. -/
theorem Scalars.step3
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Scalars.linked []) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 4 of `Moved` everyone computes a value. -/
theorem Moved.step4 (coin : Scalar I) (claim : GroupElement I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 6] = some
        [encode I.carrier (.primitive key% "field") coin, encode I.carrier (.primitive key% "group")
        claim]) :
    actionMeaning (benchOf I Moved.linked []) [] held
        (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [0, 6])) =
      pure (encode I.carrier (.primitive key% "group") (coin • claim : GroupElement I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "group.scale", [.primitive key% "field", .primitive key% "group"],
      .primitive key% "group"⟩) (.at 3 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")))
      (naturals := []) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 0 0 [0, 6]
      [.primitive key% "field", .primitive key% "group"] (.primitive key% "group")
      (.function key% "group.scale" ⟨[], []⟩ [0, 6]) = true by decide +kernel) rfl rfl
      (coin, claim, ()) values (.typed (.typed .nil))

/-- At place 5 of `Moved` everyone computes a value. -/
theorem Moved.step5 (message : GroupElement I) (value : GroupElement I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "group") message, encode I.carrier
        (.primitive key% "group") value]) :
    actionMeaning (benchOf I Moved.linked []) [] held
        (.compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "group") (message + value : GroupElement I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "group.add", [.primitive key% "group", .primitive key% "group"],
      .primitive key% "group"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "group", .primitive key% "group"] (.primitive key% "group")))
      (naturals := []) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 0 0 [2, 0]
      [.primitive key% "group", .primitive key% "group"] (.primitive key% "group")
      (.function key% "group.add" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl
      (message, value, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 6 of `Moved` everyone computes a value. -/
theorem Moved.step6
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Moved.linked []) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 0.0 of `Repeated` everyone computes a value. -/
theorem Repeated.step0_0 (n i : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Repeated.linked [n]) [i, n - i - 1] held
        (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 1 of `Repeated` everyone computes a value. -/
theorem Repeated.step1 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Repeated.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemesTests.Support.TwoRowsRules
