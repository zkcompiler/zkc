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

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 6 of `Moved` everyone computes a value. -/
theorem Moved.step6 (n : Nat) (message : Scalar I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.tuple [.primitive key% "field", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) message]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 1 1)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) message.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 7 of `Moved` everyone computes a value. -/
theorem Moved.step7 (n : Nat) (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 9 0)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) claim.1) :=
  computed_part values rfl

/-- At place 8 of `Moved` everyone calls `folded`. -/
theorem Moved.step8 (n : Nat) (value1 : GroupElement I × (Fin n → GroupElement I) × Unit)
    (value2 : GroupElement I × (Fin n → GroupElement I) × Unit) (coin : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0, 2] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) value1, encode I.carrier
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) value2,
        encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.call (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) 0 [.parameter 0] [1, 0, 2]) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) ((folded (F := Scalar I) (G := GroupElement I) n
          (value1.1, nth value1.2.1, ()) (value2.1, nth value2.2.1, ()) coin).1, fun j =>
          (folded (F := Scalar I) (G := GroupElement I) n (value1.1, nth value1.2.1, ())
          (value2.1, nth value2.2.1, ()) coin).2.1 j, ())) :=
  Function.called_eq Declared.holds OfModule.agree (missing := past I)
      (show folded.typed.fills PrimeGroup.vocabulary Moved.linked 0 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl (value1, value2, coin, ()) values
      (.typed (.typed (.typed .nil)))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 9 of `Moved` everyone computes a value. -/
theorem Moved.step9 (n : Nat) (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [11] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.primitive key% "field") (.project 11 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 10 of `Moved` everyone computes a value. -/
theorem Moved.step10 (n : Nat) (message : Scalar I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some
        [encode I.carrier (.tuple [.primitive key% "field", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) message]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.primitive key% "field") (.project 5 0)) =
      pure (encode I.carrier (.primitive key% "field") message.1) :=
  computed_part values rfl

/-- At place 11 of `Moved` everyone computes a value. -/
theorem Moved.step11 (n : Nat) (value : Scalar I) (coin : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 5] = some
        [encode I.carrier (.primitive key% "field") value, encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 5])) =
      pure (encode I.carrier (.primitive key% "field") (value * coin : Scalar I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 1 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 1 0 [0, 5]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [0, 5]) = true by decide +kernel) rfl rfl
      (value, coin, ()) values (.typed (.typed .nil))

/-- At place 12 of `Moved` everyone computes a value. -/
theorem Moved.step12 (n : Nat) (value1 : Scalar I) (value2 : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") value1, encode I.carrier
        (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "field") (value1 + value2 : Scalar I)) :=
  Expr.computed_eq Declared.holds OfModule.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ PrimeGroup.vocabulary 1 0 [2, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl
      (value1, value2, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 13 of `Moved` everyone computes a value. -/
theorem Moved.step13 (n : Nat) (value1 : GroupElement I × (Fin n → GroupElement I) × Unit)
    (value2 : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) value1, encode I.carrier (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Moved.linked [n]) [] held
        (.compute (.tuple [.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)], .primitive key% "field"]) (.tuple [4, 0])) =
      pure (encode I.carrier (.tuple [.tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 14 of `Moved` everyone computes a value. -/
theorem Moved.step14 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Moved.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 1 of `Repeated` everyone computes a value. -/
theorem Repeated.step1 (n rounds' times : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times]) [] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 3 0)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 2 of `Repeated` everyone computes a value. -/
theorem Repeated.step2 (n rounds' times : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times]) [] held
        (.compute (.primitive key% "field") (.project 4 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3.0 of `Repeated` everyone computes a value. -/
theorem Repeated.step3_0 (n rounds' times i : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times]) [i, rounds' - i - 1] held
        (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3.2.0 of `Repeated` everyone computes a value. -/
theorem Repeated.step3_2_0 (n rounds' times i j : Nat)
    (state1 : GroupElement I × (Fin n → GroupElement I) × Unit) (state2 : Scalar I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) state1, encode I.carrier (.primitive key% "field") state2]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times])
        [j, times - j - 1, i, rounds' - i - 1] held
        (.compute (.tuple [.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)], .primitive key% "field"]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
          .primitive key% "field"]) (state1, state2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3.2.2 of `Repeated` everyone computes a value. -/
theorem Repeated.step3_2_2 (n rounds' times i j : Nat)
    (output : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) output]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times])
        [j, times - j - 1, i, rounds' - i - 1] held
        (.compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]) (.project 2 0)) =
      pure (encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"]) output.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 3.2.3 of `Repeated` everyone computes a value. -/
theorem Repeated.step3_2_3 (n rounds' times i j : Nat)
    (output : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) output]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times])
        [j, times - j - 1, i, rounds' - i - 1] held
        (.compute (.primitive key% "field") (.project 3 1)) =
      pure (encode I.carrier (.primitive key% "field") output.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 4 of `Repeated` everyone computes a value. -/
theorem Repeated.step4 (n rounds' times : Nat)
    (last : GroupElement I × (Fin n → GroupElement I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.primitive key% "group", .sequence n fun _ =>
        .primitive key% "group"]) last]) :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times]) [] held
        (.compute (.tuple [.tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)], .tuple [.primitive key% "group", .sequence (.primitive key% "group")
        (.parameter 0)]]) (.tuple [2, 2])) =
      pure (encode I.carrier (.tuple [.tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
          (last, last, ())) :=
  computed_tuple (valuesAt_again values [0, 0])

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] in
/-- At place 5 of `Repeated` everyone computes a value. -/
theorem Repeated.step5 (n rounds' times : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Repeated.linked [n, rounds', times]) [] held
        (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemesTests.Support.TwoRowsRules
