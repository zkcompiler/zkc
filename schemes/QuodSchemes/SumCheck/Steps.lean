module

public import Demonstrandum.Source.Unsized.Computed
public import QuodSchemes.SumCheck.Decided

/-!
# The steps that everyone takes in the protocols of the text `sum_check`, where they run

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

/-- At place 2 of `Round` the check passes just where the function is true. -/
theorem Round.step2 (known : Known I) (d i m : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (message : Fin (d + 1) → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim, encode I.carrier
        (.sequence (d + 1) fun _ => .primitive key% "field") message]) :
    judgedBy I known (callMeaning (benchOf I Round.linked [d, i, m]).environment
        (benchOf I Round.linked [d, i, m]).naturals [] held 1
        [.parameter 0, .parameter 1, .parameter 2] [4, 0] >>= checked) = pure () ↔
      Round.check (F := Element I) d i m (nth claim.1, claim.2.1, ()) (nth message) = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Round.check.typed.fills Arithmetic.vocabulary Round.linked 1 = true by decide +kernel)
      known (sizes := [d, i, m]) (sizes_tidy rfl) rfl (claim, message, ()) values
      (.typed (.typed .nil)) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Round` everyone computes a value. -/
theorem Round.step4 (d i m : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 1)) (.project 5 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field") claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 5 of `Round` everyone computes a value. -/
theorem Round.step5 (d i m : Nat) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some [encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [1])) =
      pure (encode I.carrier (.sequence 1 fun _ => .primitive key% "field") (fun _ => coin)) :=
  computed_list values

/-- At place 6 of `Round` everyone computes a value. -/
theorem Round.step6 (d i m : Nat) (value1 : Fin i → Element I) (value2 : Fin 1 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value1, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") value2]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 1, .literal 1], [.primitive key% "field"]⟩
        [1, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth value1 j else nth value2 (j - i) : Fin (i + 1) → Element I))
          :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 1) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [d, i, m]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 3 0 [1, 0]
      [.sequence (.primitive key% "field") (.parameter 1), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 1, .literal 1], [.primitive key% "field"]⟩
      [1, 0]) = true by decide +kernel) rfl rfl (value1, value2, ()) values (.typed (.typed .nil))

/-- At place 7 of `Round` everyone calls `value`. -/
theorem Round.step7 (d i m : Nat) (message : Fin (d + 1) → Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 3] = some
        [encode I.carrier (.sequence (d + 1) fun _ => .primitive key% "field") message, encode
        I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.call (.primitive key% "field") 2 [.parameter 0] [4, 3]) =
      pure (encode I.carrier (.primitive key% "field")
          (value (F := Element I) d (nth message) coin)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show value.typed.fills Arithmetic.vocabulary Round.linked 2 = true by decide +kernel)
      (sizes := [d]) (sizes_tidy rfl) rfl (message, coin, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Round` everyone computes a value. -/
theorem Round.step8 (d i m : Nat) (value1 : Fin (i + 1) → Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field") value1, encode
        I.carrier (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)),
        .primitive key% "field"]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.sequence (i + 1) fun _ => .primitive key% "field",
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 10 of `Round` everyone computes a value. -/
theorem Round.step10 (d i m : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 0 of `SumCheck` everyone calls `repeated`. -/
theorem SumCheck.step0 (d n : Nat) (claim : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some [encode I.carrier (.primitive key% "field") claim]) :
    actionMeaning (benchOf I SumCheck.linked [d, n]) [] held
        (.call (.sequence (.primitive key% "field") (.literal 0)) 0 [.literal 0] [2]) =
      pure (encode I.carrier (.sequence 0 fun _ => .primitive key% "field")
          (fun j => repeated (F := Element I) 0 claim j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show repeated.typed.fills Arithmetic.vocabulary SumCheck.linked 0 = true by decide +kernel)
      (sizes := [0]) (sizes_tidy rfl) rfl (claim, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 1 of `SumCheck` everyone computes a value. -/
theorem SumCheck.step1 (d n : Nat) (value : Fin 0 → Element I) (claim : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 3] = some
        [encode I.carrier (.sequence 0 fun _ => .primitive key% "field") value, encode I.carrier
        (.primitive key% "field") claim]) :
    actionMeaning (benchOf I SumCheck.linked [d, n]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.literal 0),
        .primitive key% "field"]) (.tuple [0, 3])) =
      pure (encode I.carrier (.tuple [.sequence 0 fun _ => .primitive key% "field",
          .primitive key% "field"]) (value, claim, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 3 of `SumCheck` everyone computes a value. -/
theorem SumCheck.step3 (d n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I SumCheck.linked [d, n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 0 of `Sum` everyone computes a value. -/
theorem Sum.step0 (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ =>
        .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Sum.linked [d, n]) [] held
        (.compute (.primitive key% "field") (.project 2 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

/-- At place 3 of `Sum` the check passes just where the function is true. -/
theorem Sum.step3 (known : Known I) (d n : Nat)
    (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    (output : (Fin n → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8, 2] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ =>
        .primitive key% "field", .primitive key% "field"]) claim, encode I.carrier
        (.tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"]) output]) :
    judgedBy I known (callMeaning (benchOf I Sum.linked [d, n]).environment
        (benchOf I Sum.linked [d, n]).naturals [] held 0 [.parameter 0, .parameter 1] [8, 2] >>=
        checked) = pure () ↔
      Sum.check (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ())
          (nth output.1, output.2.1, ()) = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Sum.check.typed.fills Arithmetic.vocabulary Sum.linked 0 = true by decide +kernel) known
      (sizes := [d, n]) (sizes_tidy rfl) rfl (claim, output, ()) values (.typed (.typed .nil)) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Sum` everyone computes a value. -/
theorem Sum.step4 (d n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Sum.linked [d, n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 5 of `Join` everyone computes a value. -/
theorem Join.step5 (i : Nat) (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit)
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 7 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field") claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Join` everyone computes a value. -/
theorem Join.step6 (i : Nat) (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit)
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.parameter 0),
        .primitive key% "field"]) (.project 8 1)) =
      pure (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `Join` everyone computes a value. -/
theorem Join.step7 (i : Nat) (value : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field") value.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Join` everyone computes a value. -/
theorem Join.step8 (i : Nat) (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit)
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [10] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.parameter 0),
        .primitive key% "field"]) (.project 10 1)) =
      pure (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 9 of `Join` everyone computes a value. -/
theorem Join.step9 (i : Nat) (value : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field") (.project 0 1)) =
      pure (encode I.carrier (.primitive key% "field") value.2.1) :=
  computed_part values rfl

/-- At place 10 of `Join` the check passes just where the function is true. -/
theorem Join.step10 (known : Known I) (i : Nat) (value1 : Fin i → Element I)
    (value2 : Fin i → Element I) (message1 : Element I) (message2 : Element I) (value3 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 2, 7, 5, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value1, encode I.carrier
        (.sequence i fun _ => .primitive key% "field") value2, encode I.carrier
        (.primitive key% "field") message1, encode I.carrier (.primitive key% "field") message2,
        encode I.carrier (.primitive key% "field") value3]) :
    judgedBy I known (callMeaning (benchOf I Join.linked [i]).environment
        (benchOf I Join.linked [i]).naturals [] held 0 [.parameter 0] [4, 2, 7, 5, 0] >>= checked) =
        pure () ↔
      layered (F := Element I) i (nth value1) (nth value2) message1 message2 value3 = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show layered.typed.fills Arithmetic.vocabulary Join.linked 0 = true by decide +kernel) known
      (sizes := [i]) (sizes_tidy rfl) rfl (value1, value2, message1, message2, value3, ()) values
      (.typed (.typed (.typed (.typed (.typed .nil))))) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 12 of `Join` everyone computes a value. -/
theorem Join.step12 (i : Nat) (claim : (Fin i → Element I) ×
    ((Fin i → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [13] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.parameter 0),
        .primitive key% "field"]) (.project 13 1)) =
      pure (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 13 of `Join` everyone computes a value. -/
theorem Join.step13 (i : Nat) (value : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 0 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field") value.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 14 of `Join` everyone computes a value. -/
theorem Join.step14 (i : Nat) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some [encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [2])) =
      pure (encode I.carrier (.sequence 1 fun _ => .primitive key% "field") (fun _ => coin)) :=
  computed_list values

/-- At place 15 of `Join` everyone computes a value. -/
theorem Join.step15 (i : Nat) (value1 : Fin i → Element I) (value2 : Fin 1 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value1, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") value2]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
        [1, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth value1 j else nth value2 (j - i) : Fin (i + 1) → Element I))
          :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 0) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [1, 0]
      [.sequence (.primitive key% "field") (.parameter 0), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
      [1, 0]) = true by decide +kernel) rfl rfl (value1, value2, ()) values (.typed (.typed .nil))

/-- At place 16 of `Join` everyone computes a value. -/
theorem Join.step16 (i : Nat) (message1 : Element I) (message2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [10, 12] = some
        [encode I.carrier (.primitive key% "field") message1, encode I.carrier
        (.primitive key% "field") message2]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [10, 12])) =
      pure (encode I.carrier (.primitive key% "field") (message1 - message2 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.sub", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 1 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [10, 12]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.sub" ⟨[], []⟩ [10, 12]) = true by decide +kernel) rfl rfl
      (message1, message2, ()) values (.typed (.typed .nil))

/-- At place 17 of `Join` everyone computes a value. -/
theorem Join.step17 (i : Nat) (coin : Element I) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5, 0] = some
        [encode I.carrier (.primitive key% "field") coin, encode I.carrier (.primitive key% "field")
        value]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [5, 0])) =
      pure (encode I.carrier (.primitive key% "field") (coin * value : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [5, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [5, 0]) = true by decide +kernel) rfl rfl
      (coin, value, ()) values (.typed (.typed .nil))

/-- At place 18 of `Join` everyone computes a value. -/
theorem Join.step18 (i : Nat) (message : Element I) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [14, 0] = some
        [encode I.carrier (.primitive key% "field") message, encode I.carrier
        (.primitive key% "field") value]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [14, 0])) =
      pure (encode I.carrier (.primitive key% "field") (message + value : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [14, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [14, 0]) = true by decide +kernel) rfl rfl
      (message, value, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 19 of `Join` everyone computes a value. -/
theorem Join.step19 (i : Nat) (value1 : Fin (i + 1) → Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 0] = some
        [encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field") value1, encode
        I.carrier (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
        .primitive key% "field"]) (.tuple [3, 0])) =
      pure (encode I.carrier (.tuple [.sequence (i + 1) fun _ => .primitive key% "field",
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 20 of `Join` everyone computes a value. -/
theorem Join.step20 (i : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Join.linked [i]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 1 of `Layer` everyone computes a value. -/
theorem Layer.step1 (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.compute (.primitive key% "field") (.project 3 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Layer` everyone computes a value. -/
theorem Layer.step6 (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [11] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 11 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field") claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `Layer` everyone computes a value. -/
theorem Layer.step7 (i : Nat) (value : Fin i → Element I)
    (output : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 3] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value, encode I.carrier
        (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) output]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.parameter 0), .tuple
        [.sequence (.primitive key% "field") (.parameter 0), .primitive key% "field"]])
        (.tuple [0, 3])) =
      pure (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
          [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]])
          (value, output, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 9 of `Layer` everyone computes a value. -/
theorem Layer.step9 (i : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Layer.linked [i]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 0 of `Product` everyone computes a value. -/
theorem Product.step0 (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.compute (.primitive key% "field") (.project 2 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

/-- At place 1 of `Product` everyone calls `repeated`. -/
theorem Product.step1 (n : Nat) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier (.primitive key% "field") value]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.call (.sequence (.primitive key% "field") (.literal 0)) 0 [.literal 0] [0]) =
      pure (encode I.carrier (.sequence 0 fun _ => .primitive key% "field")
          (fun j => repeated (F := Element I) 0 value j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show repeated.typed.fills Arithmetic.vocabulary Product.linked 0 = true by decide +kernel)
      (sizes := [0]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 2 of `Product` everyone computes a value. -/
theorem Product.step2 (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.compute (.primitive key% "field") (.project 4 1)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 3 of `Product` everyone computes a value. -/
theorem Product.step3 (n : Nat) (value1 : Fin 0 → Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence 0 fun _ => .primitive key% "field") value1, encode I.carrier
        (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.literal 0),
        .primitive key% "field"]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.sequence 0 fun _ => .primitive key% "field",
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

/-- At place 7 of `Product` the check passes just where the function is true. -/
theorem Product.step7 (known : Known I) (n : Nat)
    (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    (last : (Fin n → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [10, 1] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
        .primitive key% "field"]) claim, encode I.carrier
        (.tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"]) last]) :
    judgedBy I known (callMeaning (benchOf I Product.linked [n]).environment
        (benchOf I Product.linked [n]).naturals [] held 2 [.parameter 0] [10, 1] >>= checked) = pure
        () ↔
      Product.check (F := Element I) n (nth claim.1, claim.2.1, ()) (nth last.1, last.2.1, ()) =
          true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Product.check.typed.fills Arithmetic.vocabulary Product.linked 2 = true
      by decide +kernel) known (sizes := [n]) (sizes_tidy rfl) rfl (claim, last, ()) values
      (.typed (.typed .nil)) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Product` everyone computes a value. -/
theorem Product.step8 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Product.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemes.SumCheckRules
