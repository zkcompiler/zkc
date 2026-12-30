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

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 0 of `Below` everyone computes a value. -/
theorem Below.step0 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
        [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]]) claim])
        :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field")
        (.add (.mul (.literal 2) (.parameter 0)) (.literal 1)), .primitive key% "field"])
        (.project 2 2)) =
      pure (encode I.carrier (.tuple [.sequence (2 * w + 1) fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 1 of `Below` everyone computes a value. -/
theorem Below.step1 (w : Nat) (value : (Fin (2 * w + 1) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence (2 * w + 1) fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field")
        (.add (.mul (.literal 2) (.parameter 0)) (.literal 1))) (.project 0 0)) =
      pure (encode I.carrier (.sequence (2 * w + 1) fun _ => .primitive key% "field") value.1) :=
  computed_part values rfl

/-- At place 2 of `Below` everyone calls `inputs_at`. -/
theorem Below.step2 (w : Nat) (value : Fin (2 * w + 1) → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence (2 * w + 1) fun _ => .primitive key% "field") value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)) 0
        [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
          (fun j k => inputs_at (F := Element I) w (nth value) j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show inputs_at.typed.fills Arithmetic.vocabulary Below.linked 0 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

/-- At place 9 of `Below` the check passes just where the function is true. -/
theorem Below.step9 (known : Known I) (w : Nat)
    (claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (message : Fin 2 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [11, 0] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
        [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]]) claim,
        encode I.carrier (.sequence 2 fun _ => .primitive key% "field") message]) :
    judgedBy I known (callMeaning (benchOf I Below.linked [w]).environment
        (benchOf I Below.linked [w]).naturals [] held 2 [.parameter 0] [11, 0] >>= checked) = pure
        () ↔
      Below.check (F := Element I) w (nth fun j =>
          ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth claim.2.1,
          (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) (nth message) = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Below.check.typed.fills Arithmetic.vocabulary Below.linked 2 = true by decide +kernel)
      known (sizes := [w]) (sizes_tidy rfl) rfl (claim, message, ()) values (.typed (.typed .nil))
      rfl

/-- At place 11 of `Below` everyone computes a value. -/
theorem Below.step11 (w : Nat) (value : Fin 2 → Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [7])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun k => (nth fun j => nth (value j)) 0 k : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [7]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [7]) = true by decide +kernel) rfl rfl
      (value, ()) values (.typed .nil)

/-- At place 12 of `Below` everyone calls `weights`. -/
theorem Below.step12 (w : Nat) (value : Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence w fun _ => .primitive key% "field") value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 3 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) w (nth value) j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary Below.linked 3 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

/-- At place 13 of `Below` everyone computes a value. -/
theorem Below.step13 (w : Nat) (value : Fin 2 → Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [9])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun k => (nth fun j => nth (value j)) 1 k : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [9]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [9]) = true by decide +kernel) rfl rfl
      (value, ()) values (.typed .nil)

/-- At place 14 of `Below` everyone calls `weights`. -/
theorem Below.step14 (w : Nat) (value : Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence w fun _ => .primitive key% "field") value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 3 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) w (nth value) j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary Below.linked 3 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

/-- At place 15 of `Below` everyone calls `scaled`. -/
theorem Below.step15 (w : Nat) (value : Fin (2 ^ w) → Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 4] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value, encode
        I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 4 [.two (.parameter 0)]
        [0, 4]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => scaled (F := Element I) (2 ^ w) (nth value) coin j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show scaled.typed.fills Arithmetic.vocabulary Below.linked 4 = true by decide +kernel)
      (sizes := [2 ^ w]) (sizes_tidy rfl) rfl (value, coin, ()) values (.typed (.typed .nil))

/-- At place 16 of `Below` everyone calls `plus`. -/
theorem Below.step16 (w : Nat) (value1 : Fin (2 ^ w) → Element I) (value2 : Fin (2 ^ w) → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value1, encode
        I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value2]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 5 [.two (.parameter 0)]
        [3, 0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => plus (F := Element I) (2 ^ w) (nth value1) (nth value2) j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show plus.typed.fills Arithmetic.vocabulary Below.linked 5 = true by decide +kernel)
      (sizes := [2 ^ w]) (sizes_tidy rfl) rfl (value1, value2, ()) values (.typed (.typed .nil))

/-- At place 17 of `Below` everyone computes a value. -/
theorem Below.step17 (w : Nat) (message : Fin 2 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.sequence 2 fun _ => .primitive key% "field") message]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 0, .literal 1], [.primitive key% "field"]⟩ [7])) =
      pure (encode I.carrier (.primitive key% "field") (nth message 0 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [w])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [7]
      [.sequence (.primitive key% "field") (.literal 2)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 0, .literal 1], [.primitive key% "field"]⟩ [7]) =
      true by decide +kernel) rfl rfl (message, ()) values (.typed .nil)

/-- At place 18 of `Below` everyone computes a value. -/
theorem Below.step18 (w : Nat) (message : Fin 2 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8] = some
        [encode I.carrier (.sequence 2 fun _ => .primitive key% "field") message]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 1, .literal 0], [.primitive key% "field"]⟩ [8])) =
      pure (encode I.carrier (.primitive key% "field") (nth message 1 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [w])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [8]
      [.sequence (.primitive key% "field") (.literal 2)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 1, .literal 0], [.primitive key% "field"]⟩ [8]) =
      true by decide +kernel) rfl rfl (message, ()) values (.typed .nil)

/-- At place 19 of `Below` everyone computes a value. -/
theorem Below.step19 (w : Nat) (coin : Element I) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8, 0] = some
        [encode I.carrier (.primitive key% "field") coin, encode I.carrier (.primitive key% "field")
        value]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [8, 0])) =
      pure (encode I.carrier (.primitive key% "field") (coin * value : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [8, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [8, 0]) = true by decide +kernel) rfl rfl
      (coin, value, ()) values (.typed (.typed .nil))

/-- At place 20 of `Below` everyone computes a value. -/
theorem Below.step20 (w : Nat) (value1 : Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") value1, encode I.carrier
        (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "field") (value1 + value2 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [2, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl
      (value1, value2, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 21 of `Below` everyone computes a value. -/
theorem Below.step21 (w : Nat) (value1 : Fin (2 ^ w) → Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value1, encode
        I.carrier (.primitive key% "field") value2]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
        .primitive key% "field"]) (.tuple [4, 0])) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 22 of `Below` everyone computes a value. -/
theorem Below.step22 (w : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Below.linked [w]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 0 of `Gates` everyone computes a value. -/
theorem Gates.step0 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
        .primitive key% "field"]) (.project 2 1)) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 1 of `Gates` everyone computes a value. -/
theorem Gates.step1 (w : Nat) (value : (Fin (2 ^ w) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.primitive key% "field") (.project 0 1)) =
      pure (encode I.carrier (.primitive key% "field") value.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `Gates` everyone computes a value. -/
theorem Gates.step7 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [12] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
        (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
        (.project 12 0)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Gates` everyone computes a value. -/
theorem Gates.step8 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [13] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
        .primitive key% "field"]) (.project 13 1)) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"]) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 9 of `Gates` everyone computes a value. -/
theorem Gates.step9 (w : Nat) (value : (Fin (2 ^ w) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
        .primitive key% "field"]) value]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 0 0)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 10 of `Gates` everyone computes a value. -/
theorem Gates.step10 (w : Nat) (value1 : Fin (2 ^ w) → Element I × (Fin w → Element I) ×
    (Fin w → Element I) × Unit) (value2 : Fin (2 ^ w) → Element I)
    (output : (Fin (2 * w + 1) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0, 5] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) value1, encode I.carrier
        (.sequence (2 ^ w) fun _ => .primitive key% "field") value2, encode I.carrier
        (.tuple [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"])
        output]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.tuple [.sequence (.tuple
        [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0), .sequence
        (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)), .sequence
        (.primitive key% "field") (.two (.parameter 0)), .tuple
        [.sequence (.primitive key% "field") (.add (.mul (.literal 2) (.parameter 0)) (.literal 1)),
        .primitive key% "field"]]) (.tuple [2, 0, 5])) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
          [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]])
          (value1, value2, output, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 12 of `Gates` everyone computes a value. -/
theorem Gates.step12 (w : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Gates.linked [w]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 0 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step0 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 2 2)) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field") claim.2.2.1) :=
  computed_part values rfl

/-- At place 1 of `OutputAt` everyone calls `weights`. -/
theorem OutputAt.step1 (w n : Nat) (value : Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence w fun _ => .primitive key% "field") value]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 0 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) w (nth value) j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary OutputAt.linked 0 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 2 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step2 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.primitive key% "field") (.project 4 3)) =
      pure (encode I.carrier (.primitive key% "field") claim.2.2.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 3 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step3 (w n : Nat) (value1 : Fin (2 ^ w) → Element I) (value2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value1, encode
        I.carrier (.primitive key% "field") value2]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
        .primitive key% "field"]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step7 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.sequence (.sequence
        (.tuple [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0),
        .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))) (.parameter 1))
        (.project 9 0)) =
      pure (encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) claim.1) :=
  computed_part values rfl

/-- At place 8.0 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step8_0 (w n i later : Nat) (count : n = i + later + 1)
    (state : Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) state]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [i, later] held
        (.compute (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
        (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
        (.function key% "sequence.get" ⟨[.index 1, .index 0],
        [.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
        (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))]⟩
        [0])) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) (fun l =>
          (((nth fun j => nth fun k => ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1,
          ())) later l).1, fun h => ((nth fun j => nth fun k =>
          ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1, ())) later l).2.1 h, fun h =>
          ((nth fun j => nth fun k => ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1,
          ())) later l).2.2.1 h, ()) : Fin (2 ^ w) → Element I × (Fin w → Element I) ×
          (Fin w → Element I) × Unit)) :=
  match n, count, state, values with
  | _, rfl, state, values => Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.index 1) (.index 0) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"),
      .sequence (.primitive key% "field")]))]
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])))) (naturals := [w, i + later + 1]) (indices := [i, later])
      (show Expr.computes _ Arithmetic.vocabulary 2 2 [0]
      [.sequence (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
      (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
      (.add (.add (.index 0) (.index 1)) (.literal 1))]
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
      (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
      (.function key% "sequence.get" ⟨[.index 1, .index 0],
      [.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
      (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))]⟩
      [0]) = true by decide +kernel) rfl rfl (state, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8.1 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step8_1 (w n i : Nat)
    (value : Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit)
    (state : (Fin (2 ^ w) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 2] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) value, encode I.carrier
        (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"])
        state]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [i, n - i - 1] held
        (.compute (.tuple [.sequence (.tuple
        [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0), .sequence
        (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)), .tuple
        [.sequence (.primitive key% "field") (.two (.parameter 0)), .primitive key% "field"]])
        (.tuple [0, 2])) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"], .tuple
          [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]])
          (value, state, ())) :=
  computed_tuple values

/-- At place 8.3 of `OutputAt` everyone calls `carried`. -/
theorem OutputAt.step8_3 (w n i later : Nat) (count : n = i + later + 1)
    (state : Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [6] = some
        [encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) state]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [i, later] held
        (.call (.sequence (.sequence (.tuple
        [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0), .sequence
        (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
        (.add (.add (.index 0) (.index 1)) (.literal 1))) 2
        [.parameter 0, .index 0, .add (.index 1) (.literal 1)] [6]) =
      pure (encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) (fun l h =>
          ((carried (F := Element I) w i (later + 1)
          (nth fun j => nth fun k => ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1,
          ())) l h).1, fun h2 => (carried (F := Element I) w i (later + 1)
          (nth fun j => nth fun k => ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1,
          ())) l h).2.1 h2, fun h2 => (carried (F := Element I) w i (later + 1)
          (nth fun j => nth fun k => ((state j k).1, nth (state j k).2.1, nth (state j k).2.2.1,
          ())) l h).2.2.1 h2, ()))) :=
  match n, count, state, values with
  | _, rfl, state, values => Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show carried.typed.fills Arithmetic.vocabulary OutputAt.linked 2 = true by decide +kernel)
      (sizes := [w, i, later + 1]) (sizes_tidy rfl) rfl (state, ()) values (.typed .nil)

/-- At place 9 of `OutputAt` the check passes just where the function is true. -/
theorem OutputAt.step9 (known : Known I) (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    (last : (Fin (2 ^ w) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [13, 2] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim, encode I.carrier
        (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"])
        last]) :
    judgedBy I known (callMeaning (benchOf I OutputAt.linked [w, n]).environment
        (benchOf I OutputAt.linked [w, n]).naturals [] held 3 [.parameter 0, .parameter 1] [13, 2]
        >>= checked) = pure () ↔
      OutputAt.check (F := Element I) w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()), nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ())
          (nth last.1, last.2.1, ()) = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show OutputAt.check.typed.fills Arithmetic.vocabulary OutputAt.linked 3 = true
      by decide +kernel) known (sizes := [w, n]) (sizes_tidy rfl) rfl (claim, last, ()) values
      (.typed (.typed .nil)) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 10 of `OutputAt` everyone computes a value. -/
theorem OutputAt.step10 (w n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 1 of `Pick` everyone computes a value. -/
theorem Pick.step1 (i : Nat) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Pick.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.literal 1)) (.sequence [0])) =
      pure (encode I.carrier (.sequence 1 fun _ => .primitive key% "field") (fun _ => coin)) :=
  computed_list values

/-- At place 2 of `Pick` everyone computes a value. -/
theorem Pick.step2 (i : Nat) (claim : Fin i → Element I) (value : Fin 1 → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") claim, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") value]) :
    actionMeaning (benchOf I Pick.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
        [4, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth claim j else nth value (j - i) : Fin (i + 1) → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 0) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [4, 0]
      [.sequence (.primitive key% "field") (.parameter 0), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
      [4, 0]) = true by decide +kernel) rfl rfl (claim, value, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 3 of `Pick` everyone computes a value. -/
theorem Pick.step3 (i : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Pick.linked [i]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 0 of `Output` everyone computes a value. -/
theorem Output.step0 (w n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Output.linked [w, n]) [] held (.compute .nat (.natural (.literal 0))) =
      pure (encode I.carrier .nat (0 : Nat)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.natural 0 : Expr primitives [] .nat)) (naturals := [w, n]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 2 0 [] [] .nat (.natural (.literal 0)) = true
      by decide +kernel) rfl rfl () rfl .nil

/-- At place 1 of `Output` everyone computes a value. -/
theorem Output.step1 (w n : Nat) (value : Nat)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier .nat value]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0])) =
      pure (encode I.carrier (.primitive key% "field") (((value : Nat) : Element I) : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one := ⟨key% "field.of", [.nat], .primitive key% "field"⟩)
      (.at 3 rfl) [] (.at [0] rfl) : Expr primitives [.nat] (.primitive key% "field")))
      (naturals := [w, n]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 2 0 [0] [.nat] (.primitive key% "field")
      (.function key% "field.of" ⟨[], []⟩ [0]) = true by decide +kernel) rfl rfl (value, ()) values
      (.typed .nil)

/-- At place 2 of `Output` everyone calls `repeated`. -/
theorem Output.step2 (w n : Nat) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier (.primitive key% "field") value]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.call (.sequence (.primitive key% "field") (.literal 0)) 0 [.literal 0] [0]) =
      pure (encode I.carrier (.sequence 0 fun _ => .primitive key% "field")
          (fun j => repeated (F := Element I) 0 value j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show repeated.typed.fills Arithmetic.vocabulary Output.linked 0 = true by decide +kernel)
      (sizes := [0]) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Output` everyone computes a value. -/
theorem Output.step4 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
        (2 ^ w) fun _ => .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.compute (.sequence (.sequence
        (.tuple [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0),
        .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))) (.parameter 1))
        (.project 7 0)) =
      pure (encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) claim.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 5 of `Output` everyone computes a value. -/
theorem Output.step5 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
        (2 ^ w) fun _ => .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 8 1)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Output` everyone computes a value. -/
theorem Output.step6 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
        (2 ^ w) fun _ => .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 9 2)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") claim.2.2.1) :=
  computed_part values rfl

/-- At place 7 of `Output` everyone calls `evaluate`. -/
theorem Output.step7 (w n : Nat) (value : Fin (2 ^ w) → Element I) (last : Fin w → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 4] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") value, encode
        I.carrier (.sequence w fun _ => .primitive key% "field") last]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.call (.primitive key% "field") 1 [.parameter 0] [0, 4]) =
      pure (encode I.carrier (.primitive key% "field")
          (evaluate (F := Element I) w (nth value) (nth last))) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show evaluate.typed.fills Arithmetic.vocabulary Output.linked 1 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (value, last, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Output` everyone computes a value. -/
theorem Output.step8 (w n : Nat)
    (value1 : Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit)
    (value2 : Fin (2 ^ w) → Element I) (last : Fin w → Element I) (value3 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 2, 5, 0] = some
        [encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) value1, encode I.carrier
        (.sequence (2 ^ w) fun _ => .primitive key% "field") value2, encode I.carrier
        (.sequence w fun _ => .primitive key% "field") last, encode I.carrier
        (.primitive key% "field") value3]) :
    actionMeaning (benchOf I Output.linked [w, n]) [] held
        (.compute (.tuple [.sequence (.sequence
        (.tuple [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0),
        .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))) (.parameter 1),
        .sequence (.primitive key% "field") (.two (.parameter 0)), .sequence
        (.primitive key% "field") (.parameter 0), .primitive key% "field"]) (.tuple [3, 2, 5, 0])) =
      pure (encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
          w fun _ => .primitive key% "field", .primitive key% "field"])
          (value1, value2, last, value3, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 10 of `Output` everyone computes a value. -/
theorem Output.step10 (w n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Output.linked [w, n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemes.SumCheckRules
