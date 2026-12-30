module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemes.SumCheck.Nodes
public import QuodSchemes.SumCheck.Steps

/-!
# The steps of the roles that speak in the protocols of the text `sum_check`, where they run

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

They say what a role computes of values without their lengths.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]

/-! ## `Round` -/

/-- The nodes of `Round` are seen by the roles that speak. -/
theorem Round.viewed : (Round.linked.source.view
    (Demonstrandum.Source.Round.speakers Round.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Round` calls no protocol. -/
theorem Round.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Round.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Round.linked).trans
      (by decide +kernel)

/-- At place 0 of `Round` a role calls `summed`. -/
theorem Round.known0 (d i m : Nat) (witness : Nat → Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.sequence m fun _ => .sequence 2 fun _ => .sequence d fun _ =>
        .primitive key% "field") (fun j k l => witness j k l)]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.call (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 0
        [.parameter 0, .parameter 2] [1]) =
      pure (encode I.carrier (.sequence (d + 1) fun _ => .primitive key% "field")
          (fun j => summed (F := Element I) d m witness j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show summed.typed.fills Arithmetic.vocabulary Round.linked 0 = true by decide +kernel)
      (sizes := [d, m]) (sizes_tidy rfl) rfl (fun j k l => witness j k l, ()) values
      (known := (witness, ())) (.loose rfl .nil)

/-- At place 2 of `Round` the check passes just where the function is true. -/
theorem Round.known2 (known : Known I) (d i m : Nat)
    (claim : (Fin i → Element I) × Element I × Unit) (message : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim, encode I.carrier
        (.sequence (d + 1) fun _ => .primitive key% "field") (fun j => message j)]) :
    judgedBy I known (callMeaning (benchOf I Round.linked [d, i, m]).environment
        (benchOf I Round.linked [d, i, m]).naturals [] held 1
        [.parameter 0, .parameter 1, .parameter 2] [4, 0] >>= checked) = pure () ↔
      Round.check (F := Element I) d i m (nth claim.1, claim.2.1, ()) message = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Round.check.typed.fills Arithmetic.vocabulary Round.linked 1 = true by decide +kernel)
      known (sizes := [d, i, m]) (sizes_tidy rfl) rfl (claim, fun j => message j, ()) values
      (known := (((nth claim.1, claim.2.1, ()) : (Nat → Element I) × Element I × Unit), message,
      ())) (.typed (.loose rfl .nil)) rfl

/-- At place 6 of `Round` a role computes a value. -/
theorem Round.known6 (d i m : Nat) (value1 : Fin i → Element I) (value2 : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value1, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") (fun j => value2 j)]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 1, .literal 1], [.primitive key% "field"]⟩
        [1, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth value1 j else value2 (j - i) : Fin (i + 1) → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 1) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [d, i, m]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 3 0 [1, 0]
      [.sequence (.primitive key% "field") (.parameter 1), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 1) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 1, .literal 1], [.primitive key% "field"]⟩
      [1, 0]) = true by decide +kernel) rfl rfl (value1, fun j => value2 j, ()) values
      (known := ((nth value1 : Nat → Element I), value2, ())) (.typed (.loose rfl .nil))

/-- At place 7 of `Round` a role calls `value`. -/
theorem Round.known7 (d i m : Nat) (message : Nat → Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 3] = some
        [encode I.carrier (.sequence (d + 1) fun _ => .primitive key% "field") (fun j => message j),
        encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.call (.primitive key% "field") 2 [.parameter 0] [4, 3]) =
      pure (encode I.carrier (.primitive key% "field") (value (F := Element I) d message coin)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show value.typed.fills Arithmetic.vocabulary Round.linked 2 = true by decide +kernel)
      (sizes := [d]) (sizes_tidy rfl) rfl (fun j => message j, coin, ()) values
      (known := (message, coin, ())) (.loose rfl (.typed .nil))

/-- At place 9 of `Round` a role calls `fixed`. -/
theorem Round.known9 (d i m : Nat) (witness : Nat → Nat → Nat → Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9, 5] = some
        [encode I.carrier (.sequence m fun _ => .sequence 2 fun _ => .sequence d fun _ =>
        .primitive key% "field") (fun j k l => witness j k l), encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Round.linked [d, i, m]) [] held
        (.call (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.parameter 2)) 3
        [.parameter 0, .parameter 2] [9, 5]) =
      pure (encode I.carrier (.sequence m fun _ => .sequence d fun _ => .primitive key% "field")
          (fun j k => fixed (F := Element I) d m witness coin j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show fixed.typed.fills Arithmetic.vocabulary Round.linked 3 = true by decide +kernel)
      (sizes := [d, m]) (sizes_tidy rfl) rfl (fun j k l => witness j k l, coin, ()) values
      (known := (witness, coin, ())) (.loose rfl (.typed .nil))

/-! ## `SumCheck` -/

/-- The nodes of `SumCheck` are seen by the roles that speak. -/
theorem SumCheck.viewed : (SumCheck.linked.source.view
    (Demonstrandum.Source.Round.speakers SumCheck.linked)).isOk = true := by decide +kernel

/-- At place 2.0 of `SumCheck` a role computes a value. -/
theorem SumCheck.known2_0 (d n i : Nat) (state : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence (2 ^ (n - i - 1 + 1)) fun _ => .sequence d fun _ =>
        .primitive key% "field") (fun j k => state j k)]) :
    actionMeaning (benchOf I SumCheck.linked [d, n]) [i, n - i - 1] held
        (.compute (.sequence (.sequence (.sequence (.primitive key% "field") (.parameter 0))
        (.literal 2)) (.two (.index 1)))
        (.function key% "sequence.chunks"
        ⟨[.two (.index 1), .literal 2], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]))
        =
      pure (encode I.carrier (.sequence (2 ^ (n - i - 1)) fun _ => .sequence 2 fun _ => .sequence d
          fun _ => .primitive key% "field")
          (fun j k l => state (j * 2 + k) l : Fin (2 ^ (n - i - 1)) → Fin 2 → Fin d → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.chunks (.two (.index 1)) (.literal 2) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))]
      (.sequence (.sequence (.sequence (.primitive key% "field")))))) (naturals := [d, n])
      (indices := [i, n - i - 1]) (show Expr.computes _ Arithmetic.vocabulary 2 2 [0]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0))
      (.mul (.literal 2) (.two (.index 1)))]
      (.sequence (.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2))
      (.two (.index 1))) (.function key% "sequence.chunks"
      ⟨[.two (.index 1), .literal 2], [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]) =
      true by decide +kernel) rfl rfl (fun j k => state j k, ()) values (known := (state, ()))
      (.loose rfl .nil)

/-! ## `Sum` -/

/-- The nodes of `Sum` are seen by the roles that speak. -/
theorem Sum.viewed : (Sum.linked.source.view (Demonstrandum.Source.Round.speakers Sum.linked)).isOk
    = true := by decide +kernel

omit [Declared v] [OfRing I] in
/-- At place 1 of `Sum` a role computes a value. -/
theorem Sum.known1 (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ =>
        .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Sum.linked [d, n]) [] held
        (.compute (.sequence (.sequence (.primitive key% "field") (.parameter 0))
        (.two (.parameter 1))) (.project 3 0)) =
      pure (encode I.carrier (.sequence (2 ^ n) fun _ => .sequence d fun _ =>
          .primitive key% "field") (fun k l =>
          (nth fun j => nth (claim.1 j) : Nat → Nat → Element I) k l)) :=
  loosened (past I) (shape := .sequence (.sequence (.primitive key% "field")))
      (type := .sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field")
      (fun _ _ => rfl) (computed_part values rfl)

/-! ## `Join` -/

/-- The nodes of `Join` are seen by the roles that speak. -/
theorem Join.viewed : (Join.linked.source.view
    (Demonstrandum.Source.Round.speakers Join.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Join` calls no protocol. -/
theorem Join.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Join.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Join.linked).trans
      (by decide +kernel)

/-- At place 0 of `Join` a role computes a value. -/
theorem Join.known0 (i : Nat) (witness : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.sequence 1 fun _ => .sequence 3 fun _ => .primitive key% "field")
        (fun j k => witness j k)]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.literal 3))
        (.function key% "sequence.get" ⟨[.literal 0, .literal 0],
        [.sequence (.primitive key% "field") (.literal 3)]⟩ [1])) =
      pure (encode I.carrier (.sequence 3 fun _ => .primitive key% "field")
          (fun j => witness 0 j : Fin 3 → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [1]
      [.sequence (.sequence (.primitive key% "field") (.literal 3)) (.literal 1)]
      (.sequence (.primitive key% "field") (.literal 3))
      (.function key% "sequence.get" ⟨[.literal 0, .literal 0],
      [.sequence (.primitive key% "field") (.literal 3)]⟩ [1]) = true by decide +kernel) rfl rfl
      (fun j k => witness j k, ()) values (known := (witness, ())) (.loose rfl .nil)

/-- At place 1 of `Join` a role computes a value. -/
theorem Join.known1 (i : Nat) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence 3 fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 1, .literal 1], [.primitive key% "field"]⟩ [0])) =
      pure (encode I.carrier (.primitive key% "field") (own 1 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [i])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [0]
      [.sequence (.primitive key% "field") (.literal 3)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 1, .literal 1], [.primitive key% "field"]⟩ [0]) =
      true by decide +kernel) rfl rfl (fun j => own j, ()) values (known := (own, ()))
      (.loose rfl .nil)

/-- At place 3 of `Join` a role computes a value. -/
theorem Join.known3 (i : Nat) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.sequence 3 fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 2, .literal 0], [.primitive key% "field"]⟩ [2])) =
      pure (encode I.carrier (.primitive key% "field") (own 2 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 2) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [i])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [2]
      [.sequence (.primitive key% "field") (.literal 3)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 2, .literal 0], [.primitive key% "field"]⟩ [2]) =
      true by decide +kernel) rfl rfl (fun j => own j, ()) values (known := (own, ()))
      (.loose rfl .nil)

/-- At place 15 of `Join` a role computes a value. -/
theorem Join.known15 (i : Nat) (value1 : Fin i → Element I) (value2 : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") value1, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") (fun j => value2 j)]) :
    actionMeaning (benchOf I Join.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
        [1, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth value1 j else value2 (j - i) : Fin (i + 1) → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 0) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [1, 0]
      [.sequence (.primitive key% "field") (.parameter 0), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
      [1, 0]) = true by decide +kernel) rfl rfl (value1, fun j => value2 j, ()) values
      (known := ((nth value1 : Nat → Element I), value2, ())) (.typed (.loose rfl .nil))

/-! ## `Layer` -/

/-- The nodes of `Layer` are seen by the roles that speak. -/
theorem Layer.viewed : (Layer.linked.source.view
    (Demonstrandum.Source.Round.speakers Layer.linked)).isOk = true := by decide +kernel

/-- At place 0 of `Layer` a role computes a value. -/
theorem Layer.known0 (i : Nat) (witness : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.sequence (2 ^ (i + 1)) fun _ => .primitive key% "field")
        (fun j => witness j)]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.compute (.sequence (.sequence (.primitive key% "field") (.two (.parameter 0)))
        (.literal 2)) (.function key% "sequence.chunks"
        ⟨[.literal 2, .two (.parameter 0)], [.primitive key% "field"]⟩ [1])) =
      pure (encode I.carrier (.sequence 2 fun _ => .sequence (2 ^ i) fun _ =>
          .primitive key% "field") (fun j k => witness (j * 2 ^ i + k) : Fin 2 → Fin (2 ^ i) →
          Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.chunks (.literal 2) (.two (.parameter 0)) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.sequence (.sequence (.primitive key% "field")))))
      (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [1]
      [.sequence (.primitive key% "field") (.mul (.literal 2) (.two (.parameter 0)))]
      (.sequence (.sequence (.primitive key% "field") (.two (.parameter 0))) (.literal 2))
      (.function key% "sequence.chunks"
      ⟨[.literal 2, .two (.parameter 0)], [.primitive key% "field"]⟩ [1]) = true by decide +kernel)
      rfl rfl (fun j => witness j, ()) values (known := (witness, ())) (.loose rfl .nil)

omit [Declared v] [OfRing I] in
/-- At place 2 of `Layer` a role computes a value. -/
theorem Layer.known2 (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0)) (.project 4 0)) =
      pure (encode I.carrier (.sequence i fun _ => .primitive key% "field")
          (fun j => (nth claim.1 : Nat → Element I) j)) :=
  loosened (past I) (shape := .sequence (.primitive key% "field"))
      (type := .sequence i fun _ => .primitive key% "field") (fun _ => rfl)
      (computed_part values rfl)

/-- At place 3 of `Layer` a role calls `weights`. -/
theorem Layer.known3 (i : Nat) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 0 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ i) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) i own j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary Layer.linked 0 = true by decide +kernel)
      (sizes := [i]) (sizes_tidy rfl) rfl (fun j => own j, ()) values (known := (own, ()))
      (.loose rfl .nil)

/-- At place 4 of `Layer` a role calls `columns`. -/
theorem Layer.known4 (i : Nat) (own1 : Nat → Element I) (own2 : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 3] = some
        [encode I.carrier (.sequence (2 ^ i) fun _ => .primitive key% "field") (fun j => own1 j),
        encode I.carrier (.sequence 2 fun _ => .sequence (2 ^ i) fun _ => .primitive key% "field")
        (fun j k => own2 j k)]) :
    actionMeaning (benchOf I Layer.linked [i]) [] held
        (.call (.sequence (.sequence (.primitive key% "field") (.literal 3)) (.two (.parameter 0)))
        1 [.two (.parameter 0)] [0, 3]) =
      pure (encode I.carrier (.sequence (2 ^ i) fun _ => .sequence 3 fun _ =>
          .primitive key% "field") (fun j k => columns (F := Element I) (2 ^ i) own1 own2 j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show columns.typed.fills Arithmetic.vocabulary Layer.linked 1 = true by decide +kernel)
      (sizes := [2 ^ i]) (sizes_tidy rfl) rfl (fun j => own1 j, fun j k => own2 j k, ()) values
      (known := (own1, own2, ())) (.loose rfl (.loose rfl .nil))

/-! ## `Product` -/

/-- The nodes of `Product` are seen by the roles that speak. -/
theorem Product.viewed : (Product.linked.source.view
    (Demonstrandum.Source.Round.speakers Product.linked)).isOk = true := by decide +kernel

omit [Declared v] [OfRing I] in
/-- At place 4 of `Product` a role computes a value. -/
theorem Product.known4 (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [6] = some
        [encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
        .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 6 0)) =
      pure (encode I.carrier (.sequence (2 ^ n) fun _ => .primitive key% "field")
          (fun j => (nth claim.1 : Nat → Element I) j)) :=
  loosened (past I) (shape := .sequence (.primitive key% "field"))
      (type := .sequence (2 ^ n) fun _ => .primitive key% "field") (fun _ => rfl)
      (computed_part values rfl)

/-- At place 5 of `Product` a role calls `layers`. -/
theorem Product.known5 (n : Nat) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence (2 ^ n) fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Product.linked [n]) [] held
        (.call (.sequence (.sequence (.primitive key% "field")
        (.mul (.literal 2) (.two (.index 0)))) (.parameter 0)) 1 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence n fun j => .sequence (2 ^ (j.val + 1)) fun _ =>
          .primitive key% "field") (fun j k => layers (F := Element I) n own j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show layers.typed.fills Arithmetic.vocabulary Product.linked 1 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl (fun j => own j, ()) values (known := (own, ()))
      (.loose rfl .nil)

/-! ## `Below` -/

/-- The nodes of `Below` are seen by the roles that speak. -/
theorem Below.viewed : (Below.linked.source.view
    (Demonstrandum.Source.Round.speakers Below.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Below` calls no protocol. -/
theorem Below.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Below.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Below.linked).trans
      (by decide +kernel)

/-- At place 3 of `Below` a role computes a value. -/
theorem Below.known3 (w : Nat) (value : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        (fun j k => value j k)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun j => value 0 j : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [0]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [0]) = true by decide +kernel) rfl rfl
      (fun j k => value j k, ()) values (known := (value, ())) (.loose rfl .nil)

/-- At place 4 of `Below` a role calls `evaluate`. -/
theorem Below.known4 (w : Nat) (witness : Nat → Element I) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => witness j),
        encode I.carrier (.sequence w fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.primitive key% "field") 1 [.parameter 0] [5, 0]) =
      pure (encode I.carrier (.primitive key% "field") (evaluate (F := Element I) w witness own)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show evaluate.typed.fills Arithmetic.vocabulary Below.linked 1 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (fun j => witness j, fun j => own j, ()) values
      (known := (witness, own, ())) (.loose rfl (.loose rfl .nil))

/-- At place 5 of `Below` a role computes a value. -/
theorem Below.known5 (w : Nat) (value : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        (fun j k => value j k)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [2])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun j => value 1 j : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [2]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [2]) = true by decide +kernel) rfl rfl
      (fun j k => value j k, ()) values (known := (value, ())) (.loose rfl .nil)

/-- At place 6 of `Below` a role calls `evaluate`. -/
theorem Below.known6 (w : Nat) (witness : Nat → Element I) (own : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => witness j),
        encode I.carrier (.sequence w fun _ => .primitive key% "field") (fun j => own j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.primitive key% "field") 1 [.parameter 0] [7, 0]) =
      pure (encode I.carrier (.primitive key% "field") (evaluate (F := Element I) w witness own)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show evaluate.typed.fills Arithmetic.vocabulary Below.linked 1 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (fun j => witness j, fun j => own j, ()) values
      (known := (witness, own, ())) (.loose rfl (.loose rfl .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `Below` a role computes a value. -/
theorem Below.known7 (w : Nat) (own1 : Element I) (own2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") own1, encode I.carrier (.primitive key% "field")
        own2]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.literal 2)) (.sequence [2, 0])) =
      pure (encode I.carrier (.sequence 2 fun _ => .primitive key% "field")
          (fun j => listed own1 [own2] j)) :=
  computed_list values

/-- At place 9 of `Below` the check passes just where the function is true. -/
theorem Below.known9 (known : Known I) (w : Nat)
    (claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (message : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [11, 0] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
        [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]]) claim,
        encode I.carrier (.sequence 2 fun _ => .primitive key% "field") (fun j => message j)]) :
    judgedBy I known (callMeaning (benchOf I Below.linked [w]).environment
        (benchOf I Below.linked [w]).naturals [] held 2 [.parameter 0] [11, 0] >>= checked) = pure
        () ↔
      Below.check (F := Element I) w (nth fun j =>
          ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth claim.2.1,
          (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) message = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Below.check.typed.fills Arithmetic.vocabulary Below.linked 2 = true by decide +kernel)
      known (sizes := [w]) (sizes_tidy rfl) rfl (claim, fun j => message j, ()) values
      (known := (((nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth
      claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) :
      (Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) × (Nat → Element I) ×
      ((Nat → Element I) × Element I × Unit) × Unit), message, ())) (.typed (.loose rfl .nil)) rfl

/-- At place 11 of `Below` a role computes a value. -/
theorem Below.known11 (w : Nat) (value : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        (fun j k => value j k)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [7])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun j => value 0 j : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [7]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 0, .literal 1],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [7]) = true by decide +kernel) rfl rfl
      (fun j k => value j k, ()) values (known := (value, ())) (.loose rfl .nil)

/-- At place 12 of `Below` a role calls `weights`. -/
theorem Below.known12 (w : Nat) (value : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence w fun _ => .primitive key% "field") (fun j => value j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 3 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) w value j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary Below.linked 3 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (fun j => value j, ()) values (known := (value, ()))
      (.loose rfl .nil)

/-- At place 13 of `Below` a role computes a value. -/
theorem Below.known13 (w : Nat) (value : Nat → Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [9] = some
        [encode I.carrier (.sequence 2 fun _ => .sequence w fun _ => .primitive key% "field")
        (fun j k => value j k)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.parameter 0))
        (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
        [.sequence (.primitive key% "field") (.parameter 0)]⟩ [9])) =
      pure (encode I.carrier (.sequence w fun _ => .primitive key% "field")
          (fun j => value 1 j : Fin w → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.sequence (.primitive key% "field"))] (.sequence (.primitive key% "field"))))
      (naturals := [w]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [9]
      [.sequence (.sequence (.primitive key% "field") (.parameter 0)) (.literal 2)]
      (.sequence (.primitive key% "field") (.parameter 0))
      (.function key% "sequence.get" ⟨[.literal 1, .literal 0],
      [.sequence (.primitive key% "field") (.parameter 0)]⟩ [9]) = true by decide +kernel) rfl rfl
      (fun j k => value j k, ()) values (known := (value, ())) (.loose rfl .nil)

/-- At place 14 of `Below` a role calls `weights`. -/
theorem Below.known14 (w : Nat) (value : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.sequence w fun _ => .primitive key% "field") (fun j => value j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 3 [.parameter 0] [0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => weights (F := Element I) w value j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show weights.typed.fills Arithmetic.vocabulary Below.linked 3 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl (fun j => value j, ()) values (known := (value, ()))
      (.loose rfl .nil)

/-- At place 15 of `Below` a role calls `scaled`. -/
theorem Below.known15 (w : Nat) (value : Nat → Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 4] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => value j),
        encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 4 [.two (.parameter 0)]
        [0, 4]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => scaled (F := Element I) (2 ^ w) value coin j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show scaled.typed.fills Arithmetic.vocabulary Below.linked 4 = true by decide +kernel)
      (sizes := [2 ^ w]) (sizes_tidy rfl) rfl (fun j => value j, coin, ()) values
      (known := (value, coin, ())) (.loose rfl (.typed .nil))

/-- At place 16 of `Below` a role calls `plus`. -/
theorem Below.known16 (w : Nat) (value1 : Nat → Element I) (value2 : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 0] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => value1 j),
        encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => value2 j)])
        :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.call (.sequence (.primitive key% "field") (.two (.parameter 0))) 5 [.two (.parameter 0)]
        [3, 0]) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => plus (F := Element I) (2 ^ w) value1 value2 j)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show plus.typed.fills Arithmetic.vocabulary Below.linked 5 = true by decide +kernel)
      (sizes := [2 ^ w]) (sizes_tidy rfl) rfl (fun j => value1 j, fun j => value2 j, ()) values
      (known := (value1, value2, ())) (.loose rfl (.loose rfl .nil))

/-- At place 17 of `Below` a role computes a value. -/
theorem Below.known17 (w : Nat) (message : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.sequence 2 fun _ => .primitive key% "field") (fun j => message j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 0, .literal 1], [.primitive key% "field"]⟩ [7])) =
      pure (encode I.carrier (.primitive key% "field") (message 0 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.literal 1) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [w])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [7]
      [.sequence (.primitive key% "field") (.literal 2)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 0, .literal 1], [.primitive key% "field"]⟩ [7]) =
      true by decide +kernel) rfl rfl (fun j => message j, ()) values (known := (message, ()))
      (.loose rfl .nil)

/-- At place 18 of `Below` a role computes a value. -/
theorem Below.known18 (w : Nat) (message : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8] = some
        [encode I.carrier (.sequence 2 fun _ => .primitive key% "field") (fun j => message j)]) :
    actionMeaning (benchOf I Below.linked [w]) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 1, .literal 0], [.primitive key% "field"]⟩ [8])) =
      pure (encode I.carrier (.primitive key% "field") (message 1 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 1) (.literal 0) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [w])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [8]
      [.sequence (.primitive key% "field") (.literal 2)] (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 1, .literal 0], [.primitive key% "field"]⟩ [8]) =
      true by decide +kernel) rfl rfl (fun j => message j, ()) values (known := (message, ()))
      (.loose rfl .nil)

/-! ## `Gates` -/

/-- The nodes of `Gates` are seen by the roles that speak. -/
theorem Gates.viewed : (Gates.linked.source.view
    (Demonstrandum.Source.Round.speakers Gates.linked)).isOk = true := by decide +kernel

omit [Declared v] [OfRing I] in
/-- At place 2 of `Gates` a role computes a value. -/
theorem Gates.known2 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field")
        (.parameter 0), .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0)))
        (.project 4 0)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) (fun k =>
          (((nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()) : Nat →
          Element I × (Nat → Element I) × (Nat → Element I) × Unit) k).1, fun l =>
          ((nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()) : Nat →
          Element I × (Nat → Element I) × (Nat → Element I) × Unit) k).2.1 l, fun l =>
          ((nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()) : Nat →
          Element I × (Nat → Element I) × (Nat → Element I) × Unit) k).2.2.1 l, ()))) :=
  loosened (past I) (shape := .sequence
      (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")])) (type := .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"]) (fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl, trivial⟩)
      (computed_part values rfl)

omit [Declared v] [OfRing I] in
/-- At place 3 of `Gates` a role computes a value. -/
theorem Gates.known3 (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.tuple [.sequence (.primitive key% "field") (.two (.parameter 0)),
        .primitive key% "field"]) (.project 5 1)) =
      pure (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"]) (fun j =>
          ((nth claim.2.1.1, claim.2.1.2.1, ()) : (Nat → Element I) × Element I × Unit).1 j,
          ((nth claim.2.1.1, claim.2.1.2.1, ()) : (Nat → Element I) × Element I × Unit).2.1, ())) :=
  loosened (past I) (shape := .tuple [.sequence (.primitive key% "field"), .primitive key% "field"])
      (type := .tuple [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"])
      ⟨fun _ => rfl, rfl, trivial⟩ (computed_part values rfl)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Gates` a role computes a value. -/
theorem Gates.known4 (w : Nat) (own : (Fin (2 ^ w) → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some
        [encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
        .primitive key% "field"]) own]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 0 0)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") own.1) :=
  computed_part values rfl

/-- At place 5 of `Gates` a role calls `wires`. -/
theorem Gates.known5 (w : Nat) (own : Nat → Element I × (Nat → Element I) × (Nat → Element I) ×
    Unit) (value : Nat → Element I) (witness : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0, 6] = some
        [encode I.carrier (.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) (fun j =>
        ((own j).1, fun k => (own j).2.1 k, fun k => (own j).2.2.1 k, ())), encode I.carrier
        (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => value j), encode I.carrier
        (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => witness j)]) :
    actionMeaning (benchOf I Gates.linked [w]) [] held
        (.call (.sequence (.sequence (.primitive key% "field") (.literal 3))
        (.mul (.literal 2) (.two (.mul (.literal 2) (.parameter 0))))) 0 [.parameter 0] [2, 0, 6]) =
      pure (encode I.carrier (.sequence (2 ^ (2 * w + 1)) fun _ => .sequence 3 fun _ =>
          .primitive key% "field") (fun j k => wires (F := Element I) w own value witness j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show wires.typed.fills Arithmetic.vocabulary Gates.linked 0 = true by decide +kernel)
      (sizes := [w]) (sizes_tidy rfl) rfl
      (fun j => ((own j).1, fun k => (own j).2.1 k, fun k => (own j).2.2.1 k, ()), fun j => value j,
      fun j => witness j, ()) values (known := (own, value, witness, ()))
      (.loose rfl (.loose rfl (.loose rfl .nil)))

/-! ## `OutputAt` -/

/-- The nodes of `OutputAt` are seen by the roles that speak. -/
theorem OutputAt.viewed : (OutputAt.linked.source.view
    (Demonstrandum.Source.Round.speakers OutputAt.linked)).isOk = true := by decide +kernel

omit [Declared v] [OfRing I] in
/-- At place 4 of `OutputAt` a role computes a value. -/
theorem OutputAt.known4 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [6] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.sequence (.sequence
        (.tuple [.primitive key% "field", .sequence (.primitive key% "field") (.parameter 0),
        .sequence (.primitive key% "field") (.parameter 0)]) (.two (.parameter 0))) (.parameter 1))
        (.project 6 0)) =
      pure (encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
          [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _
          => .primitive key% "field"]) (fun l h =>
          (((nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()) : Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) ×
          Unit) l h).1, fun h2 => ((nth fun j => nth fun k =>
          ((claim.1 j k).1, nth (claim.1 j k).2.1, nth (claim.1 j k).2.2.1, ()) : Nat → Nat →
          Element I × (Nat → Element I) × (Nat → Element I) × Unit) l h).2.1 h2, fun h2 =>
          ((nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()) : Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) ×
          Unit) l h).2.2.1 h2, ()))) :=
  loosened (past I) (shape := .sequence
      (.sequence (.tuple [.primitive key% "field", .sequence (.primitive key% "field"), .sequence
      (.primitive key% "field")]))) (type := .sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"]) (fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, trivial⟩)
      (computed_part values rfl)

omit [Declared v] [OfRing I] in
/-- At place 5 of `OutputAt` a role computes a value. -/
theorem OutputAt.known5 (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.compute (.sequence (.primitive key% "field") (.two (.parameter 0))) (.project 7 1)) =
      pure (encode I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field")
          (fun j => (nth claim.2.1 : Nat → Element I) j)) :=
  loosened (past I) (shape := .sequence (.primitive key% "field"))
      (type := .sequence (2 ^ w) fun _ => .primitive key% "field") (fun _ => rfl)
      (computed_part values rfl)

/-- At place 6 of `OutputAt` a role calls `below`. -/
theorem OutputAt.known6 (w n : Nat)
    (own1 : Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit)
    (own2 : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"]) (fun j k =>
        ((own1 j k).1, fun l => (own1 j k).2.1 l, fun l => (own1 j k).2.2.1 l, ())), encode
        I.carrier (.sequence (2 ^ w) fun _ => .primitive key% "field") (fun j => own2 j)]) :
    actionMeaning (benchOf I OutputAt.linked [w, n]) [] held
        (.call (.sequence (.sequence (.primitive key% "field") (.two (.parameter 0)))
        (.parameter 1)) 1 [.parameter 0, .parameter 1] [1, 0]) =
      pure (encode I.carrier (.sequence n fun _ => .sequence (2 ^ w) fun _ =>
          .primitive key% "field") (fun j k => below (F := Element I) w n own1 own2 j k)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show below.typed.fills Arithmetic.vocabulary OutputAt.linked 1 = true by decide +kernel)
      (sizes := [w, n]) (sizes_tidy rfl) rfl
      (fun j k => ((own1 j k).1, fun l => (own1 j k).2.1 l, fun l => (own1 j k).2.2.1 l, ()), fun j
      => own2 j, ()) values (known := (own1, own2, ())) (.loose rfl (.loose rfl .nil))

/-! ## `Pick` -/

/-- The nodes of `Pick` are seen by the roles that speak. -/
theorem Pick.viewed : (Pick.linked.source.view
    (Demonstrandum.Source.Round.speakers Pick.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Pick` calls no protocol. -/
theorem Pick.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Pick.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Pick.linked).trans
      (by decide +kernel)

/-- At place 2 of `Pick` a role computes a value. -/
theorem Pick.known2 (i : Nat) (claim : Fin i → Element I) (value : Nat → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [4, 0] = some
        [encode I.carrier (.sequence i fun _ => .primitive key% "field") claim, encode I.carrier
        (.sequence 1 fun _ => .primitive key% "field") (fun j => value j)]) :
    actionMeaning (benchOf I Pick.linked [i]) [] held
        (.compute (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
        (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
        [4, 0])) =
      pure (encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field")
          (fun j => if j < i then nth claim j else value (j - i) : Fin (i + 1) → Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.append (.parameter 0) (.literal 1) (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.sequence (.primitive key% "field"), .sequence (.primitive key% "field")]
      (.sequence (.primitive key% "field")))) (naturals := [i]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [4, 0]
      [.sequence (.primitive key% "field") (.parameter 0), .sequence (.primitive key% "field")
      (.literal 1)] (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))
      (.function key% "sequence.append" ⟨[.parameter 0, .literal 1], [.primitive key% "field"]⟩
      [4, 0]) = true by decide +kernel) rfl rfl (claim, fun j => value j, ()) values
      (known := ((nth claim : Nat → Element I), value, ())) (.typed (.loose rfl .nil))

/-! ## `Output` -/

/-- The nodes of `Output` are seen by the roles that speak. -/
theorem Output.viewed : (Output.linked.source.view
    (Demonstrandum.Source.Round.speakers Output.linked)).isOk = true := by decide +kernel

end

end QuodSchemes.SumCheckRules
