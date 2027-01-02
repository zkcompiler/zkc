module

public import Demonstrandum.Source.Unsized.Computed
public import QuodSchemesTests.Support.Forms.Decided

/-!
# The steps that everyone takes in the protocols of the text `forms`, where they run

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

/-- At place 2 of `Answers` the check passes just where the function is true. -/
theorem Answers.step2 (known : Known I) (message' : Nat)
    {held : List (Val I.carrier)} :
    judgedBy I known (callMeaning (benchOf I Answers.linked [message']).environment
        (benchOf I Answers.linked [message']).naturals [] held 0 [.parameter 0] [] >>= checked) =
        pure () ↔
      Answers.check1 message' = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Answers.check1.typed.fills Arithmetic.vocabulary Answers.linked 0 = true
      by decide +kernel) known (sizes := [message']) (sizes_tidy rfl) rfl () rfl .nil rfl

/-- At place 6 of `Answers` the check passes just where the function is true. -/
theorem Answers.step6 (known : Known I) (message' : Nat) (message1 : Element I)
    (message2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 3] = some
        [encode I.carrier (.primitive key% "field") message1, encode I.carrier
        (.primitive key% "field") message2]) :
    judgedBy I known (callMeaning (benchOf I Answers.linked [message']).environment
        (benchOf I Answers.linked [message']).naturals [] held 1 [] [1, 3] >>= checked) = pure () ↔
      check (F := Element I) message1 message2 = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show check.typed.fills Arithmetic.vocabulary Answers.linked 1 = true by decide +kernel) known
      (sizes := []) (sizes_tidy rfl) rfl (message1, message2, ()) values (.typed (.typed .nil)) rfl

/-- At place 7 of `Answers` the check passes just where the function is true. -/
theorem Answers.step7 (known : Known I) (message' : Nat) (message1 : Element I) (coin : Element I)
    (message2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 2, 1] = some
        [encode I.carrier (.primitive key% "field") message1, encode I.carrier
        (.primitive key% "field") coin, encode I.carrier (.primitive key% "field") message2]) :
    judgedBy I known (callMeaning (benchOf I Answers.linked [message']).environment
        (benchOf I Answers.linked [message']).naturals [] held 2 [.parameter 0] [3, 2, 1] >>=
        checked) = pure () ↔
      Answers.check2 (F := Element I) message' message1 coin message2 = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Answers.check2.typed.fills Arithmetic.vocabulary Answers.linked 2 = true
      by decide +kernel) known (sizes := [message']) (sizes_tidy rfl) rfl
      (message1, coin, message2, ()) values (.typed (.typed (.typed .nil))) rfl

/-- At place 8 of `Answers` everyone calls `plain`. -/
theorem Answers.step8 (message' : Nat) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some [encode I.carrier (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Answers.linked [message']) [] held
        (.call (.primitive key% "field") 3 [] [2]) =
      pure (encode I.carrier (.primitive key% "field") (FormsRules.plain (F := Element I) coin)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show FormsRules.plain.typed.fills Arithmetic.vocabulary Answers.linked 3 = true
      by decide +kernel) (sizes := []) (sizes_tidy rfl) rfl (coin, ()) values (.typed .nil)

/-- At place 9 of `Answers` everyone computes a value. -/
theorem Answers.step9 (message' : Nat) (message : Element I) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") message, encode I.carrier
        (.primitive key% "field") value]) :
    actionMeaning (benchOf I Answers.linked [message']) [] held
        (.compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0])) =
      pure (encode I.carrier .bool (decide (message = value) : Bool)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.equal .primitive (.at 0 rfl) (.at 1 rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] .bool)) (naturals := [message'])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [2, 0]
      [.primitive key% "field", .primitive key% "field"] .bool
      (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0]) = true by decide +kernel)
      rfl rfl (message, value, ()) values (.typed (.typed .nil))

/-- At place 10 of `Answers` the check passes just where the function is true. -/
theorem Answers.step10 (known : Known I) (message' : Nat) (value : Bool)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier .bool value]) :
    judgedBy I known (callMeaning (benchOf I Answers.linked [message']).environment
        (benchOf I Answers.linked [message']).naturals [] held 4 [] [0] >>= checked) = pure () ↔
      not_ value = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show not_.typed.fills Arithmetic.vocabulary Answers.linked 4 = true by decide +kernel) known
      (sizes := []) (sizes_tidy rfl) rfl (value, ()) values (.typed .nil) rfl

/-- At place 11 of `Answers` everyone calls `plain`. -/
theorem Answers.step11 (message' : Nat) (message : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some [encode I.carrier (.primitive key% "field") message]) :
    actionMeaning (benchOf I Answers.linked [message']) [] held
        (.call (.primitive key% "field") 3 [] [5]) =
      pure (encode I.carrier (.primitive key% "field") (FormsRules.plain (F := Element I) message))
          :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show FormsRules.plain.typed.fills Arithmetic.vocabulary Answers.linked 3 = true
      by decide +kernel) (sizes := []) (sizes_tidy rfl) rfl (message, ()) values (.typed .nil)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 12 of `Answers` everyone computes a value. -/
theorem Answers.step12 (message' : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Answers.linked [message']) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 2 of `Powers` everyone computes a value. -/
theorem Powers.step2 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Powers.linked [n]) [] held (.compute .nat (.natural (.literal 1))) =
      pure (encode I.carrier .nat (1 : Nat)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.natural 1 : Expr primitives [] .nat)) (naturals := [n]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [] [] .nat (.natural (.literal 1)) = true
      by decide +kernel) rfl rfl () rfl .nil

/-- At place 3 of `Powers` everyone computes a value. -/
theorem Powers.step3 (n : Nat) (value : Nat)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0] = some [encode I.carrier .nat value]) :
    actionMeaning (benchOf I Powers.linked [n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0])) =
      pure (encode I.carrier (.primitive key% "field") (((value : Nat) : Element I) : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one := ⟨key% "field.of", [.nat], .primitive key% "field"⟩)
      (.at 3 rfl) [] (.at [0] rfl) : Expr primitives [.nat] (.primitive key% "field")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [0] [.nat] (.primitive key% "field")
      (.function key% "field.of" ⟨[], []⟩ [0]) = true by decide +kernel) rfl rfl (value, ()) values
      (.typed .nil)

/-- At place 4.0 of `Powers` everyone computes a value. -/
theorem Powers.step4_0 (n i : Nat) (state : Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 4] = some
        [encode I.carrier (.primitive key% "field") state, encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Powers.linked [n]) [i, n - i - 1] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 4])) =
      pure (encode I.carrier (.primitive key% "field") (state * coin : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [n]) (indices := [i, n - i - 1])
      (show Expr.computes _ Arithmetic.vocabulary 1 2 [0, 4]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [0, 4]) = true by decide +kernel) rfl rfl
      (state, coin, ()) values (.typed (.typed .nil))

/-- At place 5 of `Powers` everyone computes a value. -/
theorem Powers.step5 (n : Nat) (last : Element I) (message : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 4] = some
        [encode I.carrier (.primitive key% "field") last, encode I.carrier (.primitive key% "field")
        message]) :
    actionMeaning (benchOf I Powers.linked [n]) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 4])) =
      pure (encode I.carrier (.primitive key% "field") (last * message : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := [n]) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 1 0 [1, 4]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [1, 4]) = true by decide +kernel) rfl rfl
      (last, message, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Powers` everyone computes a value. -/
theorem Powers.step6 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Powers.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 5 of `Names` the check passes just where the function is true. -/
theorem Names.step5 (known : Known I) (n : Nat)
    (message : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × Unit) (coin : Bool)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes]) message, encode I.carrier .bool coin]) :
    judgedBy I known (callMeaning (benchOf I Names.linked [n]).environment
        (benchOf I Names.linked [n]).naturals [] held 0 [.parameter 0] [1, 0] >>= checked) = pure ()
        ↔
      Names.check n ((nth message.1.1, message.1.2.1, ()), nth message.2.1, ()) coin = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Names.check.typed.fills Arithmetic.vocabulary Names.linked 0 = true by decide +kernel)
      known (sizes := [n]) (sizes_tidy rfl) rfl (message, coin, ()) values (.typed (.typed .nil))
      rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Names` everyone computes a value. -/
theorem Names.step6 (n : Nat) (message : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray)
    × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes]) message]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.sequence .bytes (.parameter 0)) (.project 1 1)) =
      pure (encode I.carrier (.sequence n fun _ => .bytes) message.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 7 of `Names` everyone computes a value. -/
theorem Names.step7 (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes, .bytes]) claim]) :
    actionMeaning (benchOf I Names.linked [n]) [] held (.compute .bytes (.project 8 2)) =
      pure (encode I.carrier .bytes claim.2.2.1) :=
  computed_part values rfl

/-- At place 8 of `Names` everyone calls `newest`. -/
theorem Names.step8 (n : Nat) (value1 : Fin n → ByteArray) (value2 : ByteArray)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence n fun _ => .bytes) value1, encode I.carrier .bytes value2]) :
    actionMeaning (benchOf I Names.linked [n]) [] held (.call .bytes 1 [.parameter 0] [1, 0]) =
      pure (encode I.carrier .bytes (newest n (nth value1) value2)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show newest.typed.fills Arithmetic.vocabulary Names.linked 1 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl (value1, value2, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 9 of `Names` everyone computes a value. -/
theorem Names.step9 (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [10] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes, .bytes]) claim]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.sequence .bytes (.parameter 0)) (.project 10 1)) =
      pure (encode I.carrier (.sequence n fun _ => .bytes) claim.2.1) :=
  computed_part values rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 10 of `Names` everyone computes a value. -/
theorem Names.step10 (n : Nat) (value1 : ByteArray) (value2 : Fin n → ByteArray)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier .bytes value1, encode I.carrier (.sequence n fun _ => .bytes) value2]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.tuple [.bytes, .sequence .bytes (.parameter 0)]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.bytes, .sequence n fun _ => .bytes]) (value1, value2, ())) :=
  computed_tuple values

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 11 of `Names` everyone computes a value. -/
theorem Names.step11 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Names.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemesTests.Support.FormsRules
