module

public import Demonstrandum.Source.Unsized.Computed
public import QuodSchemesTests.Support.RandomMultiple.Decided

/-!
# The steps that everyone takes in the protocols of the text `random_multiple`, where they run

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

/-- At place 1 of `Multiple` the check passes just where the function is true. -/
theorem Multiple.step1 (known : Known I) (claim : Element I) (message : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3, 0] = some
        [encode I.carrier (.primitive key% "field") claim, encode I.carrier
        (.primitive key% "field") message]) :
    judgedBy I known (callMeaning (benchOf I Multiple.linked []).environment
        (benchOf I Multiple.linked []).naturals [] held 0 [] [3, 0] >>= checked) = pure () ↔
      Multiple.check (F := Element I) claim message = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Multiple.check.typed.fills Arithmetic.vocabulary Multiple.linked 0 = true
      by decide +kernel) known (sizes := []) (sizes_tidy rfl) rfl (claim, message, ()) values
      (.typed (.typed .nil)) rfl

/-- At place 3 of `Multiple` everyone computes a value. -/
theorem Multiple.step3 (message : Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.primitive key% "field") message, encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Multiple.linked []) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0])) =
      pure (encode I.carrier (.primitive key% "field") (message * coin : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := []) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 0 0 [1, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [1, 0]) = true by decide +kernel) rfl rfl
      (message, coin, ()) values (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Multiple` everyone computes a value. -/
theorem Multiple.step4
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Multiple.linked []) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

/-- At place 1 of `Multiples` the check passes just where the function is true. -/
theorem Multiples.step1 (known : Known I) (n : Nat) (last : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1] = some [encode I.carrier (.primitive key% "field") last]) :
    judgedBy I known (callMeaning (benchOf I Multiples.linked [n]).environment
        (benchOf I Multiples.linked [n]).naturals [] held 0 [] [1] >>= checked) = pure () ↔
      is_zero (F := Element I) last = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show is_zero.typed.fills Arithmetic.vocabulary Multiples.linked 0 = true by decide +kernel)
      known (sizes := []) (sizes_tidy rfl) rfl (last, ()) values (.typed .nil) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 2 of `Multiples` everyone computes a value. -/
theorem Multiples.step2 (n : Nat)
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Multiples.linked [n]) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemesTests.Support.RandomMultipleRules
