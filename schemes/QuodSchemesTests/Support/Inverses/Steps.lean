module

public import Demonstrandum.Source.Unsized.Computed
public import QuodSchemesTests.Support.Inverses.Decided

/-!
# The steps that everyone takes in the protocols of the text `inverses`, where they run

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

/-- At place 10 of `Divides` everyone computes a value. -/
theorem Divides.step10 (message : Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [8, 7] = some
        [encode I.carrier (.primitive key% "field") message, encode I.carrier
        (.primitive key% "field") coin]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [8, 7])) =
      pure (encode I.carrier (.primitive key% "field") (message + coin : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := []) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 0 0 [8, 7]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [8, 7]) = true by decide +kernel) rfl rfl
      (message, coin, ()) values (.typed (.typed .nil))

/-- At place 11 of `Divides` the check passes just where the function is true. -/
theorem Divides.step11 (known : Known I) (claim : Element I × Element I × Unit)
    (message : Element I × Element I × Unit) (value : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [13, 1, 0] = some
        [encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) claim, encode
        I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) message, encode
        I.carrier (.primitive key% "field") value]) :
    judgedBy I known (callMeaning (benchOf I Divides.linked []).environment
        (benchOf I Divides.linked []).naturals [] held 0 [] [13, 1, 0] >>= checked) = pure () ↔
      taken (F := Element I) (claim.1, claim.2.1, ()) (message.1, message.2.1, ()) value = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show taken.typed.fills Arithmetic.vocabulary Divides.linked 0 = true by decide +kernel) known
      (sizes := []) (sizes_tidy rfl) rfl (claim, message, value, ()) values
      (.typed (.typed (.typed .nil))) rfl

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 12 of `Divides` everyone computes a value. -/
theorem Divides.step12
    {held : List (Val I.carrier)} :
    actionMeaning (benchOf I Divides.linked []) [] held (.compute (.tuple []) (.tuple [])) =
      pure (encode I.carrier (.tuple []) ()) :=
  computed_tuple rfl

end

end QuodSchemesTests.Support.InversesRules
