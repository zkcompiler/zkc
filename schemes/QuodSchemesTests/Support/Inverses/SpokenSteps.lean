module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemesTests.Support.Inverses.Nodes
public import QuodSchemesTests.Support.Inverses.Steps

/-!
# The steps of the roles that speak in the protocols of the text `inverses`, where they run

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

They say what a role computes of values without their lengths.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]

/-! ## `Divides` -/

/-- The nodes of `Divides` are seen by the roles that speak. -/
theorem Divides.viewed : (Divides.linked.source.view
    (Demonstrandum.Source.Round.speakers Divides.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Divides` calls no protocol. -/
theorem Divides.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Divides.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Divides.linked).trans
      (by decide +kernel)

/-- At place 3 of `Divides` a role computes a value. -/
theorem Divides.known3 (own : Element I) (coin : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") own, encode I.carrier (.primitive key% "field")
        coin]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])) =
      pure (encode I.carrier (.primitive key% "field") (own + coin : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.add", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 0 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := []) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 0 0 [2, 0]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.add" ⟨[], []⟩ [2, 0]) = true by decide +kernel) rfl rfl (own, coin, ())
      values (known := (own, coin, ())) (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 4 of `Divides` a role computes a value. -/
theorem Divides.known4 (witness : Element I × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [5] = some
        [encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) witness]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.project 5 0)) =
      pure (encode I.carrier (.primitive key% "field") witness.1) :=
  computed_part values rfl

/-- At place 5 of `Divides` a role computes a value. -/
theorem Divides.known5 (value : Element I) (own : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 1] = some
        [encode I.carrier (.primitive key% "field") value, encode I.carrier
        (.primitive key% "field") own]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 1])) =
      pure (encode I.carrier (.primitive key% "field") (value * own : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := []) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 0 0 [0, 1]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [0, 1]) = true by decide +kernel) rfl rfl
      (value, own, ()) values (known := (value, own, ())) (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 6 of `Divides` a role computes a value. -/
theorem Divides.known6 (witness : Element I × Element I × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [7] = some
        [encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) witness]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.project 7 1)) =
      pure (encode I.carrier (.primitive key% "field") witness.2.1) :=
  computed_part values rfl

/-- At place 7 of `Divides` a role computes a value. -/
theorem Divides.known7 (value : Element I) (own : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [0, 3] = some
        [encode I.carrier (.primitive key% "field") value, encode I.carrier
        (.primitive key% "field") own]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 3])) =
      pure (encode I.carrier (.primitive key% "field") (value * own : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.function (one :=
      ⟨key% "field.mul", [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field"⟩) (.at 2 rfl) [] (.at [0, 1] rfl) : Expr primitives
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")))
      (naturals := []) (indices := [])
      (show Expr.computes _ Arithmetic.vocabulary 0 0 [0, 3]
      [.primitive key% "field", .primitive key% "field"] (.primitive key% "field")
      (.function key% "field.mul" ⟨[], []⟩ [0, 3]) = true by decide +kernel) rfl rfl
      (value, own, ()) values (known := (value, own, ())) (.typed (.typed .nil))

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 8 of `Divides` a role computes a value. -/
theorem Divides.known8 (own1 : Element I) (own2 : Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2, 0] = some
        [encode I.carrier (.primitive key% "field") own1, encode I.carrier (.primitive key% "field")
        own2]) :
    actionMeaning (benchOf I Divides.linked []) [] held
        (.compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [2, 0])) =
      pure (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"])
          (own1, own2, ())) :=
  computed_tuple values

end

end QuodSchemesTests.Support.InversesRules
