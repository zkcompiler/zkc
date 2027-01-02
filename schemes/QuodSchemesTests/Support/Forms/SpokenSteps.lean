module

public import Demonstrandum.Source.Unsized.Speaking.Typed
public import QuodSchemesTests.Support.Forms.Nodes
public import QuodSchemesTests.Support.Forms.Steps

/-!
# The steps of the roles that speak in the protocols of the text `forms`, where they run

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.

They say what a role computes of values without their lengths.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]

/-! ## `Answers` -/

/-- The nodes of `Answers` are seen by the roles that speak. -/
theorem Answers.viewed : (Answers.linked.source.view
    (Demonstrandum.Source.Round.speakers Answers.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Answers` calls no protocol. -/
theorem Answers.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Answers.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Answers.linked).trans
      (by decide +kernel)

/-- At place 0 of `Answers` a role computes a value. -/
theorem Answers.known0 (message' : Nat) (claim : Fin (message' + 1) → Element I)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.sequence (message' + 1) fun _ => .primitive key% "field") claim]) :
    actionMeaning (benchOf I Answers.linked [message']) [] held
        (.compute (.primitive key% "field")
        (.function key% "sequence.get" ⟨[.literal 0, .parameter 0], [.primitive key% "field"]⟩ [2]))
        =
      pure (encode I.carrier (.primitive key% "field") (nth claim 0 : Element I)) :=
  Expr.computed_eq Declared.holds OfRing.agree (missing := past I)
      (expression := (.get (.literal 0) (.parameter 0) (.at 0 rfl) : Expr primitives
      [.sequence (.primitive key% "field")] (.primitive key% "field"))) (naturals := [message'])
      (indices := []) (show Expr.computes _ Arithmetic.vocabulary 1 0 [2]
      [.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))]
      (.primitive key% "field") (.function key% "sequence.get"
      ⟨[.literal 0, .parameter 0], [.primitive key% "field"]⟩ [2]) = true by decide +kernel) rfl rfl
      (claim, ()) values (known := ((nth claim : Nat → Element I), ())) (.typed .nil)

/-! ## `Powers` -/

/-- The nodes of `Powers` are seen by the roles that speak. -/
theorem Powers.viewed : (Powers.linked.source.view
    (Demonstrandum.Source.Round.speakers Powers.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Powers` calls no protocol. -/
theorem Powers.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Powers.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Powers.linked).trans
      (by decide +kernel)

/-! ## `Names` -/

/-- The nodes of `Names` are seen by the roles that speak. -/
theorem Names.viewed : (Names.linked.source.view
    (Demonstrandum.Source.Round.speakers Names.linked)).isOk = true := by decide +kernel

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- `Names` calls no protocol. -/
theorem Names.quiet : acceptsLinked ([] : List (Exported v × List Nat)) Names.linked = true :=
  (acceptsLinked_congr (one := ([] : List (Exported v × List Nat)))
      (other := ([] : List (Exported Arithmetic.vocabulary × List Nat))) rfl Names.linked).trans
      (by decide +kernel)

omit [Declared v] [OfRing I] in
/-- At place 0 of `Names` a role computes a value. -/
theorem Names.known0 (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [2] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes, .bytes]) claim]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool])
        (.project 2 0)) =
      pure (encode I.carrier (.tuple [.sequence (n + 1) fun _ => .bool, .bool])
          (fun j => ((nth claim.1.1, claim.1.2.1, ()) : (Nat → Bool) × Bool × Unit).1 j,
          ((nth claim.1.1, claim.1.2.1, ()) : (Nat → Bool) × Bool × Unit).2.1, ())) :=
  loosened (past I) (shape := .tuple [.sequence .bool, .bool])
      (type := .tuple [.sequence (n + 1) fun _ => .bool, .bool])
      ⟨fun _ => trivial, trivial, trivial⟩ (computed_part values rfl)

omit [Declared v] [OfRing I] in
/-- At place 1 of `Names` a role computes a value. -/
theorem Names.known1 (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit)
    {held : List (Val I.carrier)}
    (values : valuesAt held [3] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes, .bytes]) claim]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.sequence .bytes (.parameter 0)) (.project 3 1)) =
      pure (encode I.carrier (.sequence n fun _ => .bytes)
          (fun j => (nth claim.2.1 : Nat → ByteArray) j)) :=
  loosened (past I) (shape := .sequence .bytes) (type := .sequence n fun _ => .bytes)
      (fun _ => trivial) (computed_part values rfl)

omit [Declared v] [Ring (Element I)] [OfRing I] in
/-- At place 2 of `Names` a role computes a value. -/
theorem Names.known2 (n : Nat) (own1 : (Fin (n + 1) → Bool) × Bool × Unit)
    (own2 : Fin n → ByteArray)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.tuple [.sequence (n + 1) fun _ => .bool, .bool]) own1, encode I.carrier
        (.sequence n fun _ => .bytes) own2]) :
    actionMeaning (benchOf I Names.linked [n]) [] held
        (.compute (.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
        .sequence .bytes (.parameter 0)]) (.tuple [1, 0])) =
      pure (encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
          fun _ => .bytes]) (own1, own2, ())) :=
  computed_tuple values

/-- At place 5 of `Names` the check passes just where the function is true. -/
theorem Names.known5 (known : Known I) (n : Nat)
    (message : ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit) (coin : Bool)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes]) ((fun j => message.1.1 j, message.1.2.1, ()), fun j => message.2.1 j, ()),
        encode I.carrier .bool coin]) :
    judgedBy I known (callMeaning (benchOf I Names.linked [n]).environment
        (benchOf I Names.linked [n]).naturals [] held 0 [.parameter 0] [1, 0] >>= checked) = pure ()
        ↔
      Names.check n message coin = true :=
  Function.passes_iff Declared.holds OfRing.agree (missing := past I)
      (show Names.check.typed.fills Arithmetic.vocabulary Names.linked 0 = true by decide +kernel)
      known (sizes := [n]) (sizes_tidy rfl) rfl
      (((fun j => message.1.1 j, message.1.2.1, ()), fun j => message.2.1 j, ()), coin, ()) values
      (known := (message, coin, ())) (.loose rfl (.typed .nil)) rfl

/-- At place 8 of `Names` a role calls `newest`. -/
theorem Names.known8 (n : Nat) (value1 : Nat → ByteArray) (value2 : ByteArray)
    {held : List (Val I.carrier)}
    (values : valuesAt held [1, 0] = some
        [encode I.carrier (.sequence n fun _ => .bytes) (fun j => value1 j), encode I.carrier .bytes
        value2]) :
    actionMeaning (benchOf I Names.linked [n]) [] held (.call .bytes 1 [.parameter 0] [1, 0]) =
      pure (encode I.carrier .bytes (newest n value1 value2)) :=
  Function.called_eq Declared.holds OfRing.agree (missing := past I)
      (show newest.typed.fills Arithmetic.vocabulary Names.linked 1 = true by decide +kernel)
      (sizes := [n]) (sizes_tidy rfl) rfl (fun j => value1 j, value2, ()) values
      (known := (value1, value2, ())) (.loose rfl (.typed .nil))

end

end QuodSchemesTests.Support.FormsRules
