module

public import Demonstrandum.Source.Unsized.Round
public import QuodSchemesTests.Support.Inverses.Decisions

/-!
# The protocols of the text `inverses` decide what their functions say

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `taken` as typed code is its function. -/
theorem taken_value (values : Element I × Element I × Unit) (factors : Element I × Element I × Unit)
    (element : Element I) :
    taken.typed.value (ring I.carrier) I.equal [] (values, factors, element, ()) = taken values
        factors element :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Divides` as typed code is its function. -/
theorem Divides.judged_value (claim : Element I × Element I × Unit)
    (wire : Element I × Element I × (Element I × Element I × Unit) × Unit) :
    Divides.judged.value (ring I.carrier) I.equal [] (claim, wire, ()) = Divides.decision claim wire
        :=
  demand_eq rfl rfl (taken_value I _ _ _) rfl

/-- The typed code is the decision that projection gives for `Divides`. -/
theorem Divides.judged_is : Divides.judged.decidesRound Arithmetic.vocabulary Divides.linked = true
    := by decide +kernel

/-- **What `Divides` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Divides.decided (known : Known I) (claim : Element I × Element I × Unit)
    (wire : Element I × Element I × (Element I × Element I × Unit) × Unit) :
    judgedBy I known (linkedDecision I Divides.linked []
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field", .tuple
        [.primitive key% "field", .primitive key% "field"]]) wire)) =
      OptionT.mk (some ((Divides.decision (F := Element I) (claim.1, claim.2.1, ())
          (wire.1, wire.2.1, (wire.2.2.1.1, wire.2.2.1.2.1, ()), ())).map fun out => encode
          I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Divides.judged)
      (root := Divides.linked) (Bool.and_eq_true_iff.mp Divides.judged_is).2 known (sizes := []) rfl
      claim wire (Divides.judged_value I _ _)

/-- The type of the claim of `Divides`, as an author writes it. -/
theorem Divides.claimType : Source.Round.claimType Divides.linked [] = .tuple
    [.primitive key% "field", .primitive key% "field"] :=
  (Ty.tidy_eq [] [] Divides.linked.source.signature.claim []).symm

/-- The wire of `Divides`, with its types as an author writes them. -/
theorem Divides.wireType : Source.Round.wire Divides.linked [] =
    [.said (.primitive key% "field"), .drawn (.primitive key% "field"), .said
    (.tuple [.primitive key% "field", .primitive key% "field"])] :=
  wire_written (root := Divides.linked)
      (entries := [(true, .primitive key% "field"), (false, .primitive key% "field"),
      (true, .tuple [.primitive key% "field", .primitive key% "field"])]) (by decide +kernel) []

/-- The type of the output claim of `Divides`, as an author writes it. -/
theorem Divides.outputType : Source.Round.outputType Divides.linked [] = .tuple [] :=
  (Ty.tidy_eq [] [] Divides.linked.source.signature.output []).symm

/-- **What the round `Divides` gives**, at every size and wherever the arithmetic is that of a ring,
at types as an author writes them. -/
theorem Divides.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (claim : Element I × Element I × Unit)
    (wire : Element I × Element I × (Element I × Element I × Unit) × Unit) :
    givesAt behind (Divides.claimType) (Divides.wireType) (Divides.outputType) claim wire =
      (Divides.decision (F := Element I) (claim.1, claim.2.1, ())
          (wire.1, wire.2.1, (wire.2.2.1.1, wire.2.2.1.2.1, ()), ())).map fun out => (out : Unit) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Divides.judged)
      (root := Divides.linked) Divides.judged_is behind (sizes := []) rfl (Divides.claimType)
      (Divides.wireType) (Divides.outputType) claim wire wire rfl (Divides.judged_value I _ _) _
      fun _ _ => rfl

end

end QuodSchemesTests.Support.InversesRules
