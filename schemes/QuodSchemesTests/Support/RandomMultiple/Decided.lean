module

public import Demonstrandum.Source.Unsized.Round
public import QuodSchemesTests.Support.RandomMultiple.Decisions

/-!
# The protocols of the text `random_multiple` decide what their functions say

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Multiple.check` as typed code is its function. -/
theorem Multiple.check_value (claim : Element I) (message : Element I) :
    Multiple.check.typed.value (ring I.carrier) I.equal [] (claim, message, ()) = Multiple.check
        claim message :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `is_zero` as typed code is its function. -/
theorem is_zero_value (value : Element I) :
    is_zero.typed.value (ring I.carrier) I.equal [] (value, ()) = is_zero value :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Multiple` as typed code is its function. -/
theorem Multiple.judged_value (claim : Element I) (wire : Element I × Element I × Unit) :
    Multiple.judged.value (ring I.carrier) I.equal [] (claim, wire, ()) = Multiple.decision claim
        wire :=
  demand_eq rfl rfl (Multiple.check_value I _ _) rfl

/-- The typed code is the decision that projection gives for `Multiple`. -/
theorem Multiple.judged_is : Multiple.judged.decidesRound Arithmetic.vocabulary Multiple.linked =
    true := by decide +kernel

/-- **What `Multiple` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Multiple.decided (known : Known I) (claim : Element I) (wire : Element I × Element I × Unit)
    :
    judgedBy I known (linkedDecision I Multiple.linked []
        (encode I.carrier (.primitive key% "field") claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Multiple.decision (F := Element I) claim (wire.1, wire.2.1, ())).map
          fun out => encode I.carrier (.primitive key% "field") out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Multiple.judged)
      (root := Multiple.linked) (Bool.and_eq_true_iff.mp Multiple.judged_is).2 known (sizes := [])
      rfl claim wire (Multiple.judged_value I _ _)

/-- The type of the claim of `Multiple`, as an author writes it. -/
theorem Multiple.claimType : Source.Round.claimType Multiple.linked [] = .primitive key% "field" :=
  (Ty.tidy_eq [] [] Multiple.linked.source.signature.claim []).symm

/-- The wire of `Multiple`, with its types as an author writes them. -/
theorem Multiple.wireType : Source.Round.wire Multiple.linked [] =
    [.said (.primitive key% "field"), .drawn (.primitive key% "field")] :=
  wire_written (root := Multiple.linked)
      (entries := [(true, .primitive key% "field"), (false, .primitive key% "field")])
      (by decide +kernel) []

/-- The type of the output claim of `Multiple`, as an author writes it. -/
theorem Multiple.outputType : Source.Round.outputType Multiple.linked [] = .primitive key% "field"
    :=
  (Ty.tidy_eq [] [] Multiple.linked.source.signature.output []).symm

/-- **What the round `Multiple` gives**, at every size and wherever the arithmetic is that of a
ring, at types as an author writes them. -/
theorem Multiple.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (claim : Element I) (wire : Element I × Element I × Unit) :
    givesAt behind (Multiple.claimType) (Multiple.wireType) (Multiple.outputType) claim wire =
      (Multiple.decision (F := Element I) claim (wire.1, wire.2.1, ())).map fun out =>
          (out : Element I) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Multiple.judged)
      (root := Multiple.linked) Multiple.judged_is behind (sizes := []) rfl (Multiple.claimType)
      (Multiple.wireType) (Multiple.outputType) claim wire wire rfl (Multiple.judged_value I _ _) _
      fun _ _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Multiples` as typed code is its function. -/
theorem Multiples.judged_value (n : Nat) (claim : Element I)
    (wire : (Nat → (Element I × Element I × Unit) × Unit) × Unit) :
    Multiples.judged.value (ring I.carrier) I.equal [n] (claim, wire, ()) = Multiples.decision n
        claim wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Multiple.judged_value I _ _) fun _ => rfl)
      fun _ => demand_eq rfl rfl (is_zero_value I _) rfl

/-- The typed code is the decision that projection gives for `Multiples`. -/
theorem Multiples.judged_is : Multiples.judged.decides Arithmetic.vocabulary Multiples.linked = true
    := by decide +kernel

/-- **What `Multiples` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Multiples.decided (known : Known I) (n : Nat) (claim : Element I)
    (wire : (Fin n → (Element I × Element I × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I Multiples.linked [n]
        (encode I.carrier (.primitive key% "field") claim)
        (encode I.carrier (.tuple [.sequence n fun _ => .tuple
        [.tuple [.primitive key% "field", .primitive key% "field"]]]) wire)) =
      OptionT.mk (some ((Multiples.decision (F := Element I) n claim
          (nth fun j => (((wire.1 j).1.1, (wire.1 j).1.2.1, ()), ()), ())).map fun out => encode
          I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Multiples.judged)
      (root := Multiples.linked) Multiples.judged_is known (sizes := [n]) rfl claim wire
      (Multiples.judged_value I n _ _)

end

end QuodSchemesTests.Support.RandomMultipleRules
