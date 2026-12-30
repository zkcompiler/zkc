module

public import Demonstrandum.Source.Unsized.Round
public import QuodSchemes.SumCheck.Decisions

/-!
# The protocols of the text `sum_check` decide what their functions say

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Round.check` as typed code is its function. -/
theorem Round.check_value (d i m : Nat) (claim : (Nat → Element I) × Element I × Unit)
    (message : Nat → Element I) :
    Round.check.typed.value (ring I.carrier) I.equal [d, i, m] (claim, message, ()) = Round.check d
        i m claim message :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Sum.check` as typed code is its function. -/
theorem Sum.check_value (d n : Nat) (claim : (Nat → Nat → Element I) × Element I × Unit)
    (output : (Nat → Element I) × Element I × Unit) :
    Sum.check.typed.value (ring I.carrier) I.equal [d, n] (claim, output, ()) = Sum.check d n claim
        output :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `layered` as typed code is its function. -/
theorem layered_value (m : Nat) (place : Nat → Element I) (point : Nat → Element I)
    (low : Element I) (high : Element I) (last : Element I) :
    layered.typed.value (ring I.carrier) I.equal [m] (place, point, low, high, last, ()) = layered m
        place point low high last :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Product.check` as typed code is its function. -/
theorem Product.check_value (n : Nat) (claim : (Nat → Element I) × Element I × Unit)
    (last : (Nat → Element I) × Element I × Unit) :
    Product.check.typed.value (ring I.carrier) I.equal [n] (claim, last, ()) = Product.check n claim
        last :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Below.check` as typed code is its function. -/
theorem Below.check_value (w : Nat)
    (claim : (Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) × (Nat → Element I) ×
    ((Nat → Element I) × Element I × Unit) × Unit) (message : Nat → Element I) :
    Below.check.typed.value (ring I.carrier) I.equal [w] (claim, message, ()) = Below.check w claim
        message :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `OutputAt.check` as typed code is its function. -/
theorem OutputAt.check_value (w n : Nat)
    (claim : (Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) ×
    (Nat → Element I) × (Nat → Element I) × Element I × Unit)
    (last : (Nat → Element I) × Element I × Unit) :
    OutputAt.check.typed.value (ring I.carrier) I.equal [w, n] (claim, last, ()) = OutputAt.check w
        n claim last :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Round` as typed code is its function. -/
theorem Round.judged_value (d i m : Nat) (claim : (Nat → Element I) × Element I × Unit)
    (wire : (Nat → Element I) × Element I × Unit) :
    Round.judged.value (ring I.carrier) I.equal [d, i, m] (claim, wire, ()) = Round.decision d i m
        claim wire :=
  demand_eq rfl rfl (Round.check_value I _ _ _ _ _) rfl

/-- The typed code is the decision that projection gives for `Round`. -/
theorem Round.judged_is : Round.judged.decidesRound Arithmetic.vocabulary Round.linked = true :=
    by decide +kernel

/-- **What `Round` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Round.decided (known : Known I) (d i m : Nat)
    (claim : (Fin i → Element I) × Element I × Unit)
    (wire : (Fin (d + 1) → Element I) × Element I × Unit) :
    judgedBy I known (linkedDecision I Round.linked [d, i, m]
        (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.sequence (d + 1) fun _ => .primitive key% "field",
        .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Round.decision (F := Element I) d i m (nth claim.1, claim.2.1, ())
          (nth wire.1, wire.2.1, ())).map fun out => encode I.carrier
          (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Round.judged)
      (root := Round.linked) (Bool.and_eq_true_iff.mp Round.judged_is).2 known (sizes := [d, i, m])
      rfl claim wire (Round.judged_value I d i m _ _)

/-- The type of the claim of `Round`, as an author writes it. -/
theorem Round.claimType (d i m : Nat) : Source.Round.claimType Round.linked [d, i, m] = .tuple
    [.sequence i fun _ => .primitive key% "field", .primitive key% "field"] :=
  (Ty.tidy_eq [d, i, m] [] Round.linked.source.signature.claim []).symm

/-- The wire of `Round`, with its types as an author writes them. -/
theorem Round.wireType (d i m : Nat) : Source.Round.wire Round.linked [d, i, m] =
    [.said (.sequence (d + 1) fun _ => .primitive key% "field"), .drawn (.primitive key% "field")]
    :=
  wire_written (root := Round.linked)
      (entries := [(true, .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))),
      (false, .primitive key% "field")]) (by decide +kernel) [d, i, m]

/-- The type of the output claim of `Round`, as an author writes it. -/
theorem Round.outputType (d i m : Nat) : Source.Round.outputType Round.linked [d, i, m] = .tuple
    [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"] :=
  (Ty.tidy_eq [d, i, m] [] Round.linked.source.signature.output []).symm

/-- **What the round `Round` gives**, at every size and wherever the arithmetic is that of a ring,
at types as an author writes them. -/
theorem Round.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (d i m : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (wire : (Fin (d + 1) → Element I) × Element I × Unit) :
    givesAt behind (Round.claimType d i m) (Round.wireType d i m) (Round.outputType d i m) claim
        wire =
      (Round.decision (F := Element I) d i m (nth claim.1, claim.2.1, ())
          (nth wire.1, wire.2.1, ())).map fun out =>
          ((fun j => out.1 j, out.2.1, ()) : (Fin (i + 1) → Element I) × Element I × Unit) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Round.judged)
      (root := Round.linked) Round.judged_is behind (sizes := [d, i, m]) rfl (Round.claimType d i m)
      (Round.wireType d i m) (Round.outputType d i m) claim wire wire rfl
      (Round.judged_value I d i m _ _) _ fun _ _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `SumCheck` as typed code is its function. -/
theorem SumCheck.judged_value (d n : Nat) (claim : Element I)
    (wire : (Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) :
    SumCheck.judged.value (ring I.carrier) I.equal [d, n] (claim, wire, ()) = SumCheck.decision d n
        claim wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Round.judged_value I _ _ _ _ _) fun _ => rfl)
      fun _ => rfl

/-- The typed code is the decision that projection gives for `SumCheck`. -/
theorem SumCheck.judged_is : SumCheck.judged.decides Arithmetic.vocabulary SumCheck.linked = true :=
    by decide +kernel

/-- **What `SumCheck` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem SumCheck.decided (known : Known I) (d n : Nat) (claim : Element I)
    (wire : (Fin n → ((Fin (d + 1) → Element I) × Element I × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I SumCheck.linked [d, n]
        (encode I.carrier (.primitive key% "field") claim)
        (encode I.carrier (.tuple [.sequence n fun _ => .tuple
        [.tuple [.sequence (d + 1) fun _ => .primitive key% "field", .primitive key% "field"]]])
        wire)) =
      OptionT.mk (some ((SumCheck.decision (F := Element I) d n claim
          (nth fun j => ((nth (wire.1 j).1.1, (wire.1 j).1.2.1, ()), ()), ())).map fun out => encode
          I.carrier (.tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := SumCheck.judged)
      (root := SumCheck.linked) SumCheck.judged_is known (sizes := [d, n]) rfl claim wire
      (SumCheck.judged_value I d n _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Sum` as typed code is its function. -/
theorem Sum.judged_value (d n : Nat) (claim : (Nat → Nat → Element I) × Element I × Unit)
    (wire : ((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) × Unit) :
    Sum.judged.value (ring I.carrier) I.equal [d, n] (claim, wire, ()) = Sum.decision d n claim wire
        :=
  ask_eq rfl rfl (SumCheck.judged_value I _ _ _ _) fun _ => demand_eq rfl rfl
      (Sum.check_value I _ _ _ _) rfl

/-- The typed code is the decision that projection gives for `Sum`. -/
theorem Sum.judged_is : Sum.judged.decides Arithmetic.vocabulary Sum.linked = true :=
    by decide +kernel

/-- **What `Sum` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Sum.decided (known : Known I) (d n : Nat)
    (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    (wire : ((Fin n → ((Fin (d + 1) → Element I) × Element I × Unit) × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I Sum.linked [d, n]
        (encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ =>
        .primitive key% "field", .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.tuple
        [.sequence n fun _ => .tuple [.tuple
        [.sequence (d + 1) fun _ => .primitive key% "field", .primitive key% "field"]]]]) wire)) =
      OptionT.mk (some ((Sum.decision (F := Element I) d n
          (nth fun j => nth (claim.1 j), claim.2.1, ())
          ((nth fun j => ((nth (wire.1.1 j).1.1, (wire.1.1 j).1.2.1, ()), ()), ()), ())).map fun out
          => encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Sum.judged)
      (root := Sum.linked) Sum.judged_is known (sizes := [d, n]) rfl claim wire
      (Sum.judged_value I d n _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Join` as typed code is its function. -/
theorem Join.judged_value (i : Nat)
    (claim : (Nat → Element I) × ((Nat → Element I) × Element I × Unit) × Unit)
    (wire : Element I × Element I × Element I × Unit) :
    Join.judged.value (ring I.carrier) I.equal [i] (claim, wire, ()) = Join.decision i claim wire :=
  demand_eq rfl rfl (layered_value I _ _ _ _ _ _) rfl

/-- The typed code is the decision that projection gives for `Join`. -/
theorem Join.judged_is : Join.judged.decidesRound Arithmetic.vocabulary Join.linked = true :=
    by decide +kernel

/-- **What `Join` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Join.decided (known : Known I) (i : Nat)
    (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit)
    (wire : Element I × Element I × Element I × Unit) :
    judgedBy I known (linkedDecision I Join.linked [i]
        (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]]) claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field",
        .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Join.decision (F := Element I) i
          (nth claim.1, (nth claim.2.1.1, claim.2.1.2.1, ()), ())
          (wire.1, wire.2.1, wire.2.2.1, ())).map fun out => encode I.carrier
          (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Join.judged)
      (root := Join.linked) (Bool.and_eq_true_iff.mp Join.judged_is).2 known (sizes := [i]) rfl
      claim wire (Join.judged_value I i _ _)

/-- The type of the claim of `Join`, as an author writes it. -/
theorem Join.claimType (i : Nat) : Source.Round.claimType Join.linked [i] = .tuple
    [.sequence i fun _ => .primitive key% "field", .tuple
    [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]] :=
  (Ty.tidy_eq [i] [] Join.linked.source.signature.claim []).symm

/-- The wire of `Join`, with its types as an author writes them. -/
theorem Join.wireType (i : Nat) : Source.Round.wire Join.linked [i] =
    [.said (.primitive key% "field"), .said (.primitive key% "field"), .drawn
    (.primitive key% "field")] :=
  wire_written (root := Join.linked)
      (entries := [(true, .primitive key% "field"), (true, .primitive key% "field"),
      (false, .primitive key% "field")]) (by decide +kernel) [i]

/-- The type of the output claim of `Join`, as an author writes it. -/
theorem Join.outputType (i : Nat) : Source.Round.outputType Join.linked [i] = .tuple
    [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"] :=
  (Ty.tidy_eq [i] [] Join.linked.source.signature.output []).symm

/-- **What the round `Join` gives**, at every size and wherever the arithmetic is that of a ring, at
types as an author writes them. -/
theorem Join.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (i : Nat) (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit)
    (wire : Element I × Element I × Element I × Unit) :
    givesAt behind (Join.claimType i) (Join.wireType i) (Join.outputType i) claim wire =
      (Join.decision (F := Element I) i (nth claim.1, (nth claim.2.1.1, claim.2.1.2.1, ()), ())
          (wire.1, wire.2.1, wire.2.2.1, ())).map fun out =>
          ((fun j => out.1 j, out.2.1, ()) : (Fin (i + 1) → Element I) × Element I × Unit) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Join.judged)
      (root := Join.linked) Join.judged_is behind (sizes := [i]) rfl (Join.claimType i)
      (Join.wireType i) (Join.outputType i) claim wire wire rfl (Join.judged_value I i _ _) _ fun _
      _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Layer` as typed code is its function. -/
theorem Layer.judged_value (i : Nat) (claim : (Nat → Element I) × Element I × Unit)
    (wire : ((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) ×
    (Element I × Element I × Element I × Unit) × Unit) :
    Layer.judged.value (ring I.carrier) I.equal [i] (claim, wire, ()) = Layer.decision i claim wire
        :=
  ask_eq rfl rfl (SumCheck.judged_value I _ _ _ _) fun _ => ask_eq rfl rfl
      (Join.judged_value I _ _ _) fun _ => rfl

/-- The typed code is the decision that projection gives for `Layer`. -/
theorem Layer.judged_is : Layer.judged.decides Arithmetic.vocabulary Layer.linked = true :=
    by decide +kernel

/-- **What `Layer` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Layer.decided (known : Known I) (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (wire : ((Fin i → ((Fin 4 → Element I) × Element I × Unit) × Unit) × Unit) ×
    (Element I × Element I × Element I × Unit) × Unit) :
    judgedBy I known (linkedDecision I Layer.linked [i]
        (encode I.carrier (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.tuple
        [.sequence i fun _ => .tuple [.tuple
        [.sequence 4 fun _ => .primitive key% "field", .primitive key% "field"]]], .tuple
        [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]) wire)) =
      OptionT.mk (some ((Layer.decision (F := Element I) i (nth claim.1, claim.2.1, ())
          ((nth fun j => ((nth (wire.1.1 j).1.1, (wire.1.1 j).1.2.1, ()), ()), ()),
          (wire.2.1.1, wire.2.1.2.1, wire.2.1.2.2.1, ()), ())).map fun out => encode I.carrier
          (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Layer.judged)
      (root := Layer.linked) Layer.judged_is known (sizes := [i]) rfl claim wire
      (Layer.judged_value I i _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Product` as typed code is its function. -/
theorem Product.judged_value (n : Nat) (claim : (Nat → Element I) × Element I × Unit)
    (wire : (Nat → (((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) ×
    (Element I × Element I × Element I × Unit) × Unit) × Unit) × Unit) :
    Product.judged.value (ring I.carrier) I.equal [n] (claim, wire, ()) = Product.decision n claim
        wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Layer.judged_value I _ _ _) fun _ => rfl)
      fun _ => demand_eq rfl rfl (Product.check_value I _ _ _) rfl

/-- The typed code is the decision that projection gives for `Product`. -/
theorem Product.judged_is : Product.judged.decides Arithmetic.vocabulary Product.linked = true :=
    by decide +kernel

/-- **What `Product` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Product.decided (known : Known I) (n : Nat)
    (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    (wire : ((j : Fin n) → (((Fin j.val → ((Fin 4 → Element I) × Element I × Unit) × Unit) × Unit) ×
    (Element I × Element I × Element I × Unit) × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I Product.linked [n]
        (encode I.carrier (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
        .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.sequence n fun j => .tuple
        [.tuple [.tuple [.sequence j.val fun _ => .tuple
        [.tuple [.sequence 4 fun _ => .primitive key% "field", .primitive key% "field"]]], .tuple
        [.primitive key% "field", .primitive key% "field", .primitive key% "field"]]]]) wire)) =
      OptionT.mk (some ((Product.decision (F := Element I) n (nth claim.1, claim.2.1, ())
          (nth fun j => (((nth fun k => ((nth ((wire.1 j).1.1.1 k).1.1, ((wire.1 j).1.1.1 k).1.2.1,
          ()), ()), ()), ((wire.1 j).1.2.1.1, (wire.1 j).1.2.1.2.1, (wire.1 j).1.2.1.2.2.1, ()),
          ()), ()), ())).map fun out => encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Product.judged)
      (root := Product.linked) Product.judged_is known (sizes := [n]) rfl claim wire
      (Product.judged_value I n _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Below` as typed code is its function. -/
theorem Below.judged_value (w : Nat)
    (claim : (Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) × (Nat → Element I) ×
    ((Nat → Element I) × Element I × Unit) × Unit) (wire : (Nat → Element I) × Element I × Unit) :
    Below.judged.value (ring I.carrier) I.equal [w] (claim, wire, ()) = Below.decision w claim wire
        :=
  demand_eq rfl rfl (Below.check_value I _ _ _) rfl

/-- The typed code is the decision that projection gives for `Below`. -/
theorem Below.judged_is : Below.judged.decidesRound Arithmetic.vocabulary Below.linked = true :=
    by decide +kernel

/-- **What `Below` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Below.decided (known : Known I) (w : Nat)
    (claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (wire : (Fin 2 → Element I) × Element I × Unit) :
    judgedBy I known (linkedDecision I Below.linked [w]
        (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
        [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]]) claim)
        (encode I.carrier (.tuple [.sequence 2 fun _ => .primitive key% "field",
        .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Below.decision (F := Element I) w
          (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth
          claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) (nth wire.1, wire.2.1, ())).map
          fun out => encode I.carrier (.tuple
          [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Below.judged)
      (root := Below.linked) (Bool.and_eq_true_iff.mp Below.judged_is).2 known (sizes := [w]) rfl
      claim wire (Below.judged_value I w _ _)

/-- The type of the claim of `Below`, as an author writes it. -/
theorem Below.claimType (w : Nat) : Source.Round.claimType Below.linked [w] = .tuple
    [.sequence (2 ^ w) fun _ => .tuple
    [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
    .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
    [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]] :=
  (Ty.tidy_eq [w] [] Below.linked.source.signature.claim []).symm

/-- The wire of `Below`, with its types as an author writes them. -/
theorem Below.wireType (w : Nat) : Source.Round.wire Below.linked [w] =
    [.said (.sequence 2 fun _ => .primitive key% "field"), .drawn (.primitive key% "field")] :=
  wire_written (root := Below.linked)
      (entries := [(true, .sequence (.primitive key% "field") (.literal 2)),
      (false, .primitive key% "field")]) (by decide +kernel) [w]

/-- The type of the output claim of `Below`, as an author writes it. -/
theorem Below.outputType (w : Nat) : Source.Round.outputType Below.linked [w] = .tuple
    [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"] :=
  (Ty.tidy_eq [w] [] Below.linked.source.signature.output []).symm

/-- **What the round `Below` gives**, at every size and wherever the arithmetic is that of a ring,
at types as an author writes them. -/
theorem Below.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (w : Nat) (claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit)
    × (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (wire : (Fin 2 → Element I) × Element I × Unit) :
    givesAt behind (Below.claimType w) (Below.wireType w) (Below.outputType w) claim wire =
      (Below.decision (F := Element I) w
          (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth
          claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ()) (nth wire.1, wire.2.1, ())).map
          fun out => ((fun j => out.1 j, out.2.1, ()) : (Fin (2 ^ w) → Element I) × Element I ×
          Unit) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Below.judged)
      (root := Below.linked) Below.judged_is behind (sizes := [w]) rfl (Below.claimType w)
      (Below.wireType w) (Below.outputType w) claim wire wire rfl (Below.judged_value I w _ _) _
      fun _ _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Gates` as typed code is its function. -/
theorem Gates.judged_value (w : Nat)
    (claim : (Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) ×
    ((Nat → Element I) × Element I × Unit) × Unit)
    (wire : ((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Nat → Element I) × Element I × Unit) × Unit) :
    Gates.judged.value (ring I.carrier) I.equal [w] (claim, wire, ()) = Gates.decision w claim wire
        :=
  ask_eq rfl rfl (SumCheck.judged_value I _ _ _ _) fun _ => ask_eq rfl rfl
      (Below.judged_value I _ _ _) fun _ => rfl

/-- The typed code is the decision that projection gives for `Gates`. -/
theorem Gates.judged_is : Gates.judged.decides Arithmetic.vocabulary Gates.linked = true :=
    by decide +kernel

/-- **What `Gates` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Gates.decided (known : Known I) (w : Nat)
    (claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit)
    (wire : ((Fin (2 * w + 1) → ((Fin 4 → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Fin 2 → Element I) × Element I × Unit) × Unit) :
    judgedBy I known (linkedDecision I Gates.linked [w]
        (encode I.carrier (.tuple [.sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .tuple
        [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]]) claim)
        (encode I.carrier (.tuple [.tuple
        [.sequence (2 * w + 1) fun _ => .tuple
        [.tuple [.sequence 4 fun _ => .primitive key% "field", .primitive key% "field"]]], .tuple
        [.sequence 2 fun _ => .primitive key% "field", .primitive key% "field"]]) wire)) =
      OptionT.mk (some ((Gates.decision (F := Element I) w
          (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()),
          (nth claim.2.1.1, claim.2.1.2.1, ()), ())
          ((nth fun j => ((nth (wire.1.1 j).1.1, (wire.1.1 j).1.2.1, ()), ()), ()),
          (nth wire.2.1.1, wire.2.1.2.1, ()), ())).map fun out => encode I.carrier
          (.tuple [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"])
          (fun j => out.1 j, out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Gates.judged)
      (root := Gates.linked) Gates.judged_is known (sizes := [w]) rfl claim wire
      (Gates.judged_value I w _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `OutputAt` as typed code is its function. -/
theorem OutputAt.judged_value (w n : Nat)
    (claim : (Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) ×
    (Nat → Element I) × (Nat → Element I) × Element I × Unit)
    (wire : (Nat → (((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Nat → Element I) × Element I × Unit) × Unit) × Unit) × Unit) :
    OutputAt.judged.value (ring I.carrier) I.equal [w, n] (claim, wire, ()) = OutputAt.decision w n
        claim wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Gates.judged_value I _ _ _) fun _ => rfl)
      fun _ => demand_eq rfl rfl (OutputAt.check_value I _ _ _ _) rfl

/-- The typed code is the decision that projection gives for `OutputAt`. -/
theorem OutputAt.judged_is : OutputAt.judged.decides Arithmetic.vocabulary OutputAt.linked = true :=
    by decide +kernel

/-- **What `OutputAt` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem OutputAt.decided (known : Known I) (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit)
    (wire : (Fin n → (((Fin (2 * w + 1) → ((Fin 4 → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Fin 2 → Element I) × Element I × Unit) × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I OutputAt.linked [w, n]
        (encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
        fun _ => .primitive key% "field", .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.sequence n fun _ => .tuple
        [.tuple [.tuple [.sequence (2 * w + 1) fun _ => .tuple
        [.tuple [.sequence 4 fun _ => .primitive key% "field", .primitive key% "field"]]], .tuple
        [.sequence 2 fun _ => .primitive key% "field", .primitive key% "field"]]]]) wire)) =
      OptionT.mk (some ((OutputAt.decision (F := Element I) w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()), nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ())
          (nth fun j => (((nth fun k => ((nth ((wire.1 j).1.1.1 k).1.1, ((wire.1 j).1.1.1 k).1.2.1,
          ()), ()), ()), (nth (wire.1 j).1.2.1.1, (wire.1 j).1.2.1.2.1, ()), ()), ()), ())).map
          fun out => encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := OutputAt.judged)
      (root := OutputAt.linked) OutputAt.judged_is known (sizes := [w, n]) rfl claim wire
      (OutputAt.judged_value I w n _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Pick` as typed code is its function. -/
theorem Pick.judged_value (i : Nat) (claim : Nat → Element I) (wire : Element I × Unit) :
    Pick.judged.value (ring I.carrier) I.equal [i] (claim, wire, ()) = Pick.decision i claim wire :=
  (rfl)

/-- The typed code is the decision that projection gives for `Pick`. -/
theorem Pick.judged_is : Pick.judged.decidesRound Arithmetic.vocabulary Pick.linked = true :=
    by decide +kernel

/-- **What `Pick` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Pick.decided (known : Known I) (i : Nat) (claim : Fin i → Element I)
    (wire : Element I × Unit) :
    judgedBy I known (linkedDecision I Pick.linked [i]
        (encode I.carrier (.sequence i fun _ => .primitive key% "field") claim)
        (encode I.carrier (.tuple [.primitive key% "field"]) wire)) =
      OptionT.mk (some ((Pick.decision (F := Element I) i (nth claim) (wire.1, ())).map fun out =>
          encode I.carrier (.sequence (i + 1) fun _ => .primitive key% "field") (fun j => out j)))
          :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Pick.judged)
      (root := Pick.linked) (Bool.and_eq_true_iff.mp Pick.judged_is).2 known (sizes := [i]) rfl
      claim wire (Pick.judged_value I i _ _)

/-- The type of the claim of `Pick`, as an author writes it. -/
theorem Pick.claimType (i : Nat) : Source.Round.claimType Pick.linked [i] = .sequence i fun _ =>
    .primitive key% "field" :=
  (Ty.tidy_eq [i] [] Pick.linked.source.signature.claim []).symm

/-- The wire of `Pick`, with its types as an author writes them. -/
theorem Pick.wireType (i : Nat) : Source.Round.wire Pick.linked [i] =
    [.drawn (.primitive key% "field")] :=
  wire_written (root := Pick.linked) (entries := [(false, .primitive key% "field")])
      (by decide +kernel) [i]

/-- The type of the output claim of `Pick`, as an author writes it. -/
theorem Pick.outputType (i : Nat) : Source.Round.outputType Pick.linked [i] = .sequence (i + 1)
    fun _ => .primitive key% "field" :=
  (Ty.tidy_eq [i] [] Pick.linked.source.signature.output []).symm

/-- **What the round `Pick` gives**, at every size and wherever the arithmetic is that of a ring, at
types as an author writes them. -/
theorem Pick.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (i : Nat) (claim : Fin i → Element I) (wire : Element I × Unit) :
    givesAt behind (Pick.claimType i) (Pick.wireType i) (Pick.outputType i) claim wire =
      (Pick.decision (F := Element I) i (nth claim) (wire.1, ())).map fun out =>
          ((fun j => out j) : Fin (i + 1) → Element I) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Pick.judged)
      (root := Pick.linked) Pick.judged_is behind (sizes := [i]) rfl (Pick.claimType i)
      (Pick.wireType i) (Pick.outputType i) claim wire wire rfl (Pick.judged_value I i _ _) _ fun _
      _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Output` as typed code is its function. -/
theorem Output.judged_value (w n : Nat)
    (claim : (Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) × Unit) ×
    (Nat → Element I) × (Nat → Element I) × Unit)
    (wire : (Nat → (Element I × Unit) × Unit) ×
    ((Nat → (((Nat → ((Nat → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Nat → Element I) × Element I × Unit) × Unit) × Unit) × Unit) × Unit) :
    Output.judged.value (ring I.carrier) I.equal [w, n] (claim, wire, ()) = Output.decision w n
        claim wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Pick.judged_value I _ _ _) fun _ => rfl) fun _
      => ask_eq rfl rfl (OutputAt.judged_value I _ _ _ _) fun _ => rfl

/-- The typed code is the decision that projection gives for `Output`. -/
theorem Output.judged_is : Output.judged.decides Arithmetic.vocabulary Output.linked = true :=
    by decide +kernel

/-- **What `Output` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Output.decided (known : Known I) (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit)
    (wire : (Fin w → (Element I × Unit) × Unit) ×
    ((Fin n → (((Fin (2 * w + 1) → ((Fin 4 → Element I) × Element I × Unit) × Unit) × Unit) ×
    ((Fin 2 → Element I) × Element I × Unit) × Unit) × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I Output.linked [w, n]
        (encode I.carrier (.tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
        [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
        .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
        (2 ^ w) fun _ => .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.sequence w fun _ => .tuple [.tuple [.primitive key% "field"]],
        .tuple [.sequence n fun _ => .tuple
        [.tuple [.tuple [.sequence (2 * w + 1) fun _ => .tuple
        [.tuple [.sequence 4 fun _ => .primitive key% "field", .primitive key% "field"]]], .tuple
        [.sequence 2 fun _ => .primitive key% "field", .primitive key% "field"]]]]]) wire)) =
      OptionT.mk (some ((Output.decision (F := Element I) w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()), nth claim.2.1, nth claim.2.2.1, ())
          (nth fun j => (((wire.1 j).1.1, ()), ()),
          (nth fun j => (((nth fun k => ((nth ((wire.2.1.1 j).1.1.1 k).1.1,
          ((wire.2.1.1 j).1.1.1 k).1.2.1, ()), ()), ()),
          (nth (wire.2.1.1 j).1.2.1.1, (wire.2.1.1 j).1.2.1.2.1, ()), ()), ()), ()), ())).map
          fun out => encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Output.judged)
      (root := Output.linked) Output.judged_is known (sizes := [w, n]) rfl claim wire
      (Output.judged_value I w n _ _)

end

end QuodSchemes.SumCheckRules
