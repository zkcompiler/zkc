module

public import Demonstrandum.Source.Unsized.Round
public import QuodSchemesTests.Support.TwoRows.Decisions

/-!
# The protocols of the text `two_rows` decide what their functions say

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Scalar I)]
    [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]

omit [Declared v] [OfModule I] in
/-- The value of `Folded.check` as typed code is its function. -/
theorem Folded.check_value (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Nat → GroupElement I) × Unit) ×
    (GroupElement I × (Nat → GroupElement I) × Unit) × Unit)
    (message : GroupElement I × GroupElement I × Scalar I × Unit) :
    Folded.check.typed.value (operations I.carrier) I.equal [n] (claim, message, ()) = Folded.check
        n claim message :=
  (rfl)

omit [Declared v] [OfModule I] in
/-- The value of `Sums.check` as typed code is its function. -/
theorem Sums.check_value (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Nat → GroupElement I) × Unit) ×
    (GroupElement I × (Nat → GroupElement I) × Unit) × Unit)
    (output : GroupElement I × Scalar I × Unit) :
    Sums.check.typed.value (operations I.carrier) I.equal [n] (claim, output, ()) = Sums.check n
        claim output :=
  (rfl)

omit [Declared v] [OfModule I] in
/-- The value of the decision of `Folded` as typed code is its function. -/
theorem Folded.judged_value (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Nat → GroupElement I) × Unit) ×
    (GroupElement I × (Nat → GroupElement I) × Unit) × Unit)
    (wire : (GroupElement I × GroupElement I × Scalar I × Unit) × Scalar I × Unit) :
    Folded.judged.value (operations I.carrier) I.equal [n] (claim, wire, ()) = Folded.decision n
        claim wire :=
  demand_eq rfl rfl (Folded.check_value I _ _ _) rfl

/-- The typed code is the decision that projection gives for `Folded`. -/
theorem Folded.judged_is : Folded.judged.decidesRound PrimeGroup.vocabulary Folded.linked = true :=
    by decide +kernel

/-- **What `Folded` decides**, at every size and wherever the group is a module over its scalars. -/
theorem Folded.decided (known : Known I) (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    (wire : (GroupElement I × GroupElement I × Scalar I × Unit) × Scalar I × Unit) :
    judgedBy I known (linkedDecision I Folded.linked [n]
        (encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim)
        (encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
        .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Folded.decision (F := Scalar I) (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) ((wire.1.1, wire.1.2.1, wire.1.2.2.1, ()), wire.2.1, ())).map fun out => encode
          I.carrier (.tuple [.primitive key% "group", .primitive key% "field"]) out)) :=
  Judgement.judged_eq Declared.holds OfModule.agree (past I) (judgement := Folded.judged)
      (root := Folded.linked) (Bool.and_eq_true_iff.mp Folded.judged_is).2 known (sizes := [n]) rfl
      claim wire (Folded.judged_value I n _ _)

/-- The type of the claim of `Folded`, as an author writes it. -/
theorem Folded.claimType (n : Nat) : Source.Round.claimType Folded.linked [n] = .tuple
    [.primitive key% "group", .tuple
    [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
    [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]] :=
  (Ty.tidy_eq [n] [] Folded.linked.source.signature.claim []).symm

/-- The wire of `Folded`, with its types as an author writes them. -/
theorem Folded.wireType (n : Nat) : Source.Round.wire Folded.linked [n] =
    [.said (.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"]),
    .drawn (.primitive key% "field")] :=
  wire_written (root := Folded.linked)
      (entries := [(true, .tuple [.primitive key% "group", .primitive key% "group",
      .primitive key% "field"]), (false, .primitive key% "field")]) (by decide +kernel) [n]

/-- The type of the output claim of `Folded`, as an author writes it. -/
theorem Folded.outputType (n : Nat) : Source.Round.outputType Folded.linked [n] = .tuple
    [.primitive key% "group", .primitive key% "field"] :=
  (Ty.tidy_eq [n] [] Folded.linked.source.signature.output []).symm

/-- **What the round `Folded` gives**, at every size and wherever the group is a module over its
scalars, at types as an author writes them. -/
theorem Folded.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (n : Nat) (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    (wire : (GroupElement I × GroupElement I × Scalar I × Unit) × Scalar I × Unit) :
    givesAt behind (Folded.claimType n) (Folded.wireType n) (Folded.outputType n) claim wire =
      (Folded.decision (F := Scalar I) (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) ((wire.1.1, wire.1.2.1, wire.1.2.2.1, ()), wire.2.1, ())).map fun out =>
          (out : GroupElement I × Scalar I × Unit) :=
  Judgement.gives_eq Declared.holds OfModule.agree (past I) (judgement := Folded.judged)
      (root := Folded.linked) Folded.judged_is behind (sizes := [n]) rfl (Folded.claimType n)
      (Folded.wireType n) (Folded.outputType n) claim wire wire rfl (Folded.judged_value I n _ _) _
      fun _ _ => rfl

omit [Declared v] [OfModule I] in
/-- The value of the decision of `Sums` as typed code is its function. -/
theorem Sums.judged_value (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Nat → GroupElement I) × Unit) ×
    (GroupElement I × (Nat → GroupElement I) × Unit) × Unit)
    (wire : ((GroupElement I × GroupElement I × Scalar I × Unit) × Scalar I × Unit) × Unit) :
    Sums.judged.value (operations I.carrier) I.equal [n] (claim, wire, ()) = Sums.decision n claim
        wire :=
  ask_eq rfl rfl (Folded.judged_value I _ _ _) fun _ => demand_eq rfl rfl (Sums.check_value I _ _ _)
      rfl

/-- The typed code is the decision that projection gives for `Sums`. -/
theorem Sums.judged_is : Sums.judged.decides PrimeGroup.vocabulary Sums.linked = true :=
    by decide +kernel

/-- **What `Sums` decides**, at every size and wherever the group is a module over its scalars. -/
theorem Sums.decided (known : Known I) (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
    (wire : ((GroupElement I × GroupElement I × Scalar I × Unit) × Scalar I × Unit) × Unit) :
    judgedBy I known (linkedDecision I Sums.linked [n]
        (encode I.carrier (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim)
        (encode I.carrier (.tuple [.tuple
        [.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
        .primitive key% "field"]]) wire)) =
      OptionT.mk (some ((Sums.decision (F := Scalar I) (G := GroupElement I) n
          (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
          ()) (((wire.1.1.1, wire.1.1.2.1, wire.1.1.2.2.1, ()), wire.1.2.1, ()), ())).map fun out =>
          encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfModule.agree (past I) (judgement := Sums.judged)
      (root := Sums.linked) Sums.judged_is known (sizes := [n]) rfl claim wire
      (Sums.judged_value I n _ _)

omit [Declared v] [OfModule I] in
/-- The value of the decision of `Scalars` as typed code is its function. -/
theorem Scalars.judged_value (claim : Unit) (wire : Scalar I × Scalar I × Unit) :
    Scalars.judged.value (operations I.carrier) I.equal [] (claim, wire, ()) = Scalars.decision
        claim wire :=
  (rfl)

/-- The typed code is the decision that projection gives for `Scalars`. -/
theorem Scalars.judged_is : Scalars.judged.decidesRound PrimeGroup.vocabulary Scalars.linked = true
    := by decide +kernel

/-- **What `Scalars` decides**, at every size and wherever the group is a module over its scalars.
-/
theorem Scalars.decided (known : Known I) (claim : Unit) (wire : Scalar I × Scalar I × Unit) :
    judgedBy I known (linkedDecision I Scalars.linked [] (encode I.carrier (.tuple []) claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Scalars.decision (F := Scalar I) () (wire.1, wire.2.1, ())).map fun out =>
          encode I.carrier (.tuple []) out)) :=
  Judgement.judged_eq Declared.holds OfModule.agree (past I) (judgement := Scalars.judged)
      (root := Scalars.linked) (Bool.and_eq_true_iff.mp Scalars.judged_is).2 known (sizes := []) rfl
      claim wire (Scalars.judged_value I _ _)

/-- The type of the claim of `Scalars`, as an author writes it. -/
theorem Scalars.claimType : Source.Round.claimType Scalars.linked [] = .tuple [] :=
  (Ty.tidy_eq [] [] Scalars.linked.source.signature.claim []).symm

/-- The wire of `Scalars`, with its types as an author writes them. -/
theorem Scalars.wireType : Source.Round.wire Scalars.linked [] =
    [.said (.primitive key% "field"), .drawn (.primitive key% "field")] :=
  wire_written (root := Scalars.linked)
      (entries := [(true, .primitive key% "field"), (false, .primitive key% "field")])
      (by decide +kernel) []

/-- The type of the output claim of `Scalars`, as an author writes it. -/
theorem Scalars.outputType : Source.Round.outputType Scalars.linked [] = .tuple [] :=
  (Ty.tidy_eq [] [] Scalars.linked.source.signature.output []).symm

/-- **What the round `Scalars` gives**, at every size and wherever the group is a module over its
scalars, at types as an author writes them. -/
theorem Scalars.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (claim : Unit) (wire : Scalar I × Scalar I × Unit) :
    givesAt behind (Scalars.claimType) (Scalars.wireType) (Scalars.outputType) claim wire =
      (Scalars.decision (F := Scalar I) () (wire.1, wire.2.1, ())).map fun out => (out : Unit) :=
  Judgement.gives_eq Declared.holds OfModule.agree (past I) (judgement := Scalars.judged)
      (root := Scalars.linked) Scalars.judged_is behind (sizes := []) rfl (Scalars.claimType)
      (Scalars.wireType) (Scalars.outputType) claim wire wire rfl (Scalars.judged_value I _ _) _
      fun _ _ => rfl

omit [Declared v] [OfModule I] in
/-- The value of the decision of `Moved` as typed code is its function. -/
theorem Moved.judged_value (n : Nat)
    (claim : (GroupElement I × (Nat → GroupElement I) × Unit) × Scalar I × Unit)
    (wire : (Scalar I × (GroupElement I × (Nat → GroupElement I) × Unit) × Unit) × Scalar I × Unit)
    :
    Moved.judged.value (operations I.carrier) I.equal [n] (claim, wire, ()) = Moved.decision n claim
        wire :=
  (rfl)

/-- The typed code is the decision that projection gives for `Moved`. -/
theorem Moved.judged_is : Moved.judged.decidesRound PrimeGroup.vocabulary Moved.linked = true :=
    by decide +kernel

/-- **What `Moved` decides**, at every size and wherever the group is a module over its scalars. -/
theorem Moved.decided (known : Known I) (n : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    (wire : (Scalar I × (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) × Scalar I ×
    Unit) :
    judgedBy I known (linkedDecision I Moved.linked [n]
        (encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.tuple
        [.primitive key% "field", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]],
        .primitive key% "field"]) wire)) =
      OptionT.mk (some ((Moved.decision (F := Scalar I) (G := GroupElement I) n
          ((claim.1.1, nth claim.1.2.1, ()), claim.2.1, ())
          ((wire.1.1, (wire.1.2.1.1, nth wire.1.2.1.2.1, ()), ()), wire.2.1, ())).map fun out =>
          encode I.carrier (.tuple [.tuple
          [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
          .primitive key% "field"]) ((out.1.1, fun j => out.1.2.1 j, ()), out.2.1, ()))) :=
  Judgement.judged_eq Declared.holds OfModule.agree (past I) (judgement := Moved.judged)
      (root := Moved.linked) (Bool.and_eq_true_iff.mp Moved.judged_is).2 known (sizes := [n]) rfl
      claim wire (Moved.judged_value I n _ _)

/-- The type of the claim of `Moved`, as an author writes it. -/
theorem Moved.claimType (n : Nat) : Source.Round.claimType Moved.linked [n] = .tuple
    [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
    .primitive key% "field"] :=
  (Ty.tidy_eq [n] [] Moved.linked.source.signature.claim []).symm

/-- The wire of `Moved`, with its types as an author writes them. -/
theorem Moved.wireType (n : Nat) : Source.Round.wire Moved.linked [n] =
    [.said (.tuple [.primitive key% "field", .tuple
    [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]), .drawn
    (.primitive key% "field")] :=
  wire_written (root := Moved.linked)
      (entries := [(true, .tuple [.primitive key% "field", .tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]]),
      (false, .primitive key% "field")]) (by decide +kernel) [n]

/-- The type of the output claim of `Moved`, as an author writes it. -/
theorem Moved.outputType (n : Nat) : Source.Round.outputType Moved.linked [n] = .tuple
    [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
    .primitive key% "field"] :=
  (Ty.tidy_eq [n] [] Moved.linked.source.signature.output []).symm

/-- **What the round `Moved` gives**, at every size and wherever the group is a module over its
scalars, at types as an author writes them. -/
theorem Moved.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (n : Nat) (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    (wire : (Scalar I × (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) × Scalar I ×
    Unit) :
    givesAt behind (Moved.claimType n) (Moved.wireType n) (Moved.outputType n) claim wire =
      (Moved.decision (F := Scalar I) (G := GroupElement I) n
          ((claim.1.1, nth claim.1.2.1, ()), claim.2.1, ())
          ((wire.1.1, (wire.1.2.1.1, nth wire.1.2.1.2.1, ()), ()), wire.2.1, ())).map fun out =>
          (((out.1.1, fun j => out.1.2.1 j, ()), out.2.1, ()) :
          (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit) :=
  Judgement.gives_eq Declared.holds OfModule.agree (past I) (judgement := Moved.judged)
      (root := Moved.linked) Moved.judged_is behind (sizes := [n]) rfl (Moved.claimType n)
      (Moved.wireType n) (Moved.outputType n) claim wire wire rfl (Moved.judged_value I n _ _) _
      fun _ _ => rfl

omit [Declared v] [OfModule I] in
/-- The value of the decision of `Repeated` as typed code is its function. -/
theorem Repeated.judged_value (n rounds2 times : Nat)
    (claim : (GroupElement I × (Nat → GroupElement I) × Unit) × Scalar I × Unit)
    (wire : (Nat → (Scalar I × Scalar I × Unit) ×
    (Nat → ((Scalar I × (GroupElement I × (Nat → GroupElement I) × Unit) × Unit) × Scalar I × Unit)
    × Unit) × Unit) × Unit) :
    Repeated.judged.value (operations I.carrier) I.equal [n, rounds2, times] (claim, wire, ()) =
        Repeated.decision n rounds2 times claim wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Scalars.judged_value I _ _) fun _ => loop_eq
      rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (Moved.judged_value I _ _ _) fun _ => rfl) fun _ =>
      rfl) fun _ => rfl

/-- The typed code is the decision that projection gives for `Repeated`. -/
theorem Repeated.judged_is : Repeated.judged.decides PrimeGroup.vocabulary Repeated.linked = true :=
    by decide +kernel

/-- **What `Repeated` decides**, at every size and wherever the group is a module over its scalars.
-/
theorem Repeated.decided (known : Known I) (n rounds2 times : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
    (wire : (Fin rounds2 → (Scalar I × Scalar I × Unit) ×
    (Fin times → ((Scalar I × (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) × Scalar I
    × Unit) × Unit) × Unit) × Unit) :
    judgedBy I known (linkedDecision I Repeated.linked [n, rounds2, times]
        (encode I.carrier (.tuple [.tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim)
        (encode I.carrier (.tuple [.sequence rounds2 fun _ => .tuple
        [.tuple [.primitive key% "field", .primitive key% "field"], .sequence times fun _ => .tuple
        [.tuple [.tuple [.primitive key% "field", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]],
        .primitive key% "field"]]]]) wire)) =
      OptionT.mk (some ((Repeated.decision (F := Scalar I) (G := GroupElement I) n rounds2 times
          ((claim.1.1, nth claim.1.2.1, ()), claim.2.1, ())
          (nth fun j => (((wire.1 j).1.1, (wire.1 j).1.2.1, ()), nth fun k =>
          (((((wire.1 j).2.1 k).1.1.1, (((wire.1 j).2.1 k).1.1.2.1.1, nth
          ((wire.1 j).2.1 k).1.1.2.1.2.1, ()), ()), ((wire.1 j).2.1 k).1.2.1, ()), ()), ()),
          ())).map fun out => encode I.carrier
          (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
          .tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
          ((out.1.1, fun j => out.1.2.1 j, ()), (out.2.1.1, fun j => out.2.1.2.1 j, ()), ()))) :=
  Judgement.judged_eq Declared.holds OfModule.agree (past I) (judgement := Repeated.judged)
      (root := Repeated.linked) Repeated.judged_is known (sizes := [n, rounds2, times]) rfl claim
      wire (Repeated.judged_value I n rounds2 times _ _)

end

end QuodSchemesTests.Support.TwoRowsRules
