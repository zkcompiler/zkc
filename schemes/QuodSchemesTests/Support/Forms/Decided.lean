module

public import Demonstrandum.Source.Unsized.Round
public import QuodSchemesTests.Support.Forms.Decisions

/-!
# The protocols of the text `forms` decide what their functions say

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary
    QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

public section

variable {v : Vocabulary} [Declared v] (I : Interpretation v) [Ring (Element I)] [OfRing I]

omit [Declared v] [OfRing I] in
/-- The value of `Answers.check1` as typed code is its function. -/
theorem Answers.check1_value (message' : Nat) :
    Answers.check1.typed.value (ring I.carrier) I.equal [message'] () = Answers.check1 message' :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `check` as typed code is its function. -/
theorem check_value (x : Element I) (y : Element I) :
    check.typed.value (ring I.carrier) I.equal [] (x, y, ()) = check x y :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Answers.check2` as typed code is its function. -/
theorem Answers.check2_value (message' : Nat) (message : Element I) (coin : Element I)
    (message2 : Element I) :
    Answers.check2.typed.value (ring I.carrier) I.equal [message'] (message, coin, message2, ()) =
        Answers.check2 message' message coin message2 :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `not_` as typed code is its function. -/
theorem not_value' (x : Bool) :
    not_.typed.value (ring I.carrier) I.equal [] (x, ()) = not_ x :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of `Names.check` as typed code is its function. -/
theorem Names.check_value (n : Nat)
    (message : ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit) (coin : Bool) :
    Names.check.typed.value (ring I.carrier) I.equal [n] (message, coin, ()) = Names.check n message
        coin :=
  (rfl)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Answers` as typed code is its function. -/
theorem Answers.judged_value (message' : Nat) (claim : Nat → Element I)
    (wire : Element I × Element I × Element I × (Nat → Element I) × Unit) :
    Answers.judged.value (ring I.carrier) I.equal [message'] (claim, wire, ()) = Answers.decision
        message' claim wire :=
  demand_eq rfl rfl (Answers.check1_value I _)
      (demand_eq rfl rfl (check_value I _ _)
      (demand_eq rfl rfl (Answers.check2_value I _ _ _ _) (demand_eq rfl rfl (not_value' I _) rfl)))

/-- The typed code is the decision that projection gives for `Answers`. -/
theorem Answers.judged_is : Answers.judged.decidesRound Arithmetic.vocabulary Answers.linked = true
    := by decide +kernel

/-- **What `Answers` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Answers.decided (known : Known I) (message' : Nat) (claim : Fin (message' + 1) → Element I)
    (wire : Element I × Element I × Element I × (Fin (message' + 1) → Element I) × Unit) :
    judgedBy I known (linkedDecision I Answers.linked [message']
        (encode I.carrier (.sequence (message' + 1) fun _ => .primitive key% "field") claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field",
        .primitive key% "field", .sequence (message' + 1) fun _ => .primitive key% "field"]) wire))
        =
      OptionT.mk (some ((Answers.decision (F := Element I) message' (nth claim)
          (wire.1, wire.2.1, wire.2.2.1, nth wire.2.2.2.1, ())).map fun out => encode I.carrier
          (.primitive key% "field") out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Answers.judged)
      (root := Answers.linked) (Bool.and_eq_true_iff.mp Answers.judged_is).2 known
      (sizes := [message']) rfl claim wire (Answers.judged_value I message' _ _)

/-- The type of the claim of `Answers`, as an author writes it. -/
theorem Answers.claimType (message' : Nat) : Source.Round.claimType Answers.linked [message'] =
    .sequence (message' + 1) fun _ => .primitive key% "field" :=
  (Ty.tidy_eq [message'] [] Answers.linked.source.signature.claim []).symm

/-- The wire of `Answers`, with its types as an author writes them. -/
theorem Answers.wireType (message' : Nat) : Source.Round.wire Answers.linked [message'] =
    [.said (.primitive key% "field"), .drawn (.primitive key% "field"), .said
    (.primitive key% "field"), .said (.sequence (message' + 1) fun _ => .primitive key% "field")] :=
  wire_written (root := Answers.linked)
      (entries := [(true, .primitive key% "field"), (false, .primitive key% "field"),
      (true, .primitive key% "field"),
      (true, .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)))])
      (by decide +kernel) [message']

/-- The type of the output claim of `Answers`, as an author writes it. -/
theorem Answers.outputType (message' : Nat) : Source.Round.outputType Answers.linked [message'] =
    .primitive key% "field" :=
  (Ty.tidy_eq [message'] [] Answers.linked.source.signature.output []).symm

/-- **What the round `Answers` gives**, at every size and wherever the arithmetic is that of a ring,
at types as an author writes them. -/
theorem Answers.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (message' : Nat) (claim : Fin (message' + 1) → Element I)
    (wire : Element I × Element I × Element I × (Fin (message' + 1) → Element I) × Unit) :
    givesAt behind (Answers.claimType message') (Answers.wireType message')
        (Answers.outputType message') claim wire =
      (Answers.decision (F := Element I) message' (nth claim)
          (wire.1, wire.2.1, wire.2.2.1, nth wire.2.2.2.1, ())).map fun out => (out : Element I) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Answers.judged)
      (root := Answers.linked) Answers.judged_is behind (sizes := [message']) rfl
      (Answers.claimType message') (Answers.wireType message') (Answers.outputType message') claim
      wire wire rfl (Answers.judged_value I message' _ _) _ fun _ _ => rfl

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Powers` as typed code is its function. -/
theorem Powers.judged_value (n : Nat) (claim : Element I)
    (wire : Element I × Element I × (Nat → Unit) × Unit) :
    Powers.judged.value (ring I.carrier) I.equal [n] (claim, wire, ()) = Powers.decision n claim
        wire :=
  loop_eq rfl rfl rfl rfl (fun _ _ => rfl) fun _ => rfl

/-- The typed code is the decision that projection gives for `Powers`. -/
theorem Powers.judged_is : Powers.judged.decides Arithmetic.vocabulary Powers.linked = true :=
    by decide +kernel

/-- **What `Powers` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Powers.decided (known : Known I) (n : Nat) (claim : Element I)
    (wire : Element I × Element I × (Fin n → Unit) × Unit) :
    judgedBy I known (linkedDecision I Powers.linked [n]
        (encode I.carrier (.primitive key% "field") claim)
        (encode I.carrier (.tuple [.primitive key% "field", .primitive key% "field", .sequence n
        fun _ => .tuple []]) wire)) =
      OptionT.mk (some ((Powers.decision (F := Element I) n claim
          (wire.1, wire.2.1, nth wire.2.2.1, ())).map fun out => encode I.carrier
          (.primitive key% "field") out)) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Powers.judged)
      (root := Powers.linked) Powers.judged_is known (sizes := [n]) rfl claim wire
      (Powers.judged_value I n _ _)

omit [Declared v] [OfRing I] in
/-- The value of the decision of `Names` as typed code is its function. -/
theorem Names.judged_value (n : Nat)
    (claim : ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × ByteArray × Unit)
    (wire : (((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit) × Bool × Unit) :
    Names.judged.value (ring I.carrier) I.equal [n] (claim, wire, ()) = Names.decision n claim wire
        :=
  demand_eq rfl rfl (Names.check_value I _ _ _) rfl

/-- The typed code is the decision that projection gives for `Names`. -/
theorem Names.judged_is : Names.judged.decidesRound Arithmetic.vocabulary Names.linked = true :=
    by decide +kernel

/-- **What `Names` decides**, at every size and wherever the arithmetic is that of a ring. -/
theorem Names.decided (known : Known I) (n : Nat)
    (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit)
    (wire : (((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × Unit) × Bool × Unit) :
    judgedBy I known (linkedDecision I Names.linked [n]
        (encode I.carrier (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n
        fun _ => .bytes, .bytes]) claim)
        (encode I.carrier (.tuple [.tuple
        [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n fun _ => .bytes], .bool])
        wire)) =
      OptionT.mk (some ((Names.decision n
          ((nth claim.1.1, claim.1.2.1, ()), nth claim.2.1, claim.2.2.1, ())
          (((nth wire.1.1.1, wire.1.1.2.1, ()), nth wire.1.2.1, ()), wire.2.1, ())).map fun out =>
          encode I.carrier (.tuple [.bytes, .sequence n fun _ => .bytes])
          (out.1, fun j => out.2.1 j, ()))) :=
  Judgement.judged_eq Declared.holds OfRing.agree (past I) (judgement := Names.judged)
      (root := Names.linked) (Bool.and_eq_true_iff.mp Names.judged_is).2 known (sizes := [n]) rfl
      claim wire (Names.judged_value I n _ _)

/-- The type of the claim of `Names`, as an author writes it. -/
theorem Names.claimType (n : Nat) : Source.Round.claimType Names.linked [n] = .tuple
    [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n fun _ => .bytes, .bytes] :=
  (Ty.tidy_eq [n] [] Names.linked.source.signature.claim []).symm

/-- The wire of `Names`, with its types as an author writes them. -/
theorem Names.wireType (n : Nat) : Source.Round.wire Names.linked [n] =
    [.said (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n fun _ => .bytes]),
    .drawn .bool] :=
  wire_written (root := Names.linked)
      (entries := [(true, .tuple [.tuple
      [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool], .sequence .bytes
      (.parameter 0)]), (false, .bool)]) (by decide +kernel) [n]

/-- The type of the output claim of `Names`, as an author writes it. -/
theorem Names.outputType (n : Nat) : Source.Round.outputType Names.linked [n] = .tuple
    [.bytes, .sequence n fun _ => .bytes] :=
  (Ty.tidy_eq [n] [] Names.linked.source.signature.output []).symm

/-- **What the round `Names` gives**, at every size and wherever the arithmetic is that of a ring,
at types as an author writes them. -/
theorem Names.gives {At : Demonstrandum.OracleLabel → Type} (behind : Source.Round.Behind I At)
    (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray ×
    Unit) (wire : (((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × Unit) × Bool × Unit)
    :
    givesAt behind (Names.claimType n) (Names.wireType n) (Names.outputType n) claim wire =
      (Names.decision n ((nth claim.1.1, claim.1.2.1, ()), nth claim.2.1, claim.2.2.1, ())
          (((nth wire.1.1.1, wire.1.1.2.1, ()), nth wire.1.2.1, ()), wire.2.1, ())).map fun out =>
          ((out.1, fun j => out.2.1 j, ()) : ByteArray × (Fin n → ByteArray) × Unit) :=
  Judgement.gives_eq Declared.holds OfRing.agree (past I) (judgement := Names.judged)
      (root := Names.linked) Names.judged_is behind (sizes := [n]) rfl (Names.claimType n)
      (Names.wireType n) (Names.outputType n) claim wire wire rfl (Names.judged_value I n _ _) _
      fun _ _ => rfl

end

end QuodSchemesTests.Support.FormsRules
