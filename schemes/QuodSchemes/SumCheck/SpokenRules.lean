module

public import QuodSchemes.SumCheck.SpokenSteps

/-!
# The speaking rule of each protocol of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

The roles that speak pass, from what an author owes at the nodes.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Round` -/

/-- **What the speaking roles of `Round` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Round.Spoken (d i m : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (witness : Nat → Nat → Nat → Element I)
    (holds : (Fin (i + 1) → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop) : Prop
    :=
  Law.Spoken answers Round.exported [d, i, m]
      (claimType := .tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
      (outputType := .tuple [.sequence (i + 1) fun _ => .primitive key% "field",
      .primitive key% "field"]) (shapes :=
      [.sequence (.sequence (.sequence (.primitive key% "field")))])
      (others := [.sequence (.sequence (.primitive key% "field"))])
      [.sequence m fun _ => .sequence 2 fun _ => .sequence d fun _ => .primitive key% "field"]
      [.sequence m fun _ => .sequence d fun _ => .primitive key% "field"] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `Round` pass**, from what an author owes at its nodes. -/
theorem Round.spoken (d i m : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (witness : Nat → Nat → Nat → Element I)
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop}
    (passes : Round.check (F := Element I) d i m (nth claim.1, claim.2.1, ())
        (summed (F := Element I) d m witness) = true)
    (ended : ∀ coin : Element I, holds
        (fun j => if j < i then nth claim.1 j else coin, value (F := Element I) d
        (summed (F := Element I) d m witness) coin, ()) (fixed (F := Element I) d m witness coin))
    : Round.Spoken answers d i m claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Round.quiet Round.viewed rfl fun _ _ =>
      .own rfl rfl (Round.known0 d i m witness rfl) <|
      .said (Round.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Round.known2 _ d i m claim (summed (F := Element I) d m witness) rfl).mpr passes)
          <|
      .given (Round.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .shared rfl (Round.step4 I d i m claim rfl) <|
      .shared rfl (Round.step5 I d i m coin rfl) <|
      .shared rfl (Round.known6 d i m _ (fun _ => coin : Nat → Element I) rfl) <|
      .shared rfl (Round.known7 d i m (summed (F := Element I) d m witness) coin rfl) <|
      .shared rfl (Round.step8 I d i m _ _ rfl) <|
      .own rfl rfl (Round.known9 d i m witness coin rfl) <|
      .shared rfl (Round.step10 I d i m) <|
      .done ⟨((fun j => if j < i then nth claim.1 j else coin, value (F := Element I) d
          (summed (F := Element I) d m witness) coin, ()) : (Fin (i + 1) → Element I) × Element I ×
          Unit), (fixed (F := Element I) d m witness coin, ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Round` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Round.Passes {F : Type} [Ring F] [DecidableEq F] (d i m : Nat)
    (claim : (Fin i → F) × F × Unit) (witness : Nat → Nat → Nat → F)
    (holds : (Fin (i + 1) → F) × F × Unit → (Nat → Nat → F) → Prop) : Prop :=
  Round.check d i m (nth claim.1, claim.2.1, ()) (summed d m witness) = true ∧
      ∀ coin : F, holds (fun j => if j < i then nth claim.1 j else coin, value d
          (summed d m witness) coin, ()) (fixed d m witness coin)

/-- Where the steps of `Round` pass by the functions of the text, its speaking roles pass. -/
theorem Round.Passes.spoken {d i m : Nat} {claim : (Fin i → Element I) × Element I × Unit}
    {witness : Nat → Nat → Nat → Element I}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop}
    (passes : Round.Passes d i m claim witness holds) :
        Round.Spoken answers d i m claim witness holds :=
  Round.spoken answers d i m claim witness passes.1 passes.2

/-- What is left may say less. -/
theorem Round.Passes.mono {F : Type} [Ring F] [DecidableEq F] {d i m : Nat}
    {claim : (Fin i → F) × F × Unit} {witness : Nat → Nat → Nat → F}
    {holds less : (Fin (i + 1) → F) × F × Unit → (Nat → Nat → F) → Prop}
    (passes : Round.Passes d i m claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Round.Passes d i m claim witness less :=
  ⟨passes.1, fun coin => weaker _ _ (passes.2 coin)⟩

/-! ## `SumCheck` -/

/-- **What the speaking roles of `SumCheck` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev SumCheck.Spoken (d n : Nat) (claim : Element I) (witness : Nat → Nat → Element I)
    (holds : (Fin n → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop) : Prop :=
  Law.Spoken answers SumCheck.exported [d, n] (claimType := .primitive key% "field")
      (outputType := .tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"])
      (shapes := [.sequence (.sequence (.primitive key% "field"))])
      (others := [.sequence (.sequence (.primitive key% "field"))])
      [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field"]
      [.sequence 1 fun _ => .sequence d fun _ => .primitive key% "field"] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `SumCheck` pass**, from what an author owes at its nodes. -/
theorem SumCheck.spoken (d n : Nat) (claim : Element I) (witness : Nat → Nat → Element I)
    {kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop}
    (starts : kept 0 (fun j => repeated (F := Element I) 0 claim j, claim, ()) witness)
    (round : ∀ i, i < n → ∀ state state2, kept i state state2 → Round.Spoken answers d i
        (2 ^ (n - i - 1)) state (fun j k => state2 (j * 2 + k)) (kept (i + 1)))
    : SumCheck.Spoken answers d n claim witness (kept n) :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (SumCheck.callees answers) SumCheck.accepted
      SumCheck.viewed rfl fun _ long =>
      .shared rfl (SumCheck.step0 I d n claim rfl) <|
      .shared rfl (SumCheck.step1 I d n _ claim rfl) <|
      .rounds (count := n) rfl rfl rfl rfl rfl
          [.typed fun i => .tuple [.sequence i fun _ => .primitive key% "field",
          .primitive key% "field"], .loose (.sequence (.sequence (.primitive key% "field")))] [] rfl
        (fun i current => kept i current.1 current.2.1)
            (((fun j => repeated (F := Element I) 0 claim j, claim, ()) : (Fin 0 → Element I) ×
            Element I × Unit), witness, ()) rfl starts
        (fun i below ⟨state, state2, _⟩ known =>
          .own rfl rfl (SumCheck.known2_0 d n i state2 rfl) <|
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl
              (round i below state state2 known) fun _ output ⟨result, _⟩ known2 =>
          .done ⟨(output, result, ()), rfl, known2⟩)
        fun _ ⟨last, last2, _⟩ known =>
      .shared rfl (SumCheck.step3 I d n) <|
      .done ⟨last, (last2, ()), rfl, rfl, known⟩

/-- **The steps of `SumCheck` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left. A
protocol that it calls passes in the same words. A loop passes by what is kept between its rounds.
-/
abbrev SumCheck.Passes {F : Type} [Ring F] [DecidableEq F] (d n : Nat) (claim : F)
    (witness : Nat → Nat → F) (holds : (Fin n → F) × F × Unit → (Nat → Nat → F) → Prop) : Prop :=
  ∃ kept : (i : Nat) → (Fin i → F) × F × Unit → (Nat → Nat → F) → Prop,
      kept 0 (fun j => repeated 0 claim j, claim, ()) witness ∧
      (∀ i, i < n → ∀ state state2, kept i state state2 → Round.Passes d i (2 ^ (n - i - 1)) state
          (fun j k => state2 (j * 2 + k)) (kept (i + 1))) ∧
      ∀ last last2, kept n last last2 → holds last last2

/-- Where the steps of `SumCheck` pass by the functions of the text, its speaking roles pass. -/
theorem SumCheck.Passes.spoken {d n : Nat} {claim : Element I} {witness : Nat → Nat → Element I}
    {holds : (Fin n → Element I) × Element I × Unit → (Nat → Nat → Element I) → Prop}
    (passes : SumCheck.Passes d n claim witness holds) :
        SumCheck.Spoken answers d n claim witness holds :=
  have ⟨_, starts, round, ended⟩ := passes;
      (SumCheck.spoken answers d n claim witness starts
          (fun i below state state2 known => Round.Passes.spoken answers
          (round i below state state2 known))).mono fun last ⟨last2, _⟩ => ended last last2

/-- What is left may say less. -/
theorem SumCheck.Passes.mono {F : Type} [Ring F] [DecidableEq F] {d n : Nat} {claim : F}
    {witness : Nat → Nat → F} {holds less : (Fin n → F) × F × Unit → (Nat → Nat → F) → Prop}
    (passes : SumCheck.Passes d n claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        SumCheck.Passes d n claim witness less :=
  have ⟨kept, starts, round, ended⟩ := passes;
      ⟨kept, starts, round, fun last last2 known => weaker _ _ (ended last last2 known)⟩

/-! ## `Sum` -/

/-- **What the speaking roles of `Sum` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Sum.Spoken (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    (witness : Unit) (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Sum.exported [d, n]
      (claimType := .tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
      .primitive key% "field"]) (outputType := .tuple []) (shapes := [.tuple []])
      (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds
      output result.1

/-- **The speaking roles of `Sum` pass**, from what an author owes at its nodes. -/
theorem Sum.spoken (d n : Nat) (claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit)
    (witness : Unit)
    (sumCheck : SumCheck.Spoken answers d n claim.2.1 (nth fun j => nth (claim.1 j)) fun output _ =>
        Sum.check (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ())
        (nth output.1, output.2.1, ()) = true)
    : Sum.Spoken answers d n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (Sum.callees answers) Sum.accepted Sum.viewed rfl fun _
      long =>
      .shared rfl (Sum.step0 I d n claim rfl) <|
      .own rfl rfl (Sum.known1 d n claim rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl sumCheck fun _ output _ known =>
      .tell rfl ((Sum.step3 I _ d n claim output rfl).mpr known) <|
      .shared rfl (Sum.step4 I d n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Sum` pass**, over any ring and by the functions of the text alone: from a claim
and what the speaking roles know, each check is true. A protocol that it calls passes in the same
words. -/
abbrev Sum.Passes {F : Type} [Ring F] [DecidableEq F] (d n : Nat)
    (claim : (Fin (2 ^ n) → Fin d → F) × F × Unit) (_ : Unit) : Prop :=
  SumCheck.Passes d n claim.2.1 (nth fun j => nth (claim.1 j)) fun output _ => Sum.check d n
      (nth fun j => nth (claim.1 j), claim.2.1, ()) (nth output.1, output.2.1, ()) = true

/-- Where the steps of `Sum` pass by the functions of the text, its speaking roles pass. -/
theorem Sum.Passes.spoken {d n : Nat} {claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit}
    {witness : Unit}
    (passes : Sum.Passes d n claim witness) :
        Sum.Spoken answers d n claim witness fun _ _ => True :=
  Sum.spoken answers d n claim witness (SumCheck.Passes.spoken answers passes)

/-! ## `Join` -/

/-- **What the speaking roles of `Join` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Join.Spoken (i : Nat) (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit)
    × Unit) (witness : Nat → Nat → Element I)
    (holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Join.exported [i]
      (claimType := .tuple [.sequence i fun _ => .primitive key% "field", .tuple
      [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]])
      (outputType := .tuple [.sequence (i + 1) fun _ => .primitive key% "field",
      .primitive key% "field"]) (shapes := [.sequence (.sequence (.primitive key% "field"))])
      (others := [.tuple []]) [.sequence 1 fun _ => .sequence 3 fun _ => .primitive key% "field"]
      [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Join` pass**, from what an author owes at its nodes. -/
theorem Join.spoken (i : Nat) (claim : (Fin i → Element I) ×
    ((Fin i → Element I) × Element I × Unit) × Unit) (witness : Nat → Nat → Element I)
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop}
    (passes : layered (F := Element I) i (nth claim.1) (nth claim.2.1.1) (witness 0 1) (witness 0 2)
        claim.2.1.2.1 = true)
    (ended : ∀ coin : Element I, holds
        (fun j => if j < i then nth claim.2.1.1 j else coin, witness 0 1 + coin *
        (witness 0 2 - witness 0 1), ()) ())
    : Join.Spoken answers i claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Join.quiet Join.viewed rfl fun _ _ =>
      .own rfl rfl (Join.known0 i witness rfl) <|
      .own rfl rfl (Join.known1 i (witness 0) rfl) <|
      .said (Join.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .own rfl rfl (Join.known3 i (witness 0) rfl) <|
      .said (Join.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .shared rfl (Join.step5 I i claim rfl) <|
      .shared rfl (Join.step6 I i claim rfl) <|
      .shared rfl (Join.step7 I i _ rfl) <|
      .shared rfl (Join.step8 I i claim rfl) <|
      .shared rfl (Join.step9 I i _ rfl) <|
      .tell rfl ((Join.step10 I _ i _ _ _ _ _ rfl).mpr passes) <|
      .given (Join.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .shared rfl (Join.step12 I i claim rfl) <|
      .shared rfl (Join.step13 I i _ rfl) <|
      .shared rfl (Join.step14 I i coin rfl) <|
      .shared rfl (Join.known15 i _ (fun _ => coin : Nat → Element I) rfl) <|
      .shared rfl (Join.step16 I i _ _ rfl) <|
      .shared rfl (Join.step17 I i coin _ rfl) <|
      .shared rfl (Join.step18 I i _ _ rfl) <|
      .shared rfl (Join.step19 I i _ _ rfl) <|
      .shared rfl (Join.step20 I i) <|
      .done ⟨((fun j => if j < i then nth claim.2.1.1 j else coin, witness 0 1 + coin *
          (witness 0 2 - witness 0 1), ()) : (Fin (i + 1) → Element I) × Element I × Unit),
          ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Join` pass**, over any ring and by the functions of the text alone: from a claim
and what the speaking roles know, each check is true and `holds` holds of what is left, whatever the
coins are. -/
abbrev Join.Passes {F : Type} [Ring F] [DecidableEq F] (i : Nat)
    (claim : (Fin i → F) × ((Fin i → F) × F × Unit) × Unit) (witness : Nat → Nat → F)
    (holds : (Fin (i + 1) → F) × F × Unit → Unit → Prop) : Prop :=
  layered i (nth claim.1) (nth claim.2.1.1) (witness 0 1) (witness 0 2) claim.2.1.2.1 = true ∧
      ∀ coin : F, holds (fun j => if j < i then nth claim.2.1.1 j else coin, witness 0 1 + coin *
          (witness 0 2 - witness 0 1), ()) ()

/-- Where the steps of `Join` pass by the functions of the text, its speaking roles pass. -/
theorem Join.Passes.spoken {i : Nat}
    {claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit}
    {witness : Nat → Nat → Element I}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop}
    (passes : Join.Passes i claim witness holds) :
        Join.Spoken answers i claim witness holds :=
  Join.spoken answers i claim witness passes.1 passes.2

/-- What is left may say less. -/
theorem Join.Passes.mono {F : Type} [Ring F] [DecidableEq F] {i : Nat}
    {claim : (Fin i → F) × ((Fin i → F) × F × Unit) × Unit} {witness : Nat → Nat → F}
    {holds less : (Fin (i + 1) → F) × F × Unit → Unit → Prop}
    (passes : Join.Passes i claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Join.Passes i claim witness less :=
  ⟨passes.1, fun coin => weaker _ _ (passes.2 coin)⟩

/-! ## `Layer` -/

/-- **What the speaking roles of `Layer` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Layer.Spoken (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (witness : Nat → Element I) (holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop)
    : Prop :=
  Law.Spoken answers Layer.exported [i]
      (claimType := .tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
      (outputType := .tuple [.sequence (i + 1) fun _ => .primitive key% "field",
      .primitive key% "field"]) (shapes := [.sequence (.primitive key% "field")])
      (others := [.tuple []]) [.sequence (2 ^ (i + 1)) fun _ => .primitive key% "field"] [.tuple []]
      claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Layer` pass**, from what an author owes at its nodes. -/
theorem Layer.spoken (i : Nat) (claim : (Fin i → Element I) × Element I × Unit)
    (witness : Nat → Element I) {holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop}
    (sumCheck : SumCheck.Spoken answers 3 i claim.2.1
        (columns (F := Element I) (2 ^ i) (weights (F := Element I) i (nth claim.1))
        (fun j k => witness (j * 2 ^ i + k))) fun output result => Join.Spoken answers i
        (claim.1, output, ()) result fun output2 _ => holds output2 ())
    : Layer.Spoken answers i claim witness holds :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Layer.callees answers)
      Layer.accepted Layer.viewed rfl fun _ long =>
      .own rfl rfl (Layer.known0 i witness rfl) <|
      .shared rfl (Layer.step1 I i claim rfl) <|
      .own rfl rfl (Layer.known2 i claim rfl) <|
      .own rfl rfl (Layer.known3 i (nth claim.1 : Nat → Element I) rfl) <|
      .own rfl rfl (Layer.known4 i (weights (F := Element I) i (nth claim.1))
          (fun j k => witness (j * 2 ^ i + k) : Nat → Nat → Element I) rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl sumCheck fun _ output _ known =>
      .shared rfl (Layer.step6 I i claim rfl) <|
      .shared rfl (Layer.step7 I i _ output rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl known fun _ output2 _ known2 =>
      .shared rfl (Layer.step9 I i) <|
      .done ⟨output2, ((), ()), rfl, rfl, known2⟩

/-- **The steps of `Layer` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left. A
protocol that it calls passes in the same words. -/
abbrev Layer.Passes {F : Type} [Ring F] [DecidableEq F] (i : Nat) (claim : (Fin i → F) × F × Unit)
    (witness : Nat → F) (holds : (Fin (i + 1) → F) × F × Unit → Unit → Prop) : Prop :=
  SumCheck.Passes 3 i claim.2.1 (columns (2 ^ i) (weights i (nth claim.1))
      (fun j k => witness (j * 2 ^ i + k))) fun output result => Join.Passes i (claim.1, output, ())
      result fun output2 _ => holds output2 ()

/-- Where the steps of `Layer` pass by the functions of the text, its speaking roles pass. -/
theorem Layer.Passes.spoken {i : Nat} {claim : (Fin i → Element I) × Element I × Unit}
    {witness : Nat → Element I} {holds : (Fin (i + 1) → Element I) × Element I × Unit → Unit → Prop}
    (passes : Layer.Passes i claim witness holds) :
        Layer.Spoken answers i claim witness holds :=
  Layer.spoken answers i claim witness
      ((SumCheck.Passes.spoken answers passes).mono fun _ _ known => Join.Passes.spoken answers
      known)

/-- What is left may say less. -/
theorem Layer.Passes.mono {F : Type} [Ring F] [DecidableEq F] {i : Nat}
    {claim : (Fin i → F) × F × Unit} {witness : Nat → F}
    {holds less : (Fin (i + 1) → F) × F × Unit → Unit → Prop}
    (passes : Layer.Passes i claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Layer.Passes i claim witness less :=
  SumCheck.Passes.mono passes fun _ _ known => Join.Passes.mono known fun _ _ known => weaker _ _
      known

/-! ## `Product` -/

/-- **What the speaking roles of `Product` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Product.Spoken (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    (witness : Unit) (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Product.exported [n]
      (claimType := .tuple [.sequence (2 ^ n) fun _ => .primitive key% "field",
      .primitive key% "field"]) (outputType := .tuple []) (shapes := [.tuple []])
      (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds
      output result.1

/-- **The speaking roles of `Product` pass**, from what an author owes at its nodes. -/
theorem Product.spoken (n : Nat) (claim : (Fin (2 ^ n) → Element I) × Element I × Unit)
    (witness : Unit) {kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → Prop}
    (starts : kept 0 (fun j => repeated (F := Element I) 0 claim.2.1 j, claim.2.1, ()))
    (layer : ∀ i, i < n → ∀ state, kept i state → Layer.Spoken answers i state
        (layers (F := Element I) n (nth claim.1) i) fun output _ => kept (i + 1) output)
    (ended : ∀ last, kept n last → Product.check (F := Element I) n (nth claim.1, claim.2.1, ())
        (nth last.1, last.2.1, ()) = true)
    : Product.Spoken answers n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (Product.callees answers) Product.accepted
      Product.viewed rfl fun _ long =>
      .shared rfl (Product.step0 I n claim rfl) <|
      .shared rfl (Product.step1 I n _ rfl) <|
      .shared rfl (Product.step2 I n claim rfl) <|
      .shared rfl (Product.step3 I n _ _ rfl) <|
      .own rfl rfl (Product.known4 n claim rfl) <|
      .own rfl rfl (Product.known5 n (nth claim.1 : Nat → Element I) rfl) <|
      .rounds (count := n) rfl rfl rfl rfl rfl
          [.typed fun i => .tuple [.sequence i fun _ => .primitive key% "field",
          .primitive key% "field"]] [⟨.sequence (.primitive key% "field"), fun i => .sequence
          (2 ^ (i + 1)) fun _ => .primitive key% "field", layers (F := Element I) n (nth claim.1)⟩]
          rfl
        (fun i current => kept i current.1)
            (((fun j => repeated (F := Element I) 0 claim.2.1 j, claim.2.1, ()) :
            (Fin 0 → Element I) × Element I × Unit), ()) rfl starts
        (fun i below ⟨state, _⟩ known =>
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl (layer i below state known)
              fun _ output _ known2 =>
          .done ⟨(output, ()), rfl, known2⟩)
        fun _ ⟨last, _⟩ known =>
      .tell rfl ((Product.step7 I _ n claim last rfl).mpr (ended last known)) <|
      .shared rfl (Product.step8 I n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Product` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. A protocol that it calls passes in the
same words. A loop passes by what is kept between its rounds. -/
abbrev Product.Passes {F : Type} [Ring F] [DecidableEq F] (n : Nat)
    (claim : (Fin (2 ^ n) → F) × F × Unit) (_ : Unit) : Prop :=
  ∃ kept : (i : Nat) → (Fin i → F) × F × Unit → Prop,
      kept 0 (fun j => repeated 0 claim.2.1 j, claim.2.1, ()) ∧
      (∀ i, i < n → ∀ state, kept i state → Layer.Passes i state (layers n (nth claim.1) i)
          fun output _ => kept (i + 1) output) ∧
      ∀ last, kept n last → Product.check n (nth claim.1, claim.2.1, ()) (nth last.1, last.2.1, ())
          = true

/-- Where the steps of `Product` pass by the functions of the text, its speaking roles pass. -/
theorem Product.Passes.spoken {n : Nat} {claim : (Fin (2 ^ n) → Element I) × Element I × Unit}
    {witness : Unit}
    (passes : Product.Passes n claim witness) :
        Product.Spoken answers n claim witness fun _ _ => True :=
  have ⟨_, starts, layer, ended⟩ := passes;
      Product.spoken answers n claim witness starts
          (fun i below state known => Layer.Passes.spoken answers (layer i below state known)) ended

/-! ## `Below` -/

/-- **What the speaking roles of `Below` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Below.Spoken (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (witness : Nat → Element I) (holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop)
    : Prop :=
  Law.Spoken answers Below.exported [w]
      (claimType := .tuple [.sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .tuple
      [.sequence (2 * w + 1) fun _ => .primitive key% "field", .primitive key% "field"]])
      (outputType := .tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
      .primitive key% "field"]) (shapes := [.sequence (.primitive key% "field")])
      (others := [.tuple []]) [.sequence (2 ^ w) fun _ => .primitive key% "field"] [.tuple []] claim
      (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Below` pass**, from what an author owes at its nodes. -/
theorem Below.spoken (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit)
    (witness : Nat → Element I) {holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop}
    (passes : Below.check (F := Element I) w
        (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth
        claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ())
        (listed (evaluate (F := Element I) w witness
        (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
        [evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)])
        = true)
    (ended : ∀ coin : Element I, holds
        (fun j => plus (F := Element I) (2 ^ w)
        (weights (F := Element I) w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
        (scaled (F := Element I) (2 ^ w)
        (weights (F := Element I) w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)) coin) j,
        listed (evaluate (F := Element I) w witness
        (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
        [evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)] 0
        + coin * listed (evaluate (F := Element I) w witness
        (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
        [evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]
        1, ()) ())
    : Below.Spoken answers w claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Below.quiet Below.viewed rfl fun _ _ =>
      .shared rfl (Below.step0 I w claim rfl) <|
      .shared rfl (Below.step1 I w _ rfl) <|
      .shared rfl (Below.step2 I w _ rfl) <|
      .own rfl rfl (Below.known3 w (inputs_at (F := Element I) w (nth claim.2.2.1.1)) rfl) <|
      .own rfl rfl (Below.known4 w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0) rfl)
          <|
      .own rfl rfl (Below.known5 w (inputs_at (F := Element I) w (nth claim.2.2.1.1)) rfl) <|
      .own rfl rfl (Below.known6 w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1) rfl)
          <|
      .own rfl rfl (Below.known7 w _ _ rfl) <|
      .said (Below.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Below.known9 _ w claim
          (listed (evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          [evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]) rfl).mpr passes) <|
      .given (Below.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .shared rfl (Below.known11 w (inputs_at (F := Element I) w (nth claim.2.2.1.1)) rfl) <|
      .shared rfl (Below.known12 w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0) rfl) <|
      .shared rfl (Below.known13 w (inputs_at (F := Element I) w (nth claim.2.2.1.1)) rfl) <|
      .shared rfl (Below.known14 w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1) rfl) <|
      .shared rfl (Below.known15 w (weights (F := Element I) w
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)) coin rfl) <|
      .shared rfl (Below.known16 w (weights (F := Element I) w
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          (scaled (F := Element I) (2 ^ w)
          (weights (F := Element I) w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)) coin)
          rfl) <|
      .shared rfl (Below.known17 w (listed
          (evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          [evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]) rfl) <|
      .shared rfl (Below.known18 w (listed
          (evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          [evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]) rfl) <|
      .shared rfl (Below.step19 I w coin _ rfl) <|
      .shared rfl (Below.step20 I w _ _ rfl) <|
      .shared rfl (Below.step21 I w _ _ rfl) <|
      .shared rfl (Below.step22 I w) <|
      .done ⟨((fun j => plus (F := Element I) (2 ^ w)
          (weights (F := Element I) w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          (scaled (F := Element I) (2 ^ w)
          (weights (F := Element I) w (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)) coin) j,
          listed (evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          [evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]
          0 + coin * listed (evaluate (F := Element I) w witness
          (inputs_at (F := Element I) w (nth claim.2.2.1.1) 0))
          [evaluate (F := Element I) w witness (inputs_at (F := Element I) w (nth claim.2.2.1.1) 1)]
          1, ()) : (Fin (2 ^ w) → Element I) × Element I × Unit), ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Below` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Below.Passes {F : Type} [Ring F] [DecidableEq F] (w : Nat)
    (claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
    ((Fin (2 * w + 1) → F) × F × Unit) × Unit) (witness : Nat → F)
    (holds : (Fin (2 ^ w) → F) × F × Unit → Unit → Prop) : Prop :=
  Below.check w (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()), nth
      claim.2.1, (nth claim.2.2.1.1, claim.2.2.1.2.1, ()), ())
      (listed (evaluate w witness (inputs_at w (nth claim.2.2.1.1) 0))
      [evaluate w witness (inputs_at w (nth claim.2.2.1.1) 1)]) = true ∧
      ∀ coin : F, holds (fun j => plus (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 0))
          (scaled (2 ^ w) (weights w (inputs_at w (nth claim.2.2.1.1) 1)) coin) j, listed
          (evaluate w witness (inputs_at w (nth claim.2.2.1.1) 0))
          [evaluate w witness (inputs_at w (nth claim.2.2.1.1) 1)] 0 + coin * listed
          (evaluate w witness (inputs_at w (nth claim.2.2.1.1) 0))
          [evaluate w witness (inputs_at w (nth claim.2.2.1.1) 1)] 1, ()) ()

/-- Where the steps of `Below` pass by the functions of the text, its speaking roles pass. -/
theorem Below.Passes.spoken {w : Nat}
    {claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × ((Fin (2 * w + 1) → Element I) × Element I × Unit) × Unit}
    {witness : Nat → Element I} {holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop}
    (passes : Below.Passes w claim witness holds) :
        Below.Spoken answers w claim witness holds :=
  Below.spoken answers w claim witness passes.1 passes.2

/-- What is left may say less. -/
theorem Below.Passes.mono {F : Type} [Ring F] [DecidableEq F] {w : Nat}
    {claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
    ((Fin (2 * w + 1) → F) × F × Unit) × Unit} {witness : Nat → F}
    {holds less : (Fin (2 ^ w) → F) × F × Unit → Unit → Prop}
    (passes : Below.Passes w claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Below.Passes w claim witness less :=
  ⟨passes.1, fun coin => weaker _ _ (passes.2 coin)⟩

/-! ## `Gates` -/

/-- **What the speaking roles of `Gates` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Gates.Spoken (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit) (witness : Nat → Element I)
    (holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Gates.exported [w]
      (claimType := .tuple [.sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .tuple
      [.sequence (2 ^ w) fun _ => .primitive key% "field", .primitive key% "field"]])
      (outputType := .tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
      .primitive key% "field"]) (shapes := [.sequence (.primitive key% "field")])
      (others := [.tuple []]) [.sequence (2 ^ w) fun _ => .primitive key% "field"] [.tuple []] claim
      (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Gates` pass**, from what an author owes at its nodes. -/
theorem Gates.spoken (w : Nat) (claim :
    (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit) (witness : Nat → Element I)
    {holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop}
    (sumCheck : SumCheck.Spoken answers 3 (2 * w + 1) claim.2.1.2.1
        (wires (F := Element I) w (nth fun j =>
        ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ())) (nth claim.2.1.1) witness)
        fun output _ => Below.Spoken answers w (claim.1, claim.2.1.1, output, ()) witness
        fun output2 _ => holds output2 ())
    : Gates.Spoken answers w claim witness holds :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Gates.callees answers)
      Gates.accepted Gates.viewed rfl fun _ long =>
      .shared rfl (Gates.step0 I w claim rfl) <|
      .shared rfl (Gates.step1 I w _ rfl) <|
      .own rfl rfl (Gates.known2 w claim rfl) <|
      .own rfl rfl (Gates.known3 w claim rfl) <|
      .own rfl rfl (Gates.known4 w _ rfl) <|
      .own rfl rfl (Gates.known5 w (nth fun j =>
          ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()) : Nat → Element I ×
          (Nat → Element I) × (Nat → Element I) × Unit) (nth claim.2.1.1 : Nat → Element I) witness
          rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl sumCheck fun _ output _ known =>
      .shared rfl (Gates.step7 I w claim rfl) <|
      .shared rfl (Gates.step8 I w claim rfl) <|
      .shared rfl (Gates.step9 I w _ rfl) <|
      .shared rfl (Gates.step10 I w _ _ output rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl known fun _ output2 _ known2 =>
      .shared rfl (Gates.step12 I w) <|
      .done ⟨output2, ((), ()), rfl, rfl, known2⟩

/-- **The steps of `Gates` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left. A
protocol that it calls passes in the same words. -/
abbrev Gates.Passes {F : Type} [Ring F] [DecidableEq F] (w : Nat)
    (claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × ((Fin (2 ^ w) → F) × F × Unit) ×
    Unit) (witness : Nat → F) (holds : (Fin (2 ^ w) → F) × F × Unit → Unit → Prop) : Prop :=
  SumCheck.Passes 3 (2 * w + 1) claim.2.1.2.1
      (wires w (nth fun j => ((claim.1 j).1, nth (claim.1 j).2.1, nth (claim.1 j).2.2.1, ()))
      (nth claim.2.1.1) witness) fun output _ => Below.Passes w (claim.1, claim.2.1.1, output, ())
      witness fun output2 _ => holds output2 ()

/-- Where the steps of `Gates` pass by the functions of the text, its speaking roles pass. -/
theorem Gates.Passes.spoken {w : Nat}
    {claim : (Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    ((Fin (2 ^ w) → Element I) × Element I × Unit) × Unit} {witness : Nat → Element I}
    {holds : (Fin (2 ^ w) → Element I) × Element I × Unit → Unit → Prop}
    (passes : Gates.Passes w claim witness holds) :
        Gates.Spoken answers w claim witness holds :=
  Gates.spoken answers w claim witness
      ((SumCheck.Passes.spoken answers passes).mono fun _ _ known => Below.Passes.spoken answers
      known)

/-- What is left may say less. -/
theorem Gates.Passes.mono {F : Type} [Ring F] [DecidableEq F] {w : Nat}
    {claim : (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × ((Fin (2 ^ w) → F) × F × Unit) ×
    Unit} {witness : Nat → F} {holds less : (Fin (2 ^ w) → F) × F × Unit → Unit → Prop}
    (passes : Gates.Passes w claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Gates.Passes w claim witness less :=
  SumCheck.Passes.mono passes fun _ _ known => Below.Passes.mono known fun _ _ known => weaker _ _
      known

/-! ## `OutputAt` -/

/-- **What the speaking roles of `OutputAt` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev OutputAt.Spoken (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit) (witness : Unit)
    (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers OutputAt.exported [w, n]
      (claimType := .tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence w
      fun _ => .primitive key% "field", .primitive key% "field"]) (outputType := .tuple [])
      (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `OutputAt` pass**, from what an author owes at its nodes. -/
theorem OutputAt.spoken (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit) (witness : Unit)
    {kept : (i : Nat) → (Fin (2 ^ w) → Element I) × Element I × Unit →
    (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) → Prop}
    (starts : kept 0 (fun j => weights (F := Element I) w (nth claim.2.2.1) j, claim.2.2.2.1, ())
        claim.1)
    (gates : ∀ i, i < n → ∀ state state2, kept i state state2 → Gates.Spoken answers w
        ((fun l => (((nth fun j => nth fun k =>
        ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1, ())) (n - i - 1) l).1, fun h
        => ((nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth
        (state2 j k).2.2.1, ())) (n - i - 1) l).2.1 h, fun h =>
        ((nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
        ())) (n - i - 1) l).2.2.1 h, ()) : Fin (2 ^ w) → Element I × (Fin w → Element I) ×
        (Fin w → Element I) × Unit), state, ())
        (SumCheckRules.below (F := Element I) w n
        (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth (claim.1 j k).2.2.1,
        ())) (nth claim.2.1) i) fun output _ => kept (i + 1) output
        (fun l h => ((carried (F := Element I) w i (n - i - 1 + 1)
        (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
        ())) l h).1, fun h2 => (carried (F := Element I) w i (n - i - 1 + 1)
        (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
        ())) l h).2.1 h2, fun h2 => (carried (F := Element I) w i (n - i - 1 + 1)
        (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
        ())) l h).2.2.1 h2, ())))
    (ended : ∀ last last2, kept n last last2 → OutputAt.check (F := Element I) w n
        (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth (claim.1 j k).2.2.1,
        ()), nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ()) (nth last.1, last.2.1, ()) = true)
    : OutputAt.Spoken answers w n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (OutputAt.callees answers) OutputAt.accepted
      OutputAt.viewed rfl fun _ long =>
      .shared rfl (OutputAt.step0 I w n claim rfl) <|
      .shared rfl (OutputAt.step1 I w n _ rfl) <|
      .shared rfl (OutputAt.step2 I w n claim rfl) <|
      .shared rfl (OutputAt.step3 I w n _ _ rfl) <|
      .own rfl rfl (OutputAt.known4 w n claim rfl) <|
      .own rfl rfl (OutputAt.known5 w n claim rfl) <|
      .own rfl rfl (OutputAt.known6 w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()) : Nat → Nat → Element I × (Nat → Element I) × (Nat → Element I) ×
          Unit) (nth claim.2.1 : Nat → Element I) rfl) <|
      .shared rfl (OutputAt.step7 I w n claim rfl) <|
      .rounds (count := n) rfl rfl rfl rfl rfl
          [.typed fun _ => .tuple [.sequence (2 ^ w) fun _ => .primitive key% "field",
          .primitive key% "field"], .typed fun _ => .sequence n fun _ => .sequence (2 ^ w) fun _ =>
          .tuple [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w
          fun _ => .primitive key% "field"]]
          [⟨.sequence (.primitive key% "field"), fun _ => .sequence (2 ^ w) fun _ =>
          .primitive key% "field", SumCheckRules.below (F := Element I) w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ())) (nth claim.2.1)⟩] rfl
        (fun i current => kept i current.1 current.2.1)
            (((fun j => weights (F := Element I) w (nth claim.2.2.1) j, claim.2.2.2.1, ()) :
            (Fin (2 ^ w) → Element I) × Element I × Unit), claim.1, ()) rfl starts
        (fun i below ⟨state, state2, _⟩ known =>
          .shared rfl (OutputAt.step8_0 I w n i _ (count_of_below below) state2 rfl) <|
          .shared rfl (OutputAt.step8_1 I w n i _ state rfl) <|
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl
              (gates i below state state2 known) fun _ output _ known2 =>
          .shared rfl (OutputAt.step8_3 I w n i _ (count_of_below below) state2 rfl) <|
          .done ⟨(output, (fun l h => ((carried (F := Element I) w i (n - i - 1 + 1)
              (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth
              (state2 j k).2.2.1, ())) l h).1, fun h2 =>
              (carried (F := Element I) w i (n - i - 1 + 1)
              (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth
              (state2 j k).2.2.1, ())) l h).2.1 h2, fun h2 =>
              (carried (F := Element I) w i (n - i - 1 + 1)
              (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth
              (state2 j k).2.2.1, ())) l h).2.2.1 h2, ()) : Fin n → Fin (2 ^ w) → Element I ×
              (Fin w → Element I) × (Fin w → Element I) × Unit), ()), rfl, known2⟩)
        fun _ ⟨last, last2, _⟩ known =>
      .tell rfl ((OutputAt.step9 I _ w n claim last rfl).mpr (ended last last2 known)) <|
      .shared rfl (OutputAt.step10 I w n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `OutputAt` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. A protocol that it calls passes in the
same words. A loop passes by what is kept between its rounds. -/
abbrev OutputAt.Passes {F : Type} [Ring F] [DecidableEq F] (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
    (Fin w → F) × F × Unit) (_ : Unit) : Prop :=
  ∃ kept : (i : Nat) → (Fin (2 ^ w) → F) × F × Unit →
      (Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) → Prop,
      kept 0 (fun j => weights w (nth claim.2.2.1) j, claim.2.2.2.1, ()) claim.1 ∧
      (∀ i, i < n → ∀ state state2, kept i state state2 → Gates.Passes w
          ((fun l => (((nth fun j => nth fun k =>
          ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1, ())) (n - i - 1) l).1,
          fun h => ((nth fun j => nth fun k =>
          ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1, ())) (n - i - 1) l).2.1 h,
          fun h => ((nth fun j => nth fun k =>
          ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1, ())) (n - i - 1) l).2.2.1
          h, ()) : Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit), state, ())
          (below w n (nth fun j => nth fun k =>
          ((claim.1 j k).1, nth (claim.1 j k).2.1, nth (claim.1 j k).2.2.1, ())) (nth claim.2.1) i)
          fun output _ => kept (i + 1) output
          (fun l h => ((carried w i (n - i - 1 + 1)
          (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
          ())) l h).1, fun h2 => (carried w i (n - i - 1 + 1)
          (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
          ())) l h).2.1 h2, fun h2 => (carried w i (n - i - 1 + 1)
          (nth fun j => nth fun k => ((state2 j k).1, nth (state2 j k).2.1, nth (state2 j k).2.2.1,
          ())) l h).2.2.1 h2, ()))) ∧
      ∀ last last2, kept n last last2 → OutputAt.check w n
          (nth fun j => nth fun k => ((claim.1 j k).1, nth (claim.1 j k).2.1, nth
          (claim.1 j k).2.2.1, ()), nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ())
          (nth last.1, last.2.1, ()) = true

/-- Where the steps of `OutputAt` pass by the functions of the text, its speaking roles pass. -/
theorem OutputAt.Passes.spoken {w n : Nat}
    {claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin w → Element I) × Element I × Unit} {witness : Unit}
    (passes : OutputAt.Passes w n claim witness) :
        OutputAt.Spoken answers w n claim witness fun _ _ => True :=
  have ⟨_, starts, gates, ended⟩ := passes;
      OutputAt.spoken answers w n claim witness starts
          (fun i below state state2 known => Gates.Passes.spoken answers
          (gates i below state state2 known)) ended

/-! ## `Pick` -/

/-- **What the speaking roles of `Pick` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Pick.Spoken (i : Nat) (claim : Fin i → Element I) (witness : Unit)
    (holds : (Fin (i + 1) → Element I) → Unit → Prop) : Prop :=
  Law.Spoken answers Pick.exported [i] (claimType := .sequence i fun _ => .primitive key% "field")
      (outputType := .sequence (i + 1) fun _ => .primitive key% "field") (shapes := [.tuple []])
      (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds
      output result.1

/-- **The speaking roles of `Pick` pass**, from what an author owes at its nodes. -/
theorem Pick.spoken (i : Nat) (claim : Fin i → Element I) (witness : Unit)
    {holds : (Fin (i + 1) → Element I) → Unit → Prop}
    (ended : ∀ coin : Element I, holds (fun j => if j < i then nth claim j else coin) ())
    : Pick.Spoken answers i claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Pick.quiet Pick.viewed rfl fun _ _ =>
      .given (Pick.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .shared rfl (Pick.step1 I i coin rfl) <|
      .shared rfl (Pick.known2 i claim (fun _ => coin : Nat → Element I) rfl) <|
      .shared rfl (Pick.step3 I i) <|
      .done ⟨(fun j => if j < i then nth claim j else coin : Fin (i + 1) → Element I), ((), ()),
          rfl, rfl, (ended coin)⟩

/-- **The steps of `Pick` pass**, over any ring and by the functions of the text alone: from a claim
and what the speaking roles know, each check is true and `holds` holds of what is left, whatever the
coins are. -/
abbrev Pick.Passes {F : Type} [Ring F] [DecidableEq F] (i : Nat) (claim : Fin i → F) (_ : Unit)
    (holds : (Fin (i + 1) → F) → Unit → Prop) : Prop :=
  ∀ coin : F, holds (fun j => if j < i then nth claim j else coin) ()

/-- Where the steps of `Pick` pass by the functions of the text, its speaking roles pass. -/
theorem Pick.Passes.spoken {i : Nat} {claim : Fin i → Element I} {witness : Unit}
    {holds : (Fin (i + 1) → Element I) → Unit → Prop}
    (passes : Pick.Passes i claim witness holds) :
        Pick.Spoken answers i claim witness holds :=
  Pick.spoken answers i claim witness passes

/-- What is left may say less. -/
theorem Pick.Passes.mono {F : Type} [Ring F] [DecidableEq F] {i : Nat} {claim : Fin i → F}
    {witness : Unit} {holds less : (Fin (i + 1) → F) → Unit → Prop}
    (passes : Pick.Passes i claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Pick.Passes i claim witness less :=
  fun coin => weaker _ _ (passes coin)

/-! ## `Output` -/

/-- **What the speaking roles of `Output` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Output.Spoken (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit) (witness : Unit)
    (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Output.exported [w, n]
      (claimType := .tuple [.sequence n fun _ => .sequence (2 ^ w) fun _ => .tuple
      [.primitive key% "field", .sequence w fun _ => .primitive key% "field", .sequence w fun _ =>
      .primitive key% "field"], .sequence (2 ^ w) fun _ => .primitive key% "field", .sequence
      (2 ^ w) fun _ => .primitive key% "field"]) (outputType := .tuple []) (shapes := [.tuple []])
      (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds
      output result.1

/-- **The speaking roles of `Output` pass**, from what an author owes at its nodes. -/
theorem Output.spoken (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit) (witness : Unit)
    {kept : (i : Nat) → (Fin i → Element I) → Prop}
    (starts : kept 0 (fun j => repeated (F := Element I) 0 ((0 : Nat) : Element I) j))
    (pick : ∀ i, i < w → ∀ state, kept i state → Pick.Spoken answers i state witness fun output _ =>
        kept (i + 1) output)
    (ended : ∀ last, kept w last → OutputAt.Spoken answers w n
        (claim.1, claim.2.1, last, evaluate (F := Element I) w (nth claim.2.2.1) (nth last), ())
        witness fun _ _ => True)
    : Output.Spoken answers w n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Output.callees answers)
      Output.accepted Output.viewed rfl fun _ long =>
      .shared rfl (Output.step0 I w n) <|
      .shared rfl (Output.step1 I w n _ rfl) <|
      .shared rfl (Output.step2 I w n _ rfl) <|
      .rounds (count := w) rfl rfl rfl rfl rfl
          [.typed fun i => .sequence i fun _ => .primitive key% "field"] [] rfl
        (fun i current => kept i current.1)
            ((fun j => repeated (F := Element I) 0 ((0 : Nat) : Element I) j : Fin 0 → Element I),
            ()) rfl starts
        (fun i below ⟨state, _⟩ known =>
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl (pick i below state known) fun _
              output _ known2 =>
          .done ⟨(output, ()), rfl, known2⟩)
        fun _ ⟨last, _⟩ known =>
      .shared rfl (Output.step4 I w n claim rfl) <|
      .shared rfl (Output.step5 I w n claim rfl) <|
      .shared rfl (Output.step6 I w n claim rfl) <|
      .shared rfl (Output.step7 I w n _ last rfl) <|
      .shared rfl (Output.step8 I w n _ _ last _ rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl (ended last known) fun _ _ _ _ =>
      .shared rfl (Output.step10 I w n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Output` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. A protocol that it calls passes in the
same words. A loop passes by what is kept between its rounds. -/
abbrev Output.Passes {F : Type} [Ring F] [DecidableEq F] (w n : Nat)
    (claim : (Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × (Fin (2 ^ w) → F) ×
    (Fin (2 ^ w) → F) × Unit) (witness : Unit) : Prop :=
  ∃ kept : (i : Nat) → (Fin i → F) → Prop,
      kept 0 (fun j => repeated 0 ((0 : Nat) : F) j) ∧
      (∀ i, i < w → ∀ state, kept i state → Pick.Passes i state witness fun output _ => kept (i + 1)
          output) ∧
      ∀ last, kept w last → OutputAt.Passes w n
          (claim.1, claim.2.1, last, evaluate w (nth claim.2.2.1) (nth last), ()) witness

/-- Where the steps of `Output` pass by the functions of the text, its speaking roles pass. -/
theorem Output.Passes.spoken {w n : Nat}
    {claim : (Fin n → Fin (2 ^ w) → Element I × (Fin w → Element I) × (Fin w → Element I) × Unit) ×
    (Fin (2 ^ w) → Element I) × (Fin (2 ^ w) → Element I) × Unit} {witness : Unit}
    (passes : Output.Passes w n claim witness) :
        Output.Spoken answers w n claim witness fun _ _ => True :=
  have ⟨_, starts, pick, ended⟩ := passes;
      Output.spoken answers w n claim witness starts
          (fun i below state known => Pick.Passes.spoken answers (pick i below state known))
          (fun last known => OutputAt.Passes.spoken answers (ended last known))

end

end QuodSchemes.SumCheckRules
