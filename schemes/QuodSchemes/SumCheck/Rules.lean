module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemes.SumCheck.Nodes
public import QuodSchemes.SumCheck.Steps

/-!
# The rule of each protocol of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

It gives evidence of the protocol at the relations of an author, from evidence of what the protocol
calls.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Round` -/

/-- Evidence of `Round` at sizes, at types as an author writes them. -/
abbrev Round.Evidence (d i m : Nat) (valid : (Fin i → Element I) × Element I × Unit → Prop)
    (holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Round.exported [d, i, m]
      (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
      (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"]) valid
      holds largest

/-- **`Round` from an author's part of a round**: it calls nothing. -/
noncomputable def Round.sound (d i m : Nat) {valid : (Fin i → Element I) × Element I × Unit → Prop}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Round.linked [d, i, m]
        (Round.along (Round.claimType d i m) valid) (Round.along (Round.outputType d i m) holds))
    (within : Law.Within argument largest) : Round.Evidence answers d i m valid holds largest :=
  .ofArgument Round.plain rfl (Round.claimType d i m) (Round.outputType d i m) argument within

/-- **`Round` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Round.sound_few (d i m : Nat) {count : Nat}
    {valid : (Fin i → Element I) × Element I × Unit → Prop}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop}
    (few : ∀ (claim : (Fin i → Element I) × Element I × Unit) (message : Fin (d + 1) → Element I), ¬
        valid claim → {coin : Element I | Round.check (F := Element I) d i m
        (nth claim.1, claim.2.1, ()) (nth message) = true ∧ holds
        (fun j => if j < i then nth claim.1 j else coin, value (F := Element I) d (nth message)
        coin, ())}.ncard ≤ count) :
    Round.Evidence answers d i m valid holds ((count : ENNReal) / (Nat.card (Element I) : ENNReal))
        :=
  .ofFew Round.plain rfl (Round.claimType d i m) (Round.wireType d i m) (Round.outputType d i m) rfl
    fun claim message => ⟨chance_of_count (fun coin ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Round.gives I _ d i m claim (message, coin, ())) gave
        ⟨passes, (of_finish gives gave held :)⟩) (few claim message), fun _ => trivial⟩

/-! ## `SumCheck` -/

/-- Evidence of `SumCheck` at sizes, at types as an author writes them. -/
abbrev SumCheck.Evidence (d n : Nat) (valid : Element I → Prop)
    (holds : (Fin n → Element I) × Element I × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers SumCheck.exported [d, n] (.primitive key% "field")
      (.tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"]) valid holds
      largest

/-- What an author gives at the nodes of `SumCheck`. -/
def SumCheck.given (kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → Prop) : Given I Unit
    where
  kept path indices _ round held := match path, indices with
    | [2], [] => held.1.length = 2 → HeldAt held.1 0
        (.tuple [.sequence round fun _ => .primitive key% "field", .primitive key% "field"])
        (kept round)
    | _, _ => True
  valid path indices _ value := match path, indices with
    | [1, 2], [i, _] => Round.reads I
        (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) (kept i)
        value.1 ()
    | _, _ => True
  holds path indices _ value := match path, indices with
    | [1, 2], [i, _] => Round.reads I
        (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"])
        (kept (i + 1)) value.1 ()
    | _, _ => True

omit [Ring (Element I)] [OfRing I] in
/-- The nodes of `SumCheck` at the relations of an author, from the evidence of what is called. -/
theorem SumCheck.nodes_given (d n : Nat) {largest : ENNReal}
    {kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → Prop}
    (round : ∀ i, i < n → Round.Evidence answers d i (2 ^ (n - i - 1)) (kept i) (kept (i + 1))
        largest)
    : NodesSound (SumCheck.site answers d n) (SumCheck.children answers) (SumCheck.given kept)
        largest [] 0 SumCheck.nodes [] (fun scope => ∃ output, scope.1[3]? = some output ∧
        Round.reads I (.tuple [.sequence n fun _ => .primitive key% "field",
        .primitive key% "field"]) (kept n) output ()) :=
  SumCheck.nodes_sound answers d n (author := SumCheck.given kept) (largest := largest)
    (fun i below _ => (round i below).called)
    (fun i below _ value steps => (round i below).called_le value steps)
    (fun _ _ _ scope _ packet _ related => reads_of fun output same =>
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have ⟨_, at_result1⟩ := calledScope_result (played := [false, true]) (position := 1)
            (by decide) scope packet
        of_carried related (valuesAt_more at_output (valuesAt_more at_result1 rfl)) rfl output rfl)
    (fun _ _ _ _ related long _ here_state =>
        have at_state := (carried_at (position := 1) (place := 0) long rfl).trans here_state
        reads_at (of_invoke (of_own related) at_state))
    (fun _ _ _ related long _ here_last =>
        have at_last := (carried_at (position := 1) (place := 0) long rfl).trans here_last
        have related := of_shared related (SumCheck.step3 I d n)
        of_output related at_last)

omit [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `SumCheck`, of its claim. -/
theorem SumCheck.start (d n : Nat)
    {kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → Prop} {after : Scope I Unit → Prop}
    {scope : Scope I Unit} {claim : Element I}
    (related : beforeAll (SumCheck.site answers d n) (SumCheck.given kept) [] 0 SumCheck.nodes []
        after scope)
    {witness1 : Val I.carrier} (at_witness1 : scope.1[1]? = some witness1)
    (at_claim : scope.1[2]? = some (encode I.carrier (.primitive key% "field") claim)) :
    kept 0 (fun j => repeated (F := Element I) 0 claim j, claim, ()) :=
  have related := of_shared related (SumCheck.step0 I d n claim (valuesAt_more at_claim rfl))
  have related := of_shared related
      (SumCheck.step1 I d n _ claim (valuesAt_more rfl (valuesAt_more at_claim rfl)))
  have related := of_loop related (valuesAt_more rfl (valuesAt_more at_witness1 rfl))
  related rfl _ rfl

/-- **`SumCheck` from the evidence of what it calls.** -/
noncomputable def SumCheck.sound (d n : Nat) {largest : ENNReal}
    {kept : (i : Nat) → (Fin i → Element I) × Element I × Unit → Prop}
    (round : ∀ i, i < n → Round.Evidence answers d i (2 ^ (n - i - 1)) (kept i) (kept (i + 1))
        largest)
    : SumCheck.Evidence answers d n
        (fun claim => kept 0 (fun j => repeated (F := Element I) 0 claim j, claim, ())) (kept n)
        largest :=
  .ofNodes (SumCheck.inside answers d n) (SumCheck.nodes_given answers d n round).1 fun _ related =>
      SumCheck.start answers d n related rfl rfl

/-! ## `Sum` -/

/-- Evidence of `Sum` at sizes, at types as an author writes them. -/
abbrev Sum.Evidence (d n : Nat)
    (valid : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit → Prop) (holds : Unit → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Sum.exported [d, n]
      (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
      .primitive key% "field"]) (.tuple []) valid holds largest

/-- What an author gives at the nodes of `Sum`. -/
def Sum.given (d n : Nat) (valid : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit → Element I
    → Prop) : Given I Unit where
  kept _ _ _ _ _ := True
  valid path indices scope value := match path, indices with
    | [2], [] => HeldAt scope.1 4 (.tuple
        [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
        .primitive key% "field"]) fun claim => Round.reads I (.primitive key% "field") (valid claim)
        value.1 ()
    | _, _ => True
  holds path indices scope value := match path, indices with
    | [2], [] => HeldAt scope.1 4 (.tuple
        [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
        .primitive key% "field"]) fun claim => Round.reads I
        (.tuple [.sequence n fun _ => .primitive key% "field", .primitive key% "field"])
        (fun output => Sum.check (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ())
        (nth output.1, output.2.1, ()) = true) value.1 ()
    | _, _ => True

/-- The nodes of `Sum` at the relations of an author, from the evidence of what is called. -/
theorem Sum.nodes_given (d n : Nat) {largest : ENNReal}
    {valid : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit → Element I → Prop}
    (sumCheck : ∀ claim, SumCheck.Evidence answers d n (valid claim)
        (fun output => Sum.check (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ())
        (nth output.1, output.2.1, ()) = true) largest)
    : NodesSound (Sum.site answers d n) (Sum.children answers) (Sum.given d n valid) largest [] 0
        Sum.nodes [] (fun scope => ∃ output, scope.1[0]? = some output ∧ Round.reads I (.tuple [])
        (fun _ => True) output ()) :=
  Sum.nodes_sound answers d n (author := Sum.given d n valid) (largest := largest)
    (fun scope => exportHeldAt scope.1 4 fun claim => (sumCheck claim).called)
    (fun scope value steps => exportHeldAt_le scope.1 4 _ value steps fun claim =>
        (sumCheck claim).called_le value steps)
    (fun scope _ packet _ related claim here_claim => reads_of fun output same =>
        have at_claim := (calledScope_older (played := [false, true]) (position := 8) rfl scope
            packet).trans here_claim
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have passes3 := (Sum.step3 I _ d n claim output
            (valuesAt_more at_claim (valuesAt_more at_output rfl))).mp related.1
        passes3)

omit [Declared v] [OfRing I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Sum`, of its claim. -/
theorem Sum.start (d n : Nat) {valid : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit →
    Element I → Prop} {after : Scope I Unit → Prop} {scope : Scope I Unit}
    {claim : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit}
    (related : beforeAll (Sum.site answers d n) (Sum.given d n valid) [] 0 Sum.nodes [] after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier
        (.tuple [.sequence (2 ^ n) fun _ => .sequence d fun _ => .primitive key% "field",
        .primitive key% "field"]) claim)) :
    valid claim claim.2.1 :=
  have related := of_shared related (Sum.step0 I d n claim (valuesAt_more at_claim rfl))
  reads_at (of_invoke (of_own related) rfl claim at_claim)

/-- **`Sum` from the evidence of what it calls.** -/
noncomputable def Sum.sound (d n : Nat) {largest : ENNReal}
    {valid : (Fin (2 ^ n) → Fin d → Element I) × Element I × Unit → Element I → Prop}
    (sumCheck : ∀ claim, SumCheck.Evidence answers d n (valid claim)
        (fun output => Sum.check (F := Element I) d n (nth fun j => nth (claim.1 j), claim.2.1, ())
        (nth output.1, output.2.1, ()) = true) largest)
    : Sum.Evidence answers d n (fun claim => valid claim claim.2.1) (fun _ => True) largest :=
  .ofNodes (Sum.inside answers d n) (Sum.nodes_given answers d n sumCheck).1 fun _ related =>
      Sum.start answers d n related rfl

/-! ## `Join` -/

/-- Evidence of `Join` at sizes, at types as an author writes them. -/
abbrev Join.Evidence (i : Nat) (valid : (Fin i → Element I) ×
    ((Fin i → Element I) × Element I × Unit) × Unit → Prop)
    (holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Join.exported [i]
      (.tuple [.sequence i fun _ => .primitive key% "field", .tuple
      [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]])
      (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"]) valid
      holds largest

/-- **`Join` from an author's part of a round**: it calls nothing. -/
noncomputable def Join.sound (i : Nat)
    {valid : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Join.linked [i]
        (Round.along (Join.claimType i) valid) (Round.along (Join.outputType i) holds))
    (within : Law.Within argument largest) : Join.Evidence answers i valid holds largest :=
  .ofArgument Join.plain rfl (Join.claimType i) (Join.outputType i) argument within

/-- **`Join` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Join.sound_few (i : Nat) {count : Nat}
    {valid : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop}
    {holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop}
    (few : ∀ (claim : (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit)
        (message1 : Element I) (message2 : Element I), ¬ valid claim →
        {coin : Element I | layered (F := Element I) i (nth claim.1) (nth claim.2.1.1) message1
        message2 claim.2.1.2.1 = true ∧ holds
        (fun j => if j < i then nth claim.2.1.1 j else coin, message1 + coin *
        (message2 - message1), ())}.ncard ≤ count) :
    Join.Evidence answers i valid holds ((count : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  .ofFew Join.plain rfl (Join.claimType i) (Join.wireType i) (Join.outputType i) rfl
    fun claim message1 message2 => ⟨chance_of_count (fun coin ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Join.gives I _ i claim (message1, message2, coin, ()))
            gave
        ⟨passes, (of_finish gives gave held :)⟩) (few claim message1 message2), fun _ => trivial⟩

/-! ## `Layer` -/

/-- Evidence of `Layer` at sizes, at types as an author writes them. -/
abbrev Layer.Evidence (i : Nat) (valid : (Fin i → Element I) × Element I × Unit → Prop)
    (holds : (Fin (i + 1) → Element I) × Element I × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Layer.exported [i]
      (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
      (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"]) valid
      holds largest

/-- What an author gives at the nodes of `Layer`. -/
def Layer.given (i : Nat) (validSumCheck : (Fin i → Element I) × Element I × Unit → Element I →
    Prop) (validJoin : (Fin i → Element I) × Element I × Unit → (Fin i → Element I) × Element I ×
    Unit → (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop)
    (ended : (Fin (i + 1) → Element I) × Element I × Unit → Prop) : Given I Unit where
  kept _ _ _ _ _ := True
  valid path indices scope value := match path, indices with
    | [5], [] => HeldAt scope.1 7 (.tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) fun claim =>
        Round.reads I (.primitive key% "field") (validSumCheck claim) value.1 ()
    | [8], [] => HeldAt scope.1 13 (.tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) fun claim => HeldAt
        scope.1 4 (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
        fun output => Round.reads I (.tuple
        [.sequence i fun _ => .primitive key% "field", .tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]])
        (validJoin claim output) value.1 ()
    | _, _ => True
  holds path indices scope value := match path, indices with
    | [5], [] => HeldAt scope.1 7 (.tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) fun claim =>
        Round.reads I (.tuple [.sequence i fun _ => .primitive key% "field",
        .primitive key% "field"]) (fun output => validJoin claim output (claim.1, output, ()))
        value.1 ()
    | [8], [] => HeldAt scope.1 13 (.tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) fun _ => HeldAt
        scope.1 4 (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"])
        fun _ => Round.reads I (.tuple [.sequence (i + 1) fun _ => .primitive key% "field",
        .primitive key% "field"]) ended value.1 ()
    | _, _ => True

omit [Ring (Element I)] [OfRing I] in
/-- The nodes of `Layer` at the relations of an author, from the evidence of what is called. -/
theorem Layer.nodes_given (i : Nat) {largest : ENNReal}
    {validSumCheck : (Fin i → Element I) × Element I × Unit → Element I → Prop}
    {validJoin : (Fin i → Element I) × Element I × Unit → (Fin i → Element I) × Element I × Unit →
    (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop}
    {ended : (Fin (i + 1) → Element I) × Element I × Unit → Prop}
    (sumCheck : ∀ claim, SumCheck.Evidence answers 3 i (validSumCheck claim)
        (fun output => validJoin claim output (claim.1, output, ())) largest)
    (join : ∀ claim output, Join.Evidence answers i (validJoin claim output) ended largest)
    : NodesSound (Layer.site answers i) (Layer.children answers)
        (Layer.given i validSumCheck validJoin ended) largest [] 0 Layer.nodes []
        (fun scope => ∃ output, scope.1[3]? = some output ∧ Round.reads I
        (.tuple [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"]) ended
        output ()) :=
  Layer.nodes_sound answers i (author := Layer.given i validSumCheck validJoin ended)
      (largest := largest)
    (fun scope => exportHeldAt scope.1 7 fun claim => (sumCheck claim).called)
    (fun scope value steps => exportHeldAt_le scope.1 7 _ value steps fun claim =>
        (sumCheck claim).called_le value steps)
    (fun scope _ packet _ related claim here_claim => reads_of fun output same =>
        have at_claim := (calledScope_older (played := [false, true]) (position := 11) rfl scope
            packet).trans here_claim
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have related := of_shared related (Layer.step6 I i claim (valuesAt_more at_claim rfl))
        have related := of_shared related
            (Layer.step7 I i _ output (valuesAt_more rfl (valuesAt_more at_output rfl)))
        reads_at (of_invoke related rfl claim at_claim output at_output))
    (fun scope => exportHeldAt scope.1 13 fun claim => exportHeldAt scope.1 4 fun output =>
        (join claim output).called)
    (fun scope value steps => exportHeldAt_le scope.1 13 _ value steps fun claim => exportHeldAt_le
        scope.1 4 _ value steps fun output => (join claim output).called_le value steps)
    (fun scope _ packet _ related _ _ _ _ => reads_of fun _ same =>
        have at_output2 := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have related := of_shared related (Layer.step9 I i)
        of_output related at_output2)

omit [Declared v] [Ring (Element I)] [OfRing I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Layer`, of its claim. -/
theorem Layer.start (i : Nat) {validSumCheck : (Fin i → Element I) × Element I × Unit → Element I →
    Prop} {validJoin : (Fin i → Element I) × Element I × Unit → (Fin i → Element I) × Element I ×
    Unit → (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop}
    {ended : (Fin (i + 1) → Element I) × Element I × Unit → Prop} {after : Scope I Unit → Prop}
    {scope : Scope I Unit} {claim : (Fin i → Element I) × Element I × Unit}
    (related : beforeAll (Layer.site answers i) (Layer.given i validSumCheck validJoin ended) [] 0
        Layer.nodes [] after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier
        (.tuple [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) claim)) :
    validSumCheck claim claim.2.1 :=
  have related := of_shared (of_own related) (Layer.step1 I i claim (valuesAt_more at_claim rfl))
  reads_at (of_invoke (of_own (of_own (of_own related))) rfl claim at_claim)

/-- **`Layer` from the evidence of what it calls.** -/
noncomputable def Layer.sound (i : Nat) {largest : ENNReal}
    {validSumCheck : (Fin i → Element I) × Element I × Unit → Element I → Prop}
    {validJoin : (Fin i → Element I) × Element I × Unit → (Fin i → Element I) × Element I × Unit →
    (Fin i → Element I) × ((Fin i → Element I) × Element I × Unit) × Unit → Prop}
    {ended : (Fin (i + 1) → Element I) × Element I × Unit → Prop}
    (sumCheck : ∀ claim, SumCheck.Evidence answers 3 i (validSumCheck claim)
        (fun output => validJoin claim output (claim.1, output, ())) largest)
    (join : ∀ claim output, Join.Evidence answers i (validJoin claim output) ended largest)
    : Layer.Evidence answers i (fun claim => validSumCheck claim claim.2.1) ended largest :=
  .ofNodes (Layer.inside answers i) (Layer.nodes_given answers i sumCheck join).1 fun _ related =>
      Layer.start answers i related rfl

/-! ## `Product` -/

/-- Evidence of `Product` at sizes, at types as an author writes them. -/
abbrev Product.Evidence (n : Nat) (valid : (Fin (2 ^ n) → Element I) × Element I × Unit → Prop)
    (holds : Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Product.exported [n]
      (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"])
      (.tuple []) valid holds largest

/-- What an author gives at the nodes of `Product`. -/
def Product.given (n : Nat) (kept : (Fin (2 ^ n) → Element I) × Element I × Unit → (i : Nat) →
    (Fin i → Element I) × Element I × Unit → Prop) (outer : Scope I Unit) : Given I Unit where
  kept path indices scope round held := match path, indices with
    | [6], [] => held.1.length = 1 → HeldAt scope.1 8
        (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"])
        fun claim => HeldAt held.1 0 (.tuple
        [.sequence round fun _ => .primitive key% "field", .primitive key% "field"])
        (kept claim round)
    | _, _ => True
  valid path indices _ value := match path, indices with
    | [0, 6], [i, _] => HeldAt outer.1 8
        (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"])
        fun claim => Round.reads I (.tuple
        [.sequence i fun _ => .primitive key% "field", .primitive key% "field"]) (kept claim i)
        value.1 ()
    | _, _ => True
  holds path indices _ value := match path, indices with
    | [0, 6], [i, _] => HeldAt outer.1 8
        (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"])
        fun claim => Round.reads I (.tuple
        [.sequence (i + 1) fun _ => .primitive key% "field", .primitive key% "field"])
        (kept claim (i + 1)) value.1 ()
    | _, _ => True

/-- The nodes of `Product` at the relations of an author, from the evidence of what is called. -/
theorem Product.nodes_given (n : Nat) {largest : ENNReal}
    {kept : (Fin (2 ^ n) → Element I) × Element I × Unit → (i : Nat) → (Fin i → Element I) ×
    Element I × Unit → Prop}
    (layer : ∀ claim, ∀ i, i < n → Layer.Evidence answers i (kept claim i) (kept claim (i + 1))
        largest)
    (loop_gives : ∀ claim last, Product.check (F := Element I) n (nth claim.1, claim.2.1, ())
        (nth last.1, last.2.1, ()) = true → kept claim n last)
    : NodesSound (Product.site answers n) (Product.children answers) (Product.given n kept ([], ()))
        largest [] 0 Product.nodes [] (fun scope => ∃ output, scope.1[0]? = some output ∧
        Round.reads I (.tuple []) (fun _ => True) output ()) :=
  Product.nodes_sound answers n (author := Product.given n kept ([], ()))
      (within := Product.given n kept) (largest := largest)
    (fun outer i below _ => exportHeldAt outer.1 8 fun claim => (layer claim i below).called)
    (fun outer i below _ value steps => exportHeldAt_le outer.1 8 _ value steps fun claim =>
        (layer claim i below).called_le value steps)
    (fun _ _ _ scope _ packet _ related claim here_claim => reads_of fun output same =>
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        of_carried related (valuesAt_more at_output rfl) rfl claim here_claim output rfl)
    (fun _ _ _ _ related long claim here_claim _ here_state =>
        have at_state := (carried_at (position := 0) (place := 0) long rfl).trans here_state
        reads_at (of_invoke related at_state claim here_claim))
    (fun _ _ _ related long claim here_claim last here_last =>
        have at_last := (carried_at (position := 0) (place := 0) long rfl).trans here_last
        have at_claim := (around_at (position := 9) (place := 8) long rfl).trans here_claim
        have passes7 := (Product.step7 I _ n claim last
            (valuesAt_more at_claim (valuesAt_more at_last rfl))).mp related.1
        loop_gives claim last passes7)

omit [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Product`, of its claim. -/
theorem Product.start (n : Nat)
    {kept : (Fin (2 ^ n) → Element I) × Element I × Unit → (i : Nat) → (Fin i → Element I) ×
    Element I × Unit → Prop} {after : Scope I Unit → Prop} {scope : Scope I Unit}
    {claim : (Fin (2 ^ n) → Element I) × Element I × Unit}
    (related : beforeAll (Product.site answers n) (Product.given n kept ([], ())) [] 0 Product.nodes
        [] after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier
        (.tuple [.sequence (2 ^ n) fun _ => .primitive key% "field", .primitive key% "field"])
        claim)) :
    kept claim 0 (fun j => repeated (F := Element I) 0 claim.2.1 j, claim.2.1, ()) :=
  have related := of_shared related (Product.step0 I n claim (valuesAt_more at_claim rfl))
  have related := of_shared related (Product.step1 I n _ (valuesAt_more rfl rfl))
  have related := of_shared related (Product.step2 I n claim (valuesAt_more at_claim rfl))
  have related := of_shared related
      (Product.step3 I n _ _ (valuesAt_more rfl (valuesAt_more rfl rfl)))
  have related := of_loop (of_own (of_own related)) (valuesAt_more rfl rfl)
  related rfl claim at_claim _ rfl

/-- **`Product` from the evidence of what it calls.** -/
noncomputable def Product.sound (n : Nat) {largest : ENNReal}
    {kept : (Fin (2 ^ n) → Element I) × Element I × Unit → (i : Nat) → (Fin i → Element I) ×
    Element I × Unit → Prop}
    (layer : ∀ claim, ∀ i, i < n → Layer.Evidence answers i (kept claim i) (kept claim (i + 1))
        largest)
    (loop_gives : ∀ claim last, Product.check (F := Element I) n (nth claim.1, claim.2.1, ())
        (nth last.1, last.2.1, ()) = true → kept claim n last)
    : Product.Evidence answers n (fun claim => kept claim 0
        (fun j => repeated (F := Element I) 0 claim.2.1 j, claim.2.1, ())) (fun _ => True) largest
        :=
  .ofNodes (Product.inside answers n) (Product.nodes_given answers n layer loop_gives).1 fun _
      related => Product.start answers n related rfl

end

end QuodSchemes.SumCheckRules
