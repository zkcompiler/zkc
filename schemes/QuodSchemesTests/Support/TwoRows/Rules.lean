module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemesTests.Support.TwoRows.Nodes
public import QuodSchemesTests.Support.TwoRows.Steps

/-!
# The rule of each protocol of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

It gives evidence of the protocol at the relations of an author, from evidence of what the protocol
calls.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Scalar I)]
    [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)] [OfModule I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Folded` -/

/-- Evidence of `Folded` at sizes, at types as an author writes them. -/
abbrev Folded.Evidence (n : Nat)
    (valid : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop)
    (holds : GroupElement I × Scalar I × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Folded.exported [n]
      (.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
      (.tuple [.primitive key% "group", .primitive key% "field"]) valid holds largest

/-- **`Folded` from an author's part of a round**: it calls nothing. -/
noncomputable def Folded.sound (n : Nat)
    {valid : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    {holds : GroupElement I × Scalar I × Unit → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Folded.linked [n]
        (Round.along (Folded.claimType n) valid) (Round.along (Folded.outputType n) holds))
    (within : Law.Within argument largest) : Folded.Evidence answers n valid holds largest :=
  .ofArgument Folded.plain rfl (Folded.claimType n) (Folded.outputType n) argument within

/-- **`Folded` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Folded.sound_few (n : Nat) {count : Nat}
    {valid : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    {holds : GroupElement I × Scalar I × Unit → Prop}
    (few : ∀ (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
        (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit)
        (message : GroupElement I × GroupElement I × Scalar I × Unit), ¬ valid claim →
        {coin : Scalar I | Folded.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) (message.1, message.2.1, message.2.2.1, ()) = true ∧ holds
        (message.1 + (message.2.2.1 + coin) • message.2.1, message.2.2.1 + coin, ())}.ncard ≤ count)
        :
    Folded.Evidence answers n valid holds ((count : ENNReal) / (Nat.card (Scalar I) : ENNReal)) :=
  .ofFew Folded.plain rfl (Folded.claimType n) (Folded.wireType n) (Folded.outputType n) rfl
    fun claim message => ⟨chance_of_count (fun coin ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Folded.gives I _ n claim (message, coin, ())) gave
        ⟨passes, (of_finish gives gave held :)⟩) (few claim message), fun _ => trivial⟩

/-! ## `Sums` -/

/-- Evidence of `Sums` at sizes, at types as an author writes them. -/
abbrev Sums.Evidence (n : Nat) (valid : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop) (holds : Unit → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Sums.exported [n]
      (.tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) (.tuple []) valid
      holds largest

/-- What an author gives at the nodes of `Sums`. -/
def Sums.given (n : Nat) (valid : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop) : Given I Unit where
  kept _ _ _ _ _ := True
  valid path indices scope value := match path, indices with
    | [4], [] => HeldAt scope.1 6 (.tuple
        [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) fun claim =>
        Round.reads I (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) (valid claim)
        value.1 ()
    | _, _ => True
  holds path indices scope value := match path, indices with
    | [4], [] => HeldAt scope.1 6 (.tuple
        [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) fun claim =>
        Round.reads I (.tuple [.primitive key% "group", .primitive key% "field"])
        (fun output => Sums.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) (output.1, output.2.1, ()) = true) value.1 ()
    | _, _ => True

/-- The nodes of `Sums` at the relations of an author, from the evidence of what is called. -/
theorem Sums.nodes_given (n : Nat) {largest : ENNReal}
    {valid : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    (folded : ∀ claim, Folded.Evidence answers n (valid claim)
        (fun output => Sums.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) (output.1, output.2.1, ()) = true) largest)
    : NodesSound (Sums.site answers n) (Sums.children answers) (Sums.given n valid) largest [] 0
        Sums.nodes [] (fun scope => ∃ output, scope.1[0]? = some output ∧ Round.reads I (.tuple [])
        (fun _ => True) output ()) :=
  Sums.nodes_sound answers n (author := Sums.given n valid) (largest := largest)
    (fun scope => exportHeldAt scope.1 6 fun claim => (folded claim).called)
    (fun scope value steps => exportHeldAt_le scope.1 6 _ value steps fun claim =>
        (folded claim).called_le value steps)
    (fun scope _ packet _ related claim here_claim => reads_of fun output same =>
        have at_claim := (calledScope_older (played := [false, true]) (position := 10) rfl scope
            packet).trans here_claim
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have passes5 := (Sums.step5 I _ n claim output
            (valuesAt_more at_claim (valuesAt_more at_output rfl))).mp related.1
        passes5)

omit [Declared v] [OfModule I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Sums`, of its claim. -/
theorem Sums.start (n : Nat) {valid : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop} {after : Scope I Unit → Prop}
    {scope : Scope I Unit} {claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit}
    (related : beforeAll (Sums.site answers n) (Sums.given n valid) [] 0 Sums.nodes [] after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier
        (.tuple [.primitive key% "group", .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
        [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) claim)) :
    valid claim (claim.1, claim.2.1, claim.2.2.1, ()) :=
  have related := of_shared related (Sums.step0 I n claim (valuesAt_more at_claim rfl))
  have related := of_shared related (Sums.step1 I n claim (valuesAt_more at_claim rfl))
  have related := of_shared related (Sums.step2 I n claim (valuesAt_more at_claim rfl))
  have related := of_shared related
      (Sums.step3 I n _ _ _ (valuesAt_more rfl (valuesAt_more rfl (valuesAt_more rfl rfl))))
  reads_at (of_invoke related rfl claim at_claim)

/-- **`Sums` from the evidence of what it calls.** -/
noncomputable def Sums.sound (n : Nat) {largest : ENNReal}
    {valid : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    (folded : ∀ claim, Folded.Evidence answers n (valid claim)
        (fun output => Sums.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) (output.1, output.2.1, ()) = true) largest)
    : Sums.Evidence answers n (fun claim => valid claim (claim.1, claim.2.1, claim.2.2.1, ()))
        (fun _ => True) largest :=
  .ofNodes (Sums.inside answers n) (Sums.nodes_given answers n folded).1 fun _ related => Sums.start
      answers n related rfl

/-! ## `Scalars` -/

/-- Evidence of `Scalars` at sizes, at types as an author writes them. -/
abbrev Scalars.Evidence (valid : Unit → Prop) (holds : Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Scalars.exported [] (.tuple []) (.tuple []) valid holds largest

/-- **`Scalars` from an author's part of a round**: it calls nothing. -/
noncomputable def Scalars.sound {valid : Unit → Prop} {holds : Unit → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Scalars.linked []
        (Round.along (Scalars.claimType) valid) (Round.along (Scalars.outputType) holds))
    (within : Law.Within argument largest) : Scalars.Evidence answers valid holds largest :=
  .ofArgument Scalars.plain rfl (Scalars.claimType) (Scalars.outputType) argument within

/-- **`Scalars` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Scalars.sound_few {count : Nat} {valid : Unit → Prop} {holds : Unit → Prop}
    (few : ∀ (claim : Unit) (_message : Scalar I), ¬ valid claim →
        {_coin : Scalar I | holds ()}.ncard ≤ count) :
    Scalars.Evidence answers valid holds ((count : ENNReal) / (Nat.card (Scalar I) : ENNReal)) :=
  .ofFew Scalars.plain rfl (Scalars.claimType) (Scalars.wireType) (Scalars.outputType) rfl
    fun claim message => ⟨chance_of_count (fun coin ⟨_, gave, held⟩ =>
        (of_finish (Scalars.gives I _ claim (message, coin, ())) gave held :)) (few claim message),
            fun _ => trivial⟩

/-! ## `Moved` -/

/-- Evidence of `Moved` at sizes, at types as an author writes them. -/
abbrev Moved.Evidence (valid : GroupElement I → Prop) (holds : GroupElement I → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Moved.exported [] (.primitive key% "group")
      (.primitive key% "group") valid holds largest

/-- **`Moved` from an author's part of a round**: it calls nothing. -/
noncomputable def Moved.sound {valid : GroupElement I → Prop} {holds : GroupElement I → Prop}
    {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Moved.linked []
        (Round.along (Moved.claimType) valid) (Round.along (Moved.outputType) holds))
    (within : Law.Within argument largest) : Moved.Evidence answers valid holds largest :=
  .ofArgument Moved.plain rfl (Moved.claimType) (Moved.outputType) argument within

/-- **`Moved` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Moved.sound_few {count : Nat} {valid : GroupElement I → Prop}
    {holds : GroupElement I → Prop}
    (few : ∀ (claim : GroupElement I) (message : GroupElement I), ¬ valid claim →
        {coin : Scalar I | holds (message + coin • claim)}.ncard ≤ count) :
    Moved.Evidence answers valid holds ((count : ENNReal) / (Nat.card (Scalar I) : ENNReal)) :=
  .ofFew Moved.plain rfl (Moved.claimType) (Moved.wireType) (Moved.outputType) rfl
    fun claim message => ⟨chance_of_count (fun coin ⟨_, gave, held⟩ =>
        (of_finish (Moved.gives I _ claim (message, coin, ())) gave held :)) (few claim message),
            fun _ => trivial⟩

/-! ## `Repeated` -/

/-- Evidence of `Repeated` at sizes, at types as an author writes them. -/
abbrev Repeated.Evidence (n : Nat) (valid : GroupElement I → Prop) (holds : GroupElement I → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Repeated.exported [n] (.primitive key% "group")
      (.primitive key% "group") valid holds largest

/-- What an author gives at the nodes of `Repeated`. -/
def Repeated.given (kept : (i : Nat) → GroupElement I → Prop)
    (validScalars : (i : Nat) → GroupElement I → Unit → Prop)
    (validMoved : (i : Nat) → Unit → GroupElement I → Prop) : Given I Unit where
  kept path indices _ round held := match path, indices with
    | [0], [] => held.1.length = 1 → HeldAt held.1 0 (.primitive key% "group") (kept round)
    | _, _ => True
  valid path indices scope value := match path, indices with
    | [1, 0], [i, _] => HeldAt scope.1 1 (.primitive key% "group") fun (state : GroupElement I) =>
        Round.reads I (.tuple []) (validScalars i state) value.1 ()
    | [2, 0], [i, _] => HeldAt scope.1 2 (.tuple []) fun output => Round.reads I
        (.primitive key% "group") (validMoved i output) value.1 ()
    | _, _ => True
  holds path indices scope value := match path, indices with
    | [1, 0], [i, _] => HeldAt scope.1 1 (.primitive key% "group") fun (state : GroupElement I) =>
        Round.reads I (.tuple []) (fun output => validMoved i output state) value.1 ()
    | [2, 0], [i, _] => HeldAt scope.1 2 (.tuple []) fun _ => Round.reads I
        (.primitive key% "group") (kept (i + 1)) value.1 ()
    | _, _ => True

omit [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]
    [OfModule I] in
/-- The nodes of `Repeated` at the relations of an author, from the evidence of what is called. -/
theorem Repeated.nodes_given (n : Nat) {largest : ENNReal}
    {kept : (i : Nat) → GroupElement I → Prop}
    {validScalars : (i : Nat) → GroupElement I → Unit → Prop}
    {validMoved : (i : Nat) → Unit → GroupElement I → Prop}
    (scalars : ∀ i, i < n → ∀ state, Scalars.Evidence answers (validScalars i state)
        (fun output => validMoved i output state) largest)
    (moved : ∀ i, i < n → ∀ output, Moved.Evidence answers (validMoved i output) (kept (i + 1))
        largest)
    (loop_step : ∀ i, i < n → ∀ state, validScalars i state () → kept i state)
    : NodesSound (Repeated.site answers n) (Repeated.children answers)
        (Repeated.given kept validScalars validMoved) largest [] 0 Repeated.nodes []
        (fun scope => ∃ output, scope.1[2]? = some output ∧ Round.reads I (.primitive key% "group")
        (kept n) output ()) :=
  Repeated.nodes_sound answers n (author := Repeated.given kept validScalars validMoved)
      (largest := largest)
    (fun i below scope => exportHeldAt scope.1 1 fun state => (scalars i below state).called)
    (fun i below scope value steps => exportHeldAt_le scope.1 1 _ value steps fun state =>
        (scalars i below state).called_le value steps)
    (fun _ _ _ scope _ packet _ related _ here_state => reads_of fun output same =>
        have at_state := (calledScope_older (played := [false, true]) (position := 5) rfl scope
            packet).trans here_state
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        reads_at (of_invoke related at_state output at_output))
    (fun i below scope => exportHeldAt scope.1 2 fun output => (moved i below output).called)
    (fun i below scope value steps => exportHeldAt_le scope.1 2 _ value steps fun output =>
        (moved i below output).called_le value steps)
    (fun _ _ _ scope _ packet _ related _ _ => reads_of fun output2 same =>
        have at_output2 := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        of_carried related (valuesAt_more at_output2 rfl) rfl output2 rfl)
    (fun _ i _ below related long state here_state =>
        have at_state := (carried_at (position := 0) (place := 0) long rfl).trans here_state
        have related := of_shared related (Repeated.step0_0 I n i)
        loop_step i below state (reads_at (of_invoke related rfl state at_state)))
    (fun _ _ _ related long _ here_last =>
        have at_last := (carried_at (position := 0) (place := 0) long rfl).trans here_last
        have related := of_shared related (Repeated.step1 I n)
        of_output related at_last)

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Repeated`, of its claim. -/
theorem Repeated.start (n : Nat) {kept : (i : Nat) → GroupElement I → Prop}
    {validScalars : (i : Nat) → GroupElement I → Unit → Prop}
    {validMoved : (i : Nat) → Unit → GroupElement I → Prop} {after : Scope I Unit → Prop}
    {scope : Scope I Unit} {claim : GroupElement I}
    (related : beforeAll (Repeated.site answers n) (Repeated.given kept validScalars validMoved) []
        0 Repeated.nodes [] after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier (.primitive key% "group") claim)) :
    kept 0 claim :=
  have related := of_loop related (valuesAt_more at_claim rfl)
  related rfl claim rfl

/-- **`Repeated` from the evidence of what it calls.** -/
noncomputable def Repeated.sound (n : Nat) {largest : ENNReal}
    {kept : (i : Nat) → GroupElement I → Prop}
    {validScalars : (i : Nat) → GroupElement I → Unit → Prop}
    {validMoved : (i : Nat) → Unit → GroupElement I → Prop}
    (scalars : ∀ i, i < n → ∀ state, Scalars.Evidence answers (validScalars i state)
        (fun output => validMoved i output state) largest)
    (moved : ∀ i, i < n → ∀ output, Moved.Evidence answers (validMoved i output) (kept (i + 1))
        largest)
    (loop_step : ∀ i, i < n → ∀ state, validScalars i state () → kept i state)
    : Repeated.Evidence answers n (kept 0) (kept n) largest :=
  .ofNodes (Repeated.inside answers n) (Repeated.nodes_given answers n scalars moved loop_step).1
      fun _ related => Repeated.start answers n related rfl

end

end QuodSchemesTests.Support.TwoRowsRules
