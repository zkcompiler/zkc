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
    fun claim message => ⟨chance_of_count rfl (fun coin () ⟨_, gave, held⟩ =>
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
    fun claim message => ⟨chance_of_count rfl (fun coin () ⟨_, gave, held⟩ =>
        (of_finish (Scalars.gives I _ claim (message, coin, ())) gave held :)) (few claim message),
            fun _ => trivial⟩

/-! ## `Moved` -/

/-- Evidence of `Moved` at sizes, at types as an author writes them. -/
abbrev Moved.Evidence (n : Nat)
    (valid : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop)
    (holds : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Moved.exported [n]
      (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
      .primitive key% "field"]) (.tuple
      [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
      .primitive key% "field"]) valid holds largest

/-- **`Moved` from an author's part of a round**: it calls nothing. -/
noncomputable def Moved.sound (n : Nat)
    {valid : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Moved.linked [n]
        (Round.along (Moved.claimType n) valid) (Round.along (Moved.outputType n) holds))
    (within : Law.Within argument largest) : Moved.Evidence answers n valid holds largest :=
  .ofArgument Moved.plain rfl (Moved.claimType n) (Moved.outputType n) argument within

/-- **`Moved` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Moved.sound_few (n : Nat) {count : Nat}
    {valid : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    (few : ∀ (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit)
        (message : Scalar I × (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit), ¬ valid
        claim → {coin : Scalar I | holds
        (((folded (F := Scalar I) (G := GroupElement I) n (message.2.1.1, nth message.2.1.2.1, ())
        (claim.1.1, nth claim.1.2.1, ()) coin).1, fun j =>
        (folded (F := Scalar I) (G := GroupElement I) n (message.2.1.1, nth message.2.1.2.1, ())
        (claim.1.1, nth claim.1.2.1, ()) coin).2.1 j, ()), claim.2.1 + message.1 * coin, ())}.ncard
        ≤ count) :
    Moved.Evidence answers n valid holds ((count : ENNReal) / (Nat.card (Scalar I) : ENNReal)) :=
  .ofFew Moved.plain rfl (Moved.claimType n) (Moved.wireType n) (Moved.outputType n) rfl
    fun claim message => ⟨chance_of_count rfl (fun coin () ⟨_, gave, held⟩ =>
        (of_finish (Moved.gives I _ n claim (message, coin, ())) gave held :)) (few claim message),
            fun _ => trivial⟩

/-! ## `Repeated` -/

/-- Evidence of `Repeated` at sizes, at types as an author writes them. -/
abbrev Repeated.Evidence (n rounds2 times : Nat)
    (valid : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop)
    (holds : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Repeated.exported [n, rounds2, times]
      (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
      .primitive key% "field"]) (.tuple
      [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) valid holds largest

/-- What an author gives at the nodes of `Repeated`. -/
def Repeated.given (n : Nat) (keptLoop1 : (i : Nat) → GroupElement I × (Fin n → GroupElement I) ×
    Unit → Scalar I → Prop) (validScalars : (i : Nat) → GroupElement I × (Fin n → GroupElement I) ×
    Unit → Scalar I → Unit → Prop) (keptLoop2 : (i : Nat) → (j : Nat) → GroupElement I ×
    (Fin n → GroupElement I) × Unit → Scalar I → Prop)
    (validMoved : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit →
    Scalar I → (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop) : Given
    I Unit where
  kept path indices _ round held := match path, indices with
    | [3], [] => held.1.length = 2 → HeldAt held.1 0
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"])
        (fun state => HeldAt held.1 1 (.primitive key% "field") (keptLoop1 round state))
    | [2, 3], [i, _] => held.1.length = 2 → HeldAt held.1 0
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"])
        (fun state3 => HeldAt held.1 1 (.primitive key% "field") (keptLoop2 i round state3))
    | _, _ => True
  valid path indices scope value := match path, indices with
    | [1, 3], [i, _] => HeldAt scope.1 2
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) fun state
        => HeldAt scope.1 1 (.primitive key% "field") fun (state2 : Scalar I) => Round.reads I
        (.tuple []) (validScalars i state state2) value.1 ()
    | [1, 2, 3], [j, _, i, _] => HeldAt scope.1 2
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) fun state3
        => HeldAt scope.1 1 (.primitive key% "field") fun (state22 : Scalar I) => Round.reads I
        (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) (validMoved i j state3 state22) value.1 ()
    | _, _ => True
  holds path indices scope value := match path, indices with
    | [1, 3], [i, _] => HeldAt scope.1 2
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) fun state
        => HeldAt scope.1 1 (.primitive key% "field") fun (state2 : Scalar I) => Round.reads I
        (.tuple []) (fun _ => keptLoop2 i 0 state state2) value.1 ()
    | [1, 2, 3], [j, _, i, _] => HeldAt scope.1 2
        (.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]) fun _ =>
        HeldAt scope.1 1 (.primitive key% "field") fun _ => Round.reads I
        (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) (fun output2 => keptLoop2 i (j + 1) output2.1 output2.2.1) value.1
        ()
    | _, _ => True

omit [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]
    [OfModule I] in
/-- The nodes of `Repeated` at the relations of an author, from the evidence of what is called. -/
theorem Repeated.nodes_given (n rounds2 times : Nat) {largest : ENNReal}
    {keptLoop1 : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Prop}
    {validScalars : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Unit →
    Prop} {keptLoop2 : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit →
    Scalar I → Prop} {validMoved : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I)
    × Unit → Scalar I → (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {ended : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    (scalars : ∀ i, i < rounds2 → ∀ state state2, Scalars.Evidence answers
        (validScalars i state state2) (fun _ => keptLoop2 i 0 state state2) largest)
    (moved : ∀ i, i < rounds2 → ∀ j, j < times → ∀ state3 state22, Moved.Evidence answers n
        (validMoved i j state3 state22) (fun output2 => keptLoop2 i (j + 1) output2.1 output2.2.1)
        largest)
    (loop2_step : ∀ i, i < rounds2 → ∀ j, j < times → ∀ state3 state22, validMoved i j state3
        state22 (state3, state22, ()) → keptLoop2 i j state3 state22)
    (loop2_gives : ∀ i, i < rounds2 → ∀ last last2, keptLoop1 (i + 1) last last2 → keptLoop2 i times
        last last2)
    (loop1_step : ∀ i, i < rounds2 → ∀ state state2, validScalars i state state2 () → keptLoop1 i
        state state2)
    (loop1_gives : ∀ last last2, ended (last, last, ()) → keptLoop1 rounds2 last last2)
    : NodesSound (Repeated.site answers n rounds2 times) (Repeated.children answers)
        (Repeated.given n keptLoop1 validScalars keptLoop2 validMoved) largest [] 0 Repeated.nodes
        [] (fun scope => ∃ output, scope.1[1]? = some output ∧ Round.reads I
        (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]]) ended
        output ()) :=
  Repeated.nodes_sound answers n rounds2 times
      (author := Repeated.given n keptLoop1 validScalars keptLoop2 validMoved) (largest := largest)
    (fun i below scope => exportHeldAt scope.1 2 fun state => exportHeldAt scope.1 1 fun state2 =>
        (scalars i below state state2).called)
    (fun i below scope value steps => exportHeldAt_le scope.1 2 _ value steps fun state =>
        exportHeldAt_le scope.1 1 _ value steps fun state2 =>
        (scalars i below state state2).called_le value steps)
    (fun _ _ _ scope _ packet _ related state here_state state2 here_state2 => reads_of fun _ _ =>
        have at_state := (calledScope_older (played := [false, true]) (position := 6) rfl scope
            packet).trans here_state
        have at_state2 := (calledScope_older (played := [false, true]) (position := 5) rfl scope
            packet).trans here_state2
        have related := of_loop related (valuesAt_more at_state (valuesAt_more at_state2 rfl))
        related rfl state rfl state2 rfl)
    (fun i below j below2 scope => exportHeldAt scope.1 2 fun state3 => exportHeldAt scope.1 1
        fun state22 => (moved i below j below2 state3 state22).called)
    (fun i below j below2 scope value steps => exportHeldAt_le scope.1 2 _ value steps fun state3 =>
        exportHeldAt_le scope.1 1 _ value steps fun state22 =>
        (moved i below j below2 state3 state22).called_le value steps)
    (fun _ i _ _ j _ scope _ packet _ related _ _ _ _ => reads_of fun output2 same =>
        have at_output2 := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        have related := of_shared related
            (Repeated.step3_2_2 I n rounds2 times i j output2 (valuesAt_more at_output2 rfl))
        have related := of_shared related
            (Repeated.step3_2_3 I n rounds2 times i j output2 (valuesAt_more at_output2 rfl))
        of_carried related (valuesAt_more rfl (valuesAt_more rfl rfl)) rfl _ rfl _ rfl)
    (fun _ i below _ j _ below2 related long state3 here_state3 state22 here_state22 =>
        have at_state3 := (carried_at (position := 1) (place := 0) long rfl).trans here_state3
        have at_state22 := (carried_at (position := 0) (place := 1) long rfl).trans here_state22
        have related := of_shared related
            (Repeated.step3_2_0 I n rounds2 times i j state3 state22
            (valuesAt_more at_state3 (valuesAt_more at_state22 rfl)))
        loop2_step i below j below2 state3 state22
            (reads_at (of_invoke related rfl state3 at_state3 state22 at_state22)))
    (fun _ i below _ _ _ related long last here_last last2 here_last2 =>
        have at_last := (carried_at (position := 1) (place := 0) long rfl).trans here_last
        have at_last2 := (carried_at (position := 0) (place := 1) long rfl).trans here_last2
        loop2_gives i below last last2 (of_carried related
            (valuesAt_more at_last (valuesAt_more at_last2 rfl)) rfl last rfl last2 rfl))
    (fun _ i _ below related long state here_state state2 here_state2 =>
        have at_state := (carried_at (position := 1) (place := 0) long rfl).trans here_state
        have at_state2 := (carried_at (position := 0) (place := 1) long rfl).trans here_state2
        have related := of_shared related (Repeated.step3_0 I n rounds2 times i)
        loop1_step i below state state2
            (reads_at (of_invoke related rfl state at_state state2 at_state2)))
    (fun _ _ _ related long last here_last last2 _ =>
        have at_last := (carried_at (position := 1) (place := 0) long rfl).trans here_last
        have related := of_shared related
            (Repeated.step4 I n rounds2 times last (valuesAt_more at_last rfl))
        have related := of_shared related (Repeated.step5 I n rounds2 times)
        loop1_gives last last2 (of_output related rfl))

omit [Declared v] [Ring (Scalar I)] [AddCommGroup (GroupElement I)]
    [Module (Scalar I) (GroupElement I)] [OfModule I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Repeated`, of its claim. -/
theorem Repeated.start (n rounds2 times : Nat)
    {keptLoop1 : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Prop}
    {validScalars : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Unit →
    Prop} {keptLoop2 : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit →
    Scalar I → Prop} {validMoved : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I)
    × Unit → Scalar I → (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {after : Scope I Unit → Prop} {scope : Scope I Unit}
    {claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit}
    (related : beforeAll (Repeated.site answers n rounds2 times)
        (Repeated.given n keptLoop1 validScalars keptLoop2 validMoved) [] 0 Repeated.nodes [] after
        scope)
    (at_claim : scope.1[2]? = some (encode I.carrier
        (.tuple [.tuple [.primitive key% "group", .sequence n fun _ => .primitive key% "group"],
        .primitive key% "field"]) claim)) :
    keptLoop1 0 claim.1 claim.2.1 :=
  have related := of_shared (of_perform related)
      (Repeated.step1 I n rounds2 times claim (valuesAt_more at_claim rfl))
  have related := of_shared related
      (Repeated.step2 I n rounds2 times claim (valuesAt_more at_claim rfl))
  have related := of_loop related (valuesAt_more rfl (valuesAt_more rfl rfl))
  related rfl _ rfl _ rfl

/-- **`Repeated` from the evidence of what it calls.** -/
noncomputable def Repeated.sound (n rounds2 times : Nat) {largest : ENNReal}
    {keptLoop1 : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Prop}
    {validScalars : (i : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit → Scalar I → Unit →
    Prop} {keptLoop2 : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit →
    Scalar I → Prop} {validMoved : (i : Nat) → (j : Nat) → GroupElement I × (Fin n → GroupElement I)
    × Unit → Scalar I → (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Prop}
    {ended : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Prop}
    (scalars : ∀ i, i < rounds2 → ∀ state state2, Scalars.Evidence answers
        (validScalars i state state2) (fun _ => keptLoop2 i 0 state state2) largest)
    (moved : ∀ i, i < rounds2 → ∀ j, j < times → ∀ state3 state22, Moved.Evidence answers n
        (validMoved i j state3 state22) (fun output2 => keptLoop2 i (j + 1) output2.1 output2.2.1)
        largest)
    (loop2_step : ∀ i, i < rounds2 → ∀ j, j < times → ∀ state3 state22, validMoved i j state3
        state22 (state3, state22, ()) → keptLoop2 i j state3 state22)
    (loop2_gives : ∀ i, i < rounds2 → ∀ last last2, keptLoop1 (i + 1) last last2 → keptLoop2 i times
        last last2)
    (loop1_step : ∀ i, i < rounds2 → ∀ state state2, validScalars i state state2 () → keptLoop1 i
        state state2)
    (loop1_gives : ∀ last last2, ended (last, last, ()) → keptLoop1 rounds2 last last2)
    : Repeated.Evidence answers n rounds2 times (fun claim => keptLoop1 0 claim.1 claim.2.1) ended
        largest :=
  .ofNodes (Repeated.inside answers n rounds2 times)
      (Repeated.nodes_given answers n rounds2 times scalars moved loop2_step loop2_gives loop1_step
      loop1_gives).1 fun _ related => Repeated.start answers n rounds2 times related rfl

end

end QuodSchemesTests.Support.TwoRowsRules
