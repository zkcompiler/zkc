module

public import QuodSchemesTests.Support.TwoRows.SpokenSteps

/-!
# The speaking rule of each protocol of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

The roles that speak pass, from what an author owes at the nodes.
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

/-- **What the speaking roles of `Folded` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Folded.Spoken (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) (witness : Unit)
    (holds : GroupElement I × Scalar I × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Folded.exported [n]
      (claimType := .tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
      (outputType := .tuple [.primitive key% "group", .primitive key% "field"])
      (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `Folded` pass**, from what an author owes at its nodes. -/
theorem Folded.spoken (n : Nat)
    (claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) (witness : Unit)
    {holds : GroupElement I × Scalar I × Unit → Unit → Prop}
    (passes : ∀ own : Scalar I, Folded.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) (added (G := GroupElement I) n (claim.2.1.1, nth claim.2.1.2.1, ()), added
        (G := GroupElement I) n (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), own, ()) = true)
    (ended : ∀ own coin : Scalar I, holds
        (added (G := GroupElement I) n (claim.2.1.1, nth claim.2.1.2.1, ()) + (own + coin) • added
        (G := GroupElement I) n (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), own + coin, ()) ())
    : Folded.Spoken answers n claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Folded.quiet Folded.viewed rfl fun _ _ =>
      .sample (Folded.exported (v := v)).supported rfl rfl rfl rfl rfl fun (own : Scalar I) =>
      .own rfl rfl (Folded.known1 n claim rfl) <|
      .own rfl rfl (Folded.known2 n ((claim.2.1.1, nth claim.2.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit) rfl) <|
      .own rfl rfl (Folded.known3 n claim rfl) <|
      .own rfl rfl (Folded.known4 n ((claim.2.2.1.1, nth claim.2.2.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit) rfl) <|
      .own rfl rfl (Folded.known5 n _ _ own rfl) <|
      .said (Folded.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Folded.step7 I _ n claim _ rfl).mpr (passes own)) <|
      .given (Folded.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Scalar I) =>
      .shared rfl (Folded.step9 I n _ rfl) <|
      .shared rfl (Folded.step10 I n _ coin rfl) <|
      .shared rfl (Folded.step11 I n _ rfl) <|
      .shared rfl (Folded.step12 I n _ rfl) <|
      .shared rfl (Folded.step13 I n _ _ rfl) <|
      .shared rfl (Folded.step14 I n _ _ rfl) <|
      .shared rfl (Folded.step15 I n _ _ rfl) <|
      .shared rfl (Folded.step16 I n) <|
      .done ⟨((added (G := GroupElement I) n (claim.2.1.1, nth claim.2.1.2.1, ()) + (own + coin) •
          added (G := GroupElement I) n (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), own + coin, ()) :
          GroupElement I × Scalar I × Unit), ((), ()), rfl, rfl, (ended own coin)⟩

/-- **The steps of `Folded` pass**, over any module and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are and whatever the roles sample. -/
abbrev Folded.Passes {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] (n : Nat) (claim : G × (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) ×
    Unit) (_ : Unit) (holds : G × F × Unit → Unit → Prop) : Prop :=
  ∀ own : F, Folded.check n (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()),
      (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), ())
      (added n (claim.2.1.1, nth claim.2.1.2.1, ()), added n
      (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), own, ()) = true ∧
      ∀ coin : F, holds (added n (claim.2.1.1, nth claim.2.1.2.1, ()) + (own + coin) • added n
          (claim.2.2.1.1, nth claim.2.2.1.2.1, ()), own + coin, ()) ()

/-- Where the steps of `Folded` pass by the functions of the text, its speaking roles pass. -/
theorem Folded.Passes.spoken {n : Nat}
    {claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit} {witness : Unit}
    {holds : GroupElement I × Scalar I × Unit → Unit → Prop}
    (passes : Folded.Passes (F := Scalar I) n claim witness holds) :
        Folded.Spoken answers n claim witness holds :=
  Folded.spoken answers n claim witness (fun own => (passes own).1) (fun own => (passes own).2)

/-- What is left may say less. -/
theorem Folded.Passes.mono {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] {n : Nat} {claim : G × (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) ×
    Unit} {witness : Unit} {holds less : G × F × Unit → Unit → Prop}
    (passes : Folded.Passes (F := F) n claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Folded.Passes (F := F) n claim witness less :=
  fun own => ⟨(passes own).1, fun coin => weaker _ _ ((passes own).2 coin)⟩

/-! ## `Sums` -/

/-- **What the speaking roles of `Sums` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Sums.Spoken (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) (witness : Unit)
    (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Sums.exported [n]
      (claimType := .tuple [.primitive key% "group", .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
      (outputType := .tuple []) (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []]
      [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Sums` pass**, from what an author owes at its nodes. -/
theorem Sums.spoken (n : Nat) (claim : GroupElement I ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit) (witness : Unit)
    (folded : Folded.Spoken answers n (claim.1, claim.2.1, claim.2.2.1, ()) witness fun output _ =>
        Sums.check (F := Scalar I) (G := GroupElement I) n
        (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
        ()) output = true)
    : Sums.Spoken answers n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (Sums.callees answers) Sums.accepted Sums.viewed rfl
      fun _ long =>
      .shared rfl (Sums.step0 I n claim rfl) <|
      .shared rfl (Sums.step1 I n claim rfl) <|
      .shared rfl (Sums.step2 I n claim rfl) <|
      .shared rfl (Sums.step3 I n _ _ _ rfl) <|
      .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl folded fun _ output _ known =>
      .tell rfl ((Sums.step5 I _ n claim output rfl).mpr known) <|
      .shared rfl (Sums.step6 I n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Sums` pass**, over any module and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. A protocol that it calls passes in the
same words. -/
abbrev Sums.Passes {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] (n : Nat) (claim : G × (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) ×
    Unit) (witness : Unit) : Prop :=
  Folded.Passes (F := F) n (claim.1, claim.2.1, claim.2.2.1, ()) witness fun output _ => Sums.check
      n (claim.1, (claim.2.1.1, nth claim.2.1.2.1, ()), (claim.2.2.1.1, nth claim.2.2.1.2.1, ()),
      ()) output = true

/-- Where the steps of `Sums` pass by the functions of the text, its speaking roles pass. -/
theorem Sums.Passes.spoken {n : Nat}
    {claim : GroupElement I × (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit} {witness : Unit}
    (passes : Sums.Passes (F := Scalar I) n claim witness) :
        Sums.Spoken answers n claim witness fun _ _ => True :=
  Sums.spoken answers n claim witness (Folded.Passes.spoken answers passes)

/-! ## `Scalars` -/

/-- **What the speaking roles of `Scalars` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Scalars.Spoken (claim : Unit) (witness : Unit) (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Scalars.exported [] (claimType := .tuple []) (outputType := .tuple [])
      (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

omit [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]
    [OfModule I] in
/-- **The speaking roles of `Scalars` pass**, from what an author owes at its nodes. -/
theorem Scalars.spoken (claim : Unit) (witness : Unit)
    : Scalars.Spoken answers claim witness fun _ _ => True :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Scalars.quiet Scalars.viewed rfl fun _ _
      =>
      .sample (Scalars.exported (v := v)).supported rfl rfl rfl rfl rfl fun (_ : Scalar I) =>
      .said (Scalars.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .given (Scalars.exported (v := v)).supported rfl rfl rfl rfl rfl fun (_ : Scalar I) =>
      .shared rfl (Scalars.step3 I) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Scalars` pass**, over any module and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. -/
abbrev Scalars.Passes (_ : Unit) (_ : Unit) : Prop :=
  True

omit [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]
    [OfModule I] in
/-- Where the steps of `Scalars` pass by the functions of the text, its speaking roles pass. -/
theorem Scalars.Passes.spoken {claim : Unit} {witness : Unit}
    (_ : Scalars.Passes claim witness) :
        Scalars.Spoken answers claim witness fun _ _ => True :=
  Scalars.spoken answers claim witness

/-! ## `Moved` -/

/-- **What the speaking roles of `Moved` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Moved.Spoken (n : Nat) (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I
    × Unit) (witness : Scalar I) (holds : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    Scalar I × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Moved.exported [n]
      (claimType := .tuple [.tuple [.primitive key% "group", .sequence n fun _ =>
      .primitive key% "group"], .primitive key% "field"])
      (outputType := .tuple [.tuple [.primitive key% "group", .sequence n fun _ =>
      .primitive key% "group"], .primitive key% "field"]) (shapes := [.primitive key% "field"])
      (others := [.tuple []]) [.primitive key% "field"] [.tuple []] claim (witness, ()) fun output
      result => holds output result.1

/-- **The speaking roles of `Moved` pass**, from what an author owes at its nodes. -/
theorem Moved.spoken (n : Nat) (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    Scalar I × Unit) (witness : Scalar I)
    {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit → Unit → Prop}
    (ended : ∀ coin : Scalar I, holds
        (((folded (F := Scalar I) (G := GroupElement I) n
        (folded (F := Scalar I) (G := GroupElement I) n (claim.1.1, nth claim.1.2.1, ())
        (claim.1.1, nth claim.1.2.1, ()) witness) (claim.1.1, nth claim.1.2.1, ()) coin).1, fun j =>
        (folded (F := Scalar I) (G := GroupElement I) n
        (folded (F := Scalar I) (G := GroupElement I) n (claim.1.1, nth claim.1.2.1, ())
        (claim.1.1, nth claim.1.2.1, ()) witness) (claim.1.1, nth claim.1.2.1, ()) coin).2.1 j, ()),
        claim.2.1 + witness * coin, ()) ())
    : Moved.Spoken answers n claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Moved.quiet Moved.viewed rfl fun _ _ =>
      .own rfl rfl (Moved.known0 n claim rfl) <|
      .own rfl rfl (Moved.known1 n claim rfl) <|
      .own rfl rfl (Moved.known2 n ((claim.1.1, nth claim.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit) ((claim.1.1, nth claim.1.2.1, ()) : GroupElement I ×
          (Nat → GroupElement I) × Unit) witness rfl) <|
      .own rfl rfl (Moved.known3 n witness _ rfl) <|
      .said (Moved.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .given (Moved.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Scalar I) =>
      .shared rfl (Moved.step6 I n _ rfl) <|
      .shared rfl (Moved.step7 I n claim rfl) <|
      .shared rfl (Moved.known8 n (folded (F := Scalar I) (G := GroupElement I) n
          (claim.1.1, nth claim.1.2.1, ()) (claim.1.1, nth claim.1.2.1, ()) witness) _ coin rfl) <|
      .shared rfl (Moved.step9 I n claim rfl) <|
      .shared rfl (Moved.step10 I n _ rfl) <|
      .shared rfl (Moved.step11 I n _ coin rfl) <|
      .shared rfl (Moved.step12 I n _ _ rfl) <|
      .shared rfl (Moved.step13 I n _ _ rfl) <|
      .shared rfl (Moved.step14 I n) <|
      .done ⟨((((folded (F := Scalar I) (G := GroupElement I) n
          (folded (F := Scalar I) (G := GroupElement I) n (claim.1.1, nth claim.1.2.1, ())
          (claim.1.1, nth claim.1.2.1, ()) witness) (claim.1.1, nth claim.1.2.1, ()) coin).1, fun j
          => (folded (F := Scalar I) (G := GroupElement I) n
          (folded (F := Scalar I) (G := GroupElement I) n (claim.1.1, nth claim.1.2.1, ())
          (claim.1.1, nth claim.1.2.1, ()) witness) (claim.1.1, nth claim.1.2.1, ()) coin).2.1 j,
          ()), claim.2.1 + witness * coin, ()) : (GroupElement I × (Fin n → GroupElement I) × Unit)
          × Scalar I × Unit), ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Moved` pass**, over any module and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Moved.Passes {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] (n : Nat) (claim : (G × (Fin n → G) × Unit) × F × Unit) (witness : F)
    (holds : (G × (Fin n → G) × Unit) × F × Unit → Unit → Prop) : Prop :=
  ∀ coin : F, holds (((folded n (folded n (claim.1.1, nth claim.1.2.1, ())
      (claim.1.1, nth claim.1.2.1, ()) witness) (claim.1.1, nth claim.1.2.1, ()) coin).1, fun j =>
      (folded n (folded n (claim.1.1, nth claim.1.2.1, ()) (claim.1.1, nth claim.1.2.1, ()) witness)
      (claim.1.1, nth claim.1.2.1, ()) coin).2.1 j, ()), claim.2.1 + witness * coin, ()) ()

/-- Where the steps of `Moved` pass by the functions of the text, its speaking roles pass. -/
theorem Moved.Passes.spoken {n : Nat}
    {claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit}
    {witness : Scalar I} {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I ×
    Unit → Unit → Prop}
    (passes : Moved.Passes n claim witness holds) :
        Moved.Spoken answers n claim witness holds :=
  Moved.spoken answers n claim witness passes

/-- What is left may say less. -/
theorem Moved.Passes.mono {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] {n : Nat} {claim : (G × (Fin n → G) × Unit) × F × Unit} {witness : F}
    {holds less : (G × (Fin n → G) × Unit) × F × Unit → Unit → Prop}
    (passes : Moved.Passes n claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Moved.Passes n claim witness less :=
  fun coin => weaker _ _ (passes coin)

/-! ## `Repeated` -/

/-- **What the speaking roles of `Repeated` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Repeated.Spoken (n rounds2 times : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit) (witness : Unit)
    (holds : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Repeated.exported [n, rounds2, times]
      (claimType := .tuple [.tuple [.primitive key% "group", .sequence n fun _ =>
      .primitive key% "group"], .primitive key% "field"])
      (outputType := .tuple [.tuple [.primitive key% "group", .sequence n fun _ =>
      .primitive key% "group"], .tuple
      [.primitive key% "group", .sequence n fun _ => .primitive key% "group"]])
      (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

omit [Ring (Scalar I)] [AddCommGroup (GroupElement I)] [Module (Scalar I) (GroupElement I)]
    [OfModule I] in
/-- **The speaking roles of `Repeated` pass**, from what an author owes at its nodes. -/
theorem Repeated.spoken (n rounds2 times : Nat)
    (claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit) (witness : Unit)
    {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Unit → Prop}
    (rounds : ∀ own : Scalar I, ∃ kept : (i : Nat) → GroupElement I × (Fin n → GroupElement I) ×
        Unit → Scalar I → Prop, kept 0 claim.1 claim.2.1 ∧
        (∀ i, i < rounds2 → ∀ state state2, kept i state state2 → Scalars.Spoken answers () witness
        (fun _ _ => True) ∧ ∃ kept2 : (j : Nat) → GroupElement I × (Fin n → GroupElement I) × Unit →
        Scalar I → Prop, kept2 0 state state2 ∧
        (∀ j, j < times → ∀ state3 state4, kept2 j state3 state4 → Moved.Spoken answers n
        (state3, state4, ()) own fun output _ => kept2 (j + 1) output.1 output.2.1) ∧ ∀ last last2,
        kept2 times last last2 → kept (i + 1) last last2) ∧ ∀ last last2, kept rounds2 last last2 →
        holds (last, last, ()) ())
    : Repeated.Spoken answers n rounds2 times claim witness holds :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Repeated.callees answers)
      Repeated.accepted Repeated.viewed rfl fun _ long =>
      .sample (Repeated.exported (v := v)).supported rfl rfl rfl rfl rfl fun (own : Scalar I) =>
      .shared rfl (Repeated.step1 I n rounds2 times claim rfl) <|
      .shared rfl (Repeated.step2 I n rounds2 times claim rfl) <|
      have ⟨kept, starts, step, ended⟩ := (rounds own)
      .rounds (count := rounds2) rfl rfl rfl rfl rfl
          [.typed fun _ => .tuple [.primitive key% "group", .sequence n fun _ =>
          .primitive key% "group"], .typed fun _ => .primitive key% "field"] [] rfl
        (fun i current => kept i current.1 current.2.1) (claim.1, claim.2.1, ()) rfl starts
        (fun i below ⟨state, (state2 : Scalar I), _⟩ known =>
          .shared rfl (Repeated.step3_0 I n rounds2 times i) <|
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl
              (step i below state state2 known).1 fun _ _ _ _ =>
          have ⟨kept2, starts, moved, ended⟩ := (step i below state state2 known).2
          .rounds (count := times) rfl rfl rfl rfl rfl
              [.typed fun _ => .tuple [.primitive key% "group", .sequence n fun _ =>
              .primitive key% "group"], .typed fun _ => .primitive key% "field"] [] rfl
            (fun j current => kept2 j current.1 current.2.1) (state, state2, ()) rfl starts
            (fun j below2 ⟨state3, (state4 : Scalar I), _⟩ known2 =>
              .shared rfl (Repeated.step3_2_0 I n rounds2 times i j state3 state4 rfl) <|
              .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl
                  (moved j below2 state3 state4 known2) fun _ output _ known3 =>
              .shared rfl (Repeated.step3_2_2 I n rounds2 times i j output rfl) <|
              .shared rfl (Repeated.step3_2_3 I n rounds2 times i j output rfl) <|
              .done ⟨(output.1, output.2.1, ()), rfl, known3⟩)
            fun _ ⟨last, (last2 : Scalar I), _⟩ known2 =>
          .done ⟨(last, last2, ()), rfl, (ended last last2 known2)⟩)
        fun _ ⟨last, (last2 : Scalar I), _⟩ known =>
      .shared rfl (Repeated.step4 I n rounds2 times last rfl) <|
      .shared rfl (Repeated.step5 I n rounds2 times) <|
      .done ⟨((last, last, ()) : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
          (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit), ((), ()), rfl, rfl,
          (ended last last2 known)⟩

/-- **The steps of `Repeated` pass**, over any module and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the roles sample. A protocol that it calls passes in the same words. -/
abbrev Repeated.Passes {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] (n rounds2 times : Nat) (claim : (G × (Fin n → G) × Unit) × F × Unit)
    (witness : Unit) (holds : (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) × Unit → Unit →
    Prop) : Prop :=
  ∀ own : F, ∃ kept : (i : Nat) → G × (Fin n → G) × Unit → F → Prop,
      kept 0 claim.1 claim.2.1 ∧
      (∀ i, i < rounds2 → ∀ state state2, kept i state state2 → Scalars.Passes () witness ∧
      ∃ kept2 : (j : Nat) → G × (Fin n → G) × Unit → F → Prop,
      kept2 0 state state2 ∧
      (∀ j, j < times → ∀ state3 state4, kept2 j state3 state4 → Moved.Passes n (state3, state4, ())
          own fun output _ => kept2 (j + 1) output.1 output.2.1) ∧
      ∀ last last2, kept2 times last last2 → kept (i + 1) last last2) ∧
      ∀ last last2, kept rounds2 last last2 → holds (last, last, ()) ()

/-- Where the steps of `Repeated` pass by the functions of the text, its speaking roles pass. -/
theorem Repeated.Passes.spoken {n rounds2 times : Nat}
    {claim : (GroupElement I × (Fin n → GroupElement I) × Unit) × Scalar I × Unit} {witness : Unit}
    {holds : (GroupElement I × (Fin n → GroupElement I) × Unit) ×
    (GroupElement I × (Fin n → GroupElement I) × Unit) × Unit → Unit → Prop}
    (passes : Repeated.Passes n rounds2 times claim witness holds) :
        Repeated.Spoken answers n rounds2 times claim witness holds :=
  Repeated.spoken answers n rounds2 times claim witness
      (fun own => have ⟨kept, starts, step, ended⟩ := (passes own);
      ⟨kept, starts, fun i below state state2 known =>
      ⟨Scalars.Passes.spoken answers (step i below state state2 known).1, have
      ⟨kept, starts, moved, ended⟩ := (step i below state state2 known).2;
      ⟨kept, starts, fun j below2 state3 state4 known => Moved.Passes.spoken answers
      (moved j below2 state3 state4 known), ended⟩⟩, ended⟩)

/-- What is left may say less. -/
theorem Repeated.Passes.mono {F G : Type} [Ring F] [AddCommGroup G] [Module F G] [DecidableEq F]
    [DecidableEq G] {n rounds2 times : Nat} {claim : (G × (Fin n → G) × Unit) × F × Unit}
    {witness : Unit} {holds less : (G × (Fin n → G) × Unit) × (G × (Fin n → G) × Unit) × Unit → Unit
    → Prop}
    (passes : Repeated.Passes n rounds2 times claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Repeated.Passes n rounds2 times claim witness less :=
  fun own => have ⟨kept, starts, step, ended⟩ := (passes own);
      ⟨kept, starts, step, fun last last2 known => weaker _ _ (ended last last2 known)⟩

end

end QuodSchemesTests.Support.TwoRowsRules
