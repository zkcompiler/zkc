module

public import QuodSchemesTests.Support.Forms.SpokenSteps

/-!
# The speaking rule of each protocol of the text `forms`

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.

The roles that speak pass, from what an author owes at the nodes.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Answers` -/

/-- **What the speaking roles of `Answers` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Answers.Spoken (message' : Nat) (claim : Fin (message' + 1) → Element I) (witness : Unit)
    (holds : Element I → Unit → Prop) : Prop :=
  Law.Spoken answers Answers.exported [message']
      (claimType := .sequence (message' + 1) fun _ => .primitive key% "field")
      (outputType := .primitive key% "field") (shapes := [.tuple []]) (others := [.tuple []])
      [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Answers` pass**, from what an author owes at its nodes. -/
theorem Answers.spoken (message' : Nat) (claim : Fin (message' + 1) → Element I) (witness : Unit)
    {holds : Element I → Unit → Prop}
    (passes1 : Answers.check1 message' = true)
    (passes2 : ∀ coin : Element I, check (F := Element I) coin (nth claim 0) = true)
    (passes3 : ∀ coin : Element I, Answers.check2 (F := Element I) message' (nth claim 0) coin coin
        = true)
    (passes4 : ∀ coin : Element I, not_ (decide (coin = FormsRules.plain (F := Element I) coin)) =
        true)
    (ended : ∀ _ : Element I, holds (FormsRules.plain (F := Element I) (nth claim 0)) ())
    : Answers.Spoken answers message' claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Answers.quiet Answers.viewed rfl fun _ _
      =>
      .own rfl rfl (Answers.known0 message' claim rfl) <|
      .said (Answers.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Answers.step2 I _ message').mpr passes1) <|
      .given (Answers.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .said (Answers.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .said (Answers.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Answers.step6 I _ message' _ _ rfl).mpr (passes2 coin)) <|
      .tell rfl ((Answers.step7 I _ message' _ coin _ rfl).mpr (passes3 coin)) <|
      .shared rfl (Answers.step8 I message' coin rfl) <|
      .shared rfl (Answers.step9 I message' _ _ rfl) <|
      .tell rfl ((Answers.step10 I _ message' _ rfl).mpr (passes4 coin)) <|
      .shared rfl (Answers.step11 I message' _ rfl) <|
      .shared rfl (Answers.step12 I message') <|
      .done ⟨FormsRules.plain (F := Element I) (nth claim 0), ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Answers` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Answers.Passes {F : Type} [Ring F] [DecidableEq F] (message' : Nat)
    (claim : Fin (message' + 1) → F) (_ : Unit) (holds : F → Unit → Prop) : Prop :=
  Answers.check1 message' = true ∧
      ∀ coin : F, check coin (nth claim 0) = true ∧
      Answers.check2 message' (nth claim 0) coin coin = true ∧
      not_ (decide (coin = FormsRules.plain coin)) = true ∧
      holds (FormsRules.plain (nth claim 0)) ()

/-- Where the steps of `Answers` pass by the functions of the text, its speaking roles pass. -/
theorem Answers.Passes.spoken {message' : Nat} {claim : Fin (message' + 1) → Element I}
    {witness : Unit} {holds : Element I → Unit → Prop}
    (passes : Answers.Passes message' claim witness holds) :
        Answers.Spoken answers message' claim witness holds :=
  Answers.spoken answers message' claim witness passes.1 (fun coin => (passes.2 coin).1)
      (fun coin => (passes.2 coin).2.1) (fun coin => (passes.2 coin).2.2.1)
      (fun coin => (passes.2 coin).2.2.2)

/-- What is left may say less. -/
theorem Answers.Passes.mono {F : Type} [Ring F] [DecidableEq F] {message' : Nat}
    {claim : Fin (message' + 1) → F} {witness : Unit} {holds less : F → Unit → Prop}
    (passes : Answers.Passes message' claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Answers.Passes message' claim witness less :=
  ⟨passes.1, fun coin => ⟨(passes.2 coin).1,
      ⟨(passes.2 coin).2.1, ⟨(passes.2 coin).2.2.1, weaker _ _ (passes.2 coin).2.2.2⟩⟩⟩⟩

/-! ## `Powers` -/

/-- **What the speaking roles of `Powers` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Powers.Spoken (n : Nat) (claim : Element I) (witness : Unit)
    (holds : Element I → Unit → Prop) : Prop :=
  Law.Spoken answers Powers.exported [n] (claimType := .primitive key% "field")
      (outputType := .primitive key% "field") (shapes := [.tuple []]) (others := [.tuple []])
      [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Powers` pass**, from what an author owes at its nodes. -/
theorem Powers.spoken (n : Nat) (claim : Element I) (witness : Unit)
    {holds : Element I → Unit → Prop}
    (rounds : ∀ coin : Element I, ∃ kept : (i : Nat) → Element I → Prop, kept 0
        ((1 : Nat) : Element I) ∧ (∀ i, i < n → ∀ state, kept i state → kept (i + 1) (state * coin))
        ∧ ∀ last, kept n last → holds (last * claim) ())
    : Powers.Spoken answers n claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Powers.quiet Powers.viewed rfl fun _ _ =>
      .given (Powers.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .said (Powers.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .shared rfl (Powers.step2 I n) <|
      .shared rfl (Powers.step3 I n _ rfl) <|
      have ⟨kept, starts, step, ended⟩ := (rounds coin)
      .rounds (count := n) rfl rfl rfl rfl rfl [.typed fun _ => .primitive key% "field"] [] rfl
        (fun i current => kept i current.1) ((((1 : Nat) : Element I) : Element I), ()) rfl starts
        (fun i below ⟨(state : Element I), _⟩ known =>
          .shared rfl (Powers.step4_0 I n i state coin rfl) <|
          .done ⟨((state * coin : Element I), ()), rfl, (step i below state known)⟩)
        fun _ ⟨(last : Element I), _⟩ known =>
      .shared rfl (Powers.step5 I n last _ rfl) <|
      .shared rfl (Powers.step6 I n) <|
      .done ⟨(last * claim : Element I), ((), ()), rfl, rfl, (ended last known)⟩

/-- **The steps of `Powers` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Powers.Passes {F : Type} [Ring F] [DecidableEq F] (n : Nat) (claim : F) (_ : Unit)
    (holds : F → Unit → Prop) : Prop :=
  ∀ coin : F, ∃ kept : (i : Nat) → F → Prop,
      kept 0 ((1 : Nat) : F) ∧
      (∀ i, i < n → ∀ state, kept i state → kept (i + 1) (state * coin)) ∧
      ∀ last, kept n last → holds (last * claim) ()

/-- Where the steps of `Powers` pass by the functions of the text, its speaking roles pass. -/
theorem Powers.Passes.spoken {n : Nat} {claim : Element I} {witness : Unit}
    {holds : Element I → Unit → Prop}
    (passes : Powers.Passes n claim witness holds) :
        Powers.Spoken answers n claim witness holds :=
  Powers.spoken answers n claim witness
      (fun coin => have ⟨kept, starts, step, ended⟩ := (passes coin); ⟨kept, starts, step, ended⟩)

/-- What is left may say less. -/
theorem Powers.Passes.mono {F : Type} [Ring F] [DecidableEq F] {n : Nat} {claim : F}
    {witness : Unit} {holds less : F → Unit → Prop}
    (passes : Powers.Passes n claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Powers.Passes n claim witness less :=
  fun coin => have ⟨kept, starts, step, ended⟩ := (passes coin);
      ⟨kept, starts, step, fun last known => weaker _ _ (ended last known)⟩

/-! ## `Names` -/

/-- **What the speaking roles of `Names` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Names.Spoken (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit) (witness : Unit)
    (holds : ByteArray × (Fin n → ByteArray) × Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Names.exported [n]
      (claimType := .tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n fun _ =>
      .bytes, .bytes]) (outputType := .tuple [.bytes, .sequence n fun _ => .bytes])
      (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `Names` pass**, from what an author owes at its nodes. -/
theorem Names.spoken (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit) (witness : Unit)
    {holds : ByteArray × (Fin n → ByteArray) × Unit → Unit → Prop}
    (passes : ∀ coin : Bool, Names.check n ((nth claim.1.1, claim.1.2.1, ()), nth claim.2.1, ())
        coin = true)
    (ended : ∀ _ : Bool, holds (newest n (nth claim.2.1) claim.2.2.1, claim.2.1, ()) ())
    : Names.Spoken answers n claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Names.quiet Names.viewed rfl fun _ _ =>
      .own rfl rfl (Names.known0 n claim rfl) <|
      .own rfl rfl (Names.known1 n claim rfl) <|
      .own rfl rfl (Names.known2 n _ _ rfl) <|
      .said (Names.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .given (Names.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Bool) =>
      .tell rfl ((Names.known5 _ n (((nth claim.1.1, claim.1.2.1, ()), nth claim.2.1, ()) :
          ((Nat → Bool) × Bool × Unit) × (Nat → ByteArray) × Unit) coin rfl).mpr (passes coin)) <|
      .shared rfl (Names.step6 I n _ rfl) <|
      .shared rfl (Names.step7 I n claim rfl) <|
      .shared rfl (Names.known8 n (nth claim.2.1 : Nat → ByteArray) _ rfl) <|
      .shared rfl (Names.step9 I n claim rfl) <|
      .shared rfl (Names.step10 I n _ _ rfl) <|
      .shared rfl (Names.step11 I n) <|
      .done ⟨((newest n (nth claim.2.1) claim.2.2.1, claim.2.1, ()) : ByteArray ×
          (Fin n → ByteArray) × Unit), ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Names` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Names.Passes (n : Nat) (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) ×
    ByteArray × Unit) (_ : Unit) (holds : ByteArray × (Fin n → ByteArray) × Unit → Unit → Prop) :
    Prop :=
  ∀ coin : Bool, Names.check n ((nth claim.1.1, claim.1.2.1, ()), nth claim.2.1, ()) coin = true ∧
      holds (newest n (nth claim.2.1) claim.2.2.1, claim.2.1, ()) ()

/-- Where the steps of `Names` pass by the functions of the text, its speaking roles pass. -/
theorem Names.Passes.spoken {n : Nat}
    {claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit}
    {witness : Unit} {holds : ByteArray × (Fin n → ByteArray) × Unit → Unit → Prop}
    (passes : Names.Passes n claim witness holds) :
        Names.Spoken answers n claim witness holds :=
  Names.spoken answers n claim witness (fun coin => (passes coin).1) (fun coin => (passes coin).2)

/-- What is left may say less. -/
theorem Names.Passes.mono {n : Nat}
    {claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit}
    {witness : Unit} {holds less : ByteArray × (Fin n → ByteArray) × Unit → Unit → Prop}
    (passes : Names.Passes n claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Names.Passes n claim witness less :=
  fun coin => ⟨(passes coin).1, weaker _ _ (passes coin).2⟩

end

end QuodSchemesTests.Support.FormsRules
