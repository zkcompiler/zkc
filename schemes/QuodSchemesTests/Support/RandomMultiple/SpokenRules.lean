module

public import QuodSchemesTests.Support.RandomMultiple.SpokenSteps

/-!
# The speaking rule of each protocol of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

The roles that speak pass, from what an author owes at the nodes.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Multiple` -/

/-- **What the speaking roles of `Multiple` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Multiple.Spoken (claim : Element I) (witness : Unit) (holds : Element I → Unit → Prop) : Prop
    :=
  Law.Spoken answers Multiple.exported [] (claimType := .primitive key% "field")
      (outputType := .primitive key% "field") (shapes := [.tuple []]) (others := [.tuple []])
      [.tuple []] [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Multiple` pass**, from what an author owes at its nodes. -/
theorem Multiple.spoken (claim : Element I) (witness : Unit) {holds : Element I → Unit → Prop}
    (passes : Multiple.check (F := Element I) claim claim = true)
    (ended : ∀ coin : Element I, holds (claim * coin) ())
    : Multiple.Spoken answers claim witness holds :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Multiple.quiet Multiple.viewed rfl fun _ _
      _ =>
      .said (Multiple.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .tell rfl ((Multiple.step1 I _ claim _ rfl).mpr passes) <|
      .given (Multiple.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .shared rfl (Multiple.step3 I _ coin rfl) <|
      .shared rfl (Multiple.step4 I) <|
      .done ⟨(claim * coin : Element I), ((), ()), rfl, rfl, (ended coin)⟩

/-- **The steps of `Multiple` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true and `holds` holds of what is left,
whatever the coins are. -/
abbrev Multiple.Passes {F : Type} [Ring F] [DecidableEq F] (claim : F) (_ : Unit)
    (holds : F → Unit → Prop) : Prop :=
  Multiple.check claim claim = true ∧
      ∀ coin : F, holds (claim * coin) ()

/-- Where the steps of `Multiple` pass by the functions of the text, its speaking roles pass. -/
theorem Multiple.Passes.spoken {claim : Element I} {witness : Unit}
    {holds : Element I → Unit → Prop}
    (passes : Multiple.Passes claim witness holds) :
        Multiple.Spoken answers claim witness holds :=
  Multiple.spoken answers claim witness passes.1 passes.2

/-- What is left may say less. -/
theorem Multiple.Passes.mono {F : Type} [Ring F] [DecidableEq F] {claim : F} {witness : Unit}
    {holds less : F → Unit → Prop}
    (passes : Multiple.Passes claim witness holds)
        (weaker : ∀ output result, holds output result → less output result) :
        Multiple.Passes claim witness less :=
  ⟨passes.1, fun coin => weaker _ _ (passes.2 coin)⟩

/-! ## `Multiples` -/

/-- **What the speaking roles of `Multiples` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Multiples.Spoken (n : Nat) (claim : Element I) (witness : Unit) (holds : Unit → Unit → Prop)
    : Prop :=
  Law.Spoken answers Multiples.exported [n] (claimType := .primitive key% "field")
      (outputType := .tuple []) (shapes := [.tuple []]) (others := [.tuple []]) [.tuple []]
      [.tuple []] claim (witness, ()) fun output result => holds output result.1

/-- **The speaking roles of `Multiples` pass**, from what an author owes at its nodes. -/
theorem Multiples.spoken (n : Nat) (claim : Element I) (witness : Unit)
    {kept : (i : Nat) → Element I → Prop}
    (starts : kept 0 claim)
    (multiple : ∀ i, i < n → ∀ state, kept i state → Multiple.Spoken answers state witness
        fun output _ => kept (i + 1) output)
    (ended : ∀ last, kept n last → is_zero (F := Element I) last = true)
    : Multiples.Spoken answers n claim witness fun _ _ => True :=
  .of_nodes rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (Multiples.callees answers) Multiples.accepted
      Multiples.viewed rfl fun _ _ long =>
      .rounds (count := n) rfl rfl rfl rfl rfl [.typed fun _ => .primitive key% "field"] [] rfl
        (fun i current => kept i current.1) (claim, ()) rfl starts
        (fun i below ⟨(state : Element I), _⟩ known =>
          .called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl (multiple i below state known)
              fun _ (output : Element I) _ known2 =>
          .done ⟨(output, ()), rfl, known2⟩)
        fun _ ⟨(last : Element I), _⟩ known =>
      .tell rfl ((Multiples.step1 I _ n last rfl).mpr (ended last known)) <|
      .shared rfl (Multiples.step2 I n) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Multiples` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true. A protocol that it calls passes in the
same words. A loop passes by what is kept between its rounds. -/
abbrev Multiples.Passes {F : Type} [Ring F] [DecidableEq F] (n : Nat) (claim : F) (witness : Unit) :
    Prop :=
  ∃ kept : (i : Nat) → F → Prop,
      kept 0 claim ∧
      (∀ i, i < n → ∀ state, kept i state → Multiple.Passes state witness fun output _ => kept
          (i + 1) output) ∧
      ∀ last, kept n last → is_zero last = true

/-- Where the steps of `Multiples` pass by the functions of the text, its speaking roles pass. -/
theorem Multiples.Passes.spoken {n : Nat} {claim : Element I} {witness : Unit}
    (passes : Multiples.Passes n claim witness) :
        Multiples.Spoken answers n claim witness fun _ _ => True :=
  have ⟨_, starts, multiple, ended⟩ := passes;
      Multiples.spoken answers n claim witness starts
          (fun i below state known => Multiple.Passes.spoken answers (multiple i below state known))
          ended

end

end QuodSchemesTests.Support.RandomMultipleRules
