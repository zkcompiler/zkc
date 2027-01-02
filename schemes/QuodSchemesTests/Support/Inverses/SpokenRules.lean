module

public import QuodSchemesTests.Support.Inverses.SpokenSteps

/-!
# The speaking rule of each protocol of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

The roles that speak pass, from what an author owes at the nodes.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Divides` -/

/-- **What the speaking roles of `Divides` pass** at a claim and at what they know: their run is
accepted, with no error, with an output and results of which `holds` holds. -/
abbrev Divides.Spoken (claim : Element I × Element I × Unit)
    (witness : Element I × Element I × Unit) (holds : Unit → Unit → Prop) : Prop :=
  Law.Spoken answers Divides.exported []
      (claimType := .tuple [.primitive key% "field", .primitive key% "field"])
      (outputType := .tuple []) (shapes :=
      [.tuple [.primitive key% "field", .primitive key% "field"]]) (others := [.tuple []])
      [.tuple [.primitive key% "field", .primitive key% "field"]] [.tuple []] claim (witness, ())
      fun output result => holds output result.1

/-- **The speaking roles of `Divides` pass**, from what an author owes at its nodes. -/
theorem Divides.spoken (claim : Element I × Element I × Unit)
    (witness : Element I × Element I × Unit)
    (passes : ∀ own coin : Element I, taken (F := Element I) claim
        (witness.1 * (own + coin), witness.2.1 * (own + coin), ()) (own + coin) = true)
    : Divides.Spoken answers claim witness fun _ _ => True :=
  .of_nodes rfl rfl .nil (fun _ member => nomatch member) Divides.quiet Divides.viewed rfl fun _ _
      =>
      .sample (Divides.exported (v := v)).supported rfl rfl rfl rfl rfl fun (own : Element I) =>
      .said (Divides.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .given (Divides.exported (v := v)).supported rfl rfl rfl rfl rfl fun (coin : Element I) =>
      .own rfl rfl (Divides.known3 own coin rfl) <|
      .own rfl rfl (Divides.known4 witness rfl) <|
      .own rfl rfl (Divides.known5 _ _ rfl) <|
      .own rfl rfl (Divides.known6 witness rfl) <|
      .own rfl rfl (Divides.known7 _ _ rfl) <|
      .own rfl rfl (Divides.known8 _ _ rfl) <|
      .said (Divides.exported (v := v)).supported rfl rfl rfl rfl rfl rfl <|
      .shared rfl (Divides.step10 I _ coin rfl) <|
      .tell rfl ((Divides.step11 I _ claim _ _ rfl).mpr (passes own coin)) <|
      .shared rfl (Divides.step12 I) <|
      .done ⟨(), ((), ()), rfl, rfl, trivial⟩

/-- **The steps of `Divides` pass**, over any ring and by the functions of the text alone: from a
claim and what the speaking roles know, each check is true, whatever the coins are and whatever the
roles sample. -/
abbrev Divides.Passes {F : Type} [Ring F] [DecidableEq F] (claim : F × F × Unit)
    (witness : F × F × Unit) : Prop :=
  ∀ own : F, ∀ coin : F, taken claim (witness.1 * (own + coin), witness.2.1 * (own + coin), ())
      (own + coin) = true

/-- Where the steps of `Divides` pass by the functions of the text, its speaking roles pass. -/
theorem Divides.Passes.spoken {claim : Element I × Element I × Unit}
    {witness : Element I × Element I × Unit}
    (passes : Divides.Passes claim witness) :
        Divides.Spoken answers claim witness fun _ _ => True :=
  Divides.spoken answers claim witness passes

end

end QuodSchemesTests.Support.InversesRules
