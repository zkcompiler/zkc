module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemesTests.Support.Inverses.Nodes
public import QuodSchemesTests.Support.Inverses.Steps

/-!
# The rule of each protocol of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand.

It gives evidence of the protocol at the relations of an author, from evidence of what the protocol
calls.
-/

namespace QuodSchemesTests.Support.InversesRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Inverses
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Divides` -/

/-- Evidence of `Divides` at sizes, at types as an author writes them. -/
abbrev Divides.Evidence (valid : Element I × Element I × Unit → Prop) (holds : Unit → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Divides.exported []
      (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple []) valid holds largest

/-- **`Divides` from an author's part of a round**: it calls nothing. -/
noncomputable def Divides.sound {valid : Element I × Element I × Unit → Prop} {holds : Unit → Prop}
    {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Divides.linked []
        (Round.along (Divides.claimType) valid) (Round.along (Divides.outputType) holds))
    (within : Law.Within argument largest) : Divides.Evidence answers valid holds largest :=
  .ofArgument Divides.plain rfl (Divides.claimType) (Divides.outputType) argument within

/-- **`Divides` from a count of its coins**: where the claim is not valid, whatever is said before
the coin, there are no more than `count` coins after which something can be said that passes its
checks and gives an output claim that holds. -/
noncomputable def Divides.sound_few {count : Nat} {valid : Element I × Element I × Unit → Prop}
    {holds : Unit → Prop}
    (few : ∀ (claim : Element I × Element I × Unit) (message1 : Element I), ¬ valid claim →
        {coin : Element I | ∃ (message2 : Element I × Element I × Unit), taken (F := Element I)
        (claim.1, claim.2.1, ()) (message2.1, message2.2.1, ()) (message1 + coin) = true ∧ holds
        ()}.ncard ≤ count) :
    Divides.Evidence answers valid holds ((count : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  .ofFew Divides.plain rfl (Divides.claimType) (Divides.wireType) (Divides.outputType) rfl
    fun claim message1 => ⟨chance_of_count rfl (fun coin (message2, ()) ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Divides.gives I _ claim (message1, coin, message2, ()))
            gave
        ⟨message2, passes, (of_finish gives gave held :)⟩) (few claim message1), fun _ _ => trivial⟩

end

end QuodSchemesTests.Support.InversesRules
