module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemesTests.Support.Forms.Nodes
public import QuodSchemesTests.Support.Forms.Steps

/-!
# The rule of each protocol of the text `forms`

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand.

It gives evidence of the protocol at the relations of an author, from evidence of what the protocol
calls.
-/

namespace QuodSchemesTests.Support.FormsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.Forms
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Answers` -/

/-- Evidence of `Answers` at sizes, at types as an author writes them. -/
abbrev Answers.Evidence (message' : Nat) (valid : (Fin (message' + 1) → Element I) → Prop)
    (holds : Element I → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Answers.exported [message']
      (.sequence (message' + 1) fun _ => .primitive key% "field") (.primitive key% "field") valid
      holds largest

/-- **`Answers` from an author's part of a round**: it calls nothing. -/
noncomputable def Answers.sound (message' : Nat) {valid : (Fin (message' + 1) → Element I) → Prop}
    {holds : Element I → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Answers.linked [message']
        (Round.along (Answers.claimType message') valid)
        (Round.along (Answers.outputType message') holds))
    (within : Law.Within argument largest) : Answers.Evidence answers message' valid holds largest
        :=
  .ofArgument Answers.plain rfl (Answers.claimType message') (Answers.outputType message') argument
      within

/-- **`Answers` from a count of its coins**: where the claim is not valid, whatever is said before
the coin, there are no more than `count` coins after which something can be said that passes its
checks and gives an output claim that holds. -/
noncomputable def Answers.sound_few (message' : Nat) {count : Nat}
    {valid : (Fin (message' + 1) → Element I) → Prop} {holds : Element I → Prop}
    (few : ∀ (claim : Fin (message' + 1) → Element I) (message1 : Element I), ¬ valid claim →
        {coin : Element I | ∃ (message2 : Element I) (_message3 : Fin (message' + 1) → Element I),
        Answers.check1 message' = true ∧ check (F := Element I) message2 message1 = true ∧
        Answers.check2 (F := Element I) message' message1 coin message2 = true ∧ not_
        (decide (message2 = FormsRules.plain (F := Element I) coin)) = true ∧ holds
        (FormsRules.plain (F := Element I) message1)}.ncard ≤ count) :
    Answers.Evidence answers message' valid holds
        ((count : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  .ofFew Answers.plain rfl (Answers.claimType message') (Answers.wireType message')
      (Answers.outputType message') rfl
    fun claim message1 => ⟨chance_of_count rfl (fun coin (message2, message3, ()) ⟨_, gave, held⟩ =>
        have ⟨passes1, gives⟩ := of_demand
            (Answers.gives I _ message' claim (message1, coin, message2, message3, ())) gave
        have ⟨passes2, gives⟩ := of_demand gives gave
        have ⟨passes3, gives⟩ := of_demand gives gave
        have ⟨passes4, gives⟩ := of_demand gives gave
        ⟨message2, message3, passes1, passes2, passes3, passes4, (of_finish gives gave held :)⟩)
            (few claim message1), fun _ _ _ => trivial⟩

/-! ## `Powers` -/

/-- Evidence of `Powers` at sizes, at types as an author writes them. -/
abbrev Powers.Evidence (n : Nat) (valid : Element I → Prop) (holds : Element I → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Powers.exported [n] (.primitive key% "field")
      (.primitive key% "field") valid holds largest

-- `Powers` has no rule here: it calls nothing and is no round.

/-! ## `Names` -/

/-- Evidence of `Names` at sizes, at types as an author writes them. -/
abbrev Names.Evidence (n : Nat)
    (valid : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit → Prop)
    (holds : ByteArray × (Fin n → ByteArray) × Unit → Prop) (largest : ENNReal) :=
  Law.Evidence (I := I) answers Names.exported [n]
      (.tuple [.tuple [.sequence (n + 1) fun _ => .bool, .bool], .sequence n fun _ => .bytes,
      .bytes]) (.tuple [.bytes, .sequence n fun _ => .bytes]) valid holds largest

/-- **`Names` from an author's part of a round**: it calls nothing. -/
noncomputable def Names.sound (n : Nat)
    {valid : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit → Prop}
    {holds : ByteArray × (Fin n → ByteArray) × Unit → Prop} {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Names.linked [n]
        (Round.along (Names.claimType n) valid) (Round.along (Names.outputType n) holds))
    (within : Law.Within argument largest) : Names.Evidence answers n valid holds largest :=
  .ofArgument Names.plain rfl (Names.claimType n) (Names.outputType n) argument within

/-- **`Names` from a count of its coins**: where the claim is not valid, whatever is said, no more
than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Names.sound_few (n : Nat) {count : Nat}
    {valid : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit → Prop}
    {holds : ByteArray × (Fin n → ByteArray) × Unit → Prop}
    (few : ∀ (claim : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × ByteArray × Unit)
        (message : ((Fin (n + 1) → Bool) × Bool × Unit) × (Fin n → ByteArray) × Unit), ¬ valid claim
        → {coin : Bool | Names.check n ((nth message.1.1, message.1.2.1, ()), nth message.2.1, ())
        coin = true ∧ holds (newest n (nth message.2.1) claim.2.2.1, fun j => nth claim.2.1 j,
        ())}.ncard ≤ count) :
    Names.Evidence answers n valid holds ((count : ENNReal) / (Nat.card Bool : ENNReal)) :=
  .ofFew Names.plain rfl (Names.claimType n) (Names.wireType n) (Names.outputType n) rfl
    fun claim message => ⟨chance_of_count rfl (fun coin () ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Names.gives I _ n claim (message, coin, ())) gave
        ⟨passes, (of_finish gives gave held :)⟩) (few claim message), fun _ => trivial⟩

end

end QuodSchemesTests.Support.FormsRules
