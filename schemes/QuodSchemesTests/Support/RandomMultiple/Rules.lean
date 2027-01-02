module

public import Demonstrandum.Source.Unsized.Relations
public import QuodSchemesTests.Support.RandomMultiple.Nodes
public import QuodSchemesTests.Support.RandomMultiple.Steps

/-!
# The rule of each protocol of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

It gives evidence of the protocol at the relations of an author, from evidence of what the protocol
calls.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Ring (Element I)] [OfRing I]
  (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]

/-! ## `Multiple` -/

/-- Evidence of `Multiple` at sizes, at types as an author writes them. -/
abbrev Multiple.Evidence (valid : Element I → Prop) (holds : Element I → Prop) (largest : ENNReal)
    :=
  Law.Evidence (I := I) answers Multiple.exported [] (.primitive key% "field")
      (.primitive key% "field") valid holds largest

/-- **`Multiple` from an author's part of a round**: it calls nothing. -/
noncomputable def Multiple.sound {valid : Element I → Prop} {holds : Element I → Prop}
    {largest : ENNReal}
    (argument : Round.Argument (.fixed answers) Multiple.linked []
        (Round.along (Multiple.claimType) valid) (Round.along (Multiple.outputType) holds))
    (within : Law.Within argument largest) : Multiple.Evidence answers valid holds largest :=
  .ofArgument Multiple.plain rfl (Multiple.claimType) (Multiple.outputType) argument within

/-- **`Multiple` from a count of its coins**: where the claim is not valid, whatever is said, no
more than `count` coins pass its checks and give an output claim that holds. -/
noncomputable def Multiple.sound_few {count : Nat} {valid : Element I → Prop}
    {holds : Element I → Prop}
    (few : ∀ (claim : Element I) (message : Element I), ¬ valid claim →
        {coin : Element I | Multiple.check (F := Element I) claim message = true ∧ holds
        (message * coin)}.ncard ≤ count) :
    Multiple.Evidence answers valid holds ((count : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  .ofFew Multiple.plain rfl (Multiple.claimType) (Multiple.wireType) (Multiple.outputType) rfl
    fun claim message => ⟨chance_of_count rfl (fun coin () ⟨_, gave, held⟩ =>
        have ⟨passes, gives⟩ := of_demand (Multiple.gives I _ claim (message, coin, ())) gave
        ⟨passes, (of_finish gives gave held :)⟩) (few claim message), fun _ => trivial⟩

/-! ## `Multiples` -/

/-- Evidence of `Multiples` at sizes, at types as an author writes them. -/
abbrev Multiples.Evidence (n : Nat) (valid : Element I → Prop) (holds : Unit → Prop)
    (largest : ENNReal) :=
  Law.Evidence (I := I) answers Multiples.exported [n] (.primitive key% "field") (.tuple []) valid
      holds largest

/-- What an author gives at the nodes of `Multiples`. -/
def Multiples.given (kept : (i : Nat) → Element I → Prop) : Given I Unit where
  kept path indices _ round held := match path, indices with
    | [0], [] => held.1.length = 1 → HeldAt held.1 0 (.primitive key% "field") (kept round)
    | _, _ => True
  valid path indices _ value := match path, indices with
    | [0, 0], [i, _] => Round.reads I (.primitive key% "field") (kept i) value.1 ()
    | _, _ => True
  holds path indices _ value := match path, indices with
    | [0, 0], [i, _] => Round.reads I (.primitive key% "field") (kept (i + 1)) value.1 ()
    | _, _ => True

/-- The nodes of `Multiples` at the relations of an author, from the evidence of what is called. -/
theorem Multiples.nodes_given (n : Nat) {largest : ENNReal} {kept : (i : Nat) → Element I → Prop}
    (multiple : ∀ i, i < n → Multiple.Evidence answers (kept i) (kept (i + 1)) largest)
    (loop_gives : ∀ last, is_zero (F := Element I) last = true → kept n last)
    : NodesSound (Multiples.site answers n) (Multiples.children answers) (Multiples.given kept)
        largest [] 0 Multiples.nodes []
        (fun scope => ∃ output, scope.1[0]? = some output ∧ Round.reads I (.tuple [])
        (fun _ => True) output ()) :=
  Multiples.nodes_sound answers n (author := Multiples.given kept) (largest := largest)
    (fun i below _ => (multiple i below).called)
    (fun i below _ value steps => (multiple i below).called_le value steps)
    (fun _ _ _ scope _ packet _ related => reads_of fun output same =>
        have at_output := (calledScope_output (played := [false, true]) rfl scope packet).trans
            (congrArg some same)
        of_carried related (valuesAt_more at_output rfl) rfl output rfl)
    (fun _ _ _ _ related long _ here_state =>
        have at_state := (carried_at (position := 0) (place := 0) long rfl).trans here_state
        reads_at (of_invoke related at_state))
    (fun _ _ _ related long last here_last =>
        have at_last := (carried_at (position := 0) (place := 0) long rfl).trans here_last
        have passes1 := (Multiples.step1 I _ n last (valuesAt_more at_last rfl)).mp related.1
        loop_gives last passes1)

omit [Declared v] [Ring (Element I)] [OfRing I] [∀ type, SampleableType (CoinOf I type)] in
/-- What stands before the first node of `Multiples`, of its claim. -/
theorem Multiples.start (n : Nat) {kept : (i : Nat) → Element I → Prop}
    {after : Scope I Unit → Prop} {scope : Scope I Unit} {claim : Element I}
    (related : beforeAll (Multiples.site answers n) (Multiples.given kept) [] 0 Multiples.nodes []
        after scope)
    (at_claim : scope.1[2]? = some (encode I.carrier (.primitive key% "field") claim)) :
    kept 0 claim :=
  have related := of_loop related (valuesAt_more at_claim rfl)
  related rfl claim rfl

/-- **`Multiples` from the evidence of what it calls.** -/
noncomputable def Multiples.sound (n : Nat) {largest : ENNReal}
    {kept : (i : Nat) → Element I → Prop}
    (multiple : ∀ i, i < n → Multiple.Evidence answers (kept i) (kept (i + 1)) largest)
    (loop_gives : ∀ last, is_zero (F := Element I) last = true → kept n last)
    : Multiples.Evidence answers n (kept 0) (fun _ => True) largest :=
  .ofNodes (Multiples.inside answers n) (Multiples.nodes_given answers n multiple loop_gives).1
      fun _ related => Multiples.start answers n related rfl

end

end QuodSchemesTests.Support.RandomMultipleRules
