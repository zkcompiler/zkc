module

public import Demonstrandum.Source.Law.Inside.Plain
public import Demonstrandum.Source.Law.Sound
import Demonstrandum.Source.Follows.Fixed

/-!
# What a caller takes of a description proved by the rules at its nodes

Its evidence, with a relation of its output, and that it starts at no coin. They stand beside
`Callee`, which `Whole.callee_quiet` gives.

`Whole.Sound.plainTo`: the evidence of a whole from a claim with a relation of the output, read at
the position that the body yields.
`Exported.detailedAt_atCoin`: the interaction that a caller reads the description by is at a coin
where it starts exactly where the whole is.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Message : Type}

/-- Two hearings in step are at a coin together. -/
theorem atCoin_of_inStep {CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
    {related : Transcript → Later → Prop} {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} (inStep : Hearing.InStep related hearing other) :
    hearing.atCoin = other.atCoin := by
  cases inStep <;> rfl

/-- **The interaction that a caller reads a description by starts as its whole does.** -/
theorem Exported.detailedAt_atCoin (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (exported : Exported vocabulary) (sizes : List Nat) {whole : Whole I Message Unit}
    {roles position : Nat}
    (inside : (exported.interaction I read answers sizes).Inside
      (Whole.plain whole roles position)) (claim : Val I.carrier) :
    ((exported.detailedAt I read (fixedAnswers Message answers) sizes).hearing
        (claim, ())).atCoin =
      (whole ((claim :: List.replicate roles (.tuple [])).reverse, ())).atCoin :=
  ((atCoin_of_inStep (Exported.detailed_agree_fixed read answers exported sizes claim)).symm.trans
    (atCoin_of_inStep
      ((Exported.interaction_agree_detailed read answers exported sizes).1 claim)).symm).trans
    (atCoin_of_inStep (inside claim))

variable [∀ type, SampleableType (CoinOf I type)]

/-- **The root with a relation of the output**: an export of the interaction of a whole from a
claim, where the whole is sound to the relation of the value at the position of its output. -/
noncomputable def Whole.Sound.plainTo {whole : Whole I Message Unit}
    {before : Scope I Unit → Prop} {largest : ENNReal} (roles position : Nat)
    (related : Val I.carrier → Prop)
    (sound : whole.Sound before
      (fun scope => ∃ output, scope.1[position]? = some output ∧ related output) largest) :
    Export (Whole.plain whole roles position)
      (fun claim (_ : Unit) => before ((claim :: List.replicate roles (.tuple [])).reverse, ()))
      (fun output (_ : Unit) => related output) :=
  exportOfOwes _ _ largest fun _ =>
    (sound _).narrow fun _ _ _ ⟨output, accepted, holds⟩ =>
      ⟨accepted.1, output, accepted.2, holds⟩

end

end Demonstrandum.Source.Law
