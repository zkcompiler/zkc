module

import Demonstrandum.Source.Round.Steps
import Demonstrandum.Source.Round.Callable
import Demonstrandum.Source.Round.Means
import Quod.Datum.Binders
import Quod.Description.Linked
import Quod.Description.Check

/-!
# One error for a row of challenges

A description with one row of challenges (`sampling`). Its claim is a Boolean. The verifier draws
a number of positions below a bound, and the told check accepts where the claim is true or no
position is zero. The number of positions is a natural of the description, and the bound is
another natural and one, so both are symbols here.

A false claim is accepted where no position is zero: with the bound `n` and `t` positions that is
`((n - 1) / n) ^ t`. With an error for each challenge that bound is out of reach, for some one
position would have to carry an error of `(n - 1) / n`. With one error for the row the author's
part states it.

- **In the class, by the kernel**, and not plain: it has a row.
- **Read off**: the wire is one row, and it is one block.
- **The author's part, stated**: the conditions (`samplingPoints`), the one error of the row
  (`samplingErrors`), and what the author owes of them (`SamplingOwes`). What is owed of the
  block is one bound on a probability over the whole row, which the kernel spells out
  (`sampling_owes_iff`). It holds at no row of no position, where no challenge is drawn, so the
  number of positions is positive there.
- **From the author's part to the code** (`samplingSound`): the export of the description, with
  the author's error. The code of the description is its round by the theorem for the class
  (`Demonstrandum.Source.Round.Code.of_cases`). Of its two cases the sampling owes one: it commits
  to no message (`sampling_commits`), and what its row of challenges owes is a premise, as the
  author's part is. No module proves it of a description with a row.
-/

namespace DemonstrandumTests.Source.Round.Sampling

open Demonstrandum Demonstrandum.Source Quod.Datum Quod.Datum.Binders OracleSpec OracleComp

/-! ## The description -/

/-- The vocabulary: the language's own types and functions. -/
def vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The first natural: the number of positions. -/
abbrev count : Size := .parameter 0

/-- The bound of a position: the second natural and one. The check admits a coin type at a bound
that is positive as it is written, and a natural alone is not. -/
abbrev bound : Size := (Size.parameter 1).add (.literal 1)

/-- A position below the bound. -/
def position : Ty := .bounded bound

/-- What the row leaves in the transcript: a position each round. -/
def sampled : Ty := .sequence (.tuple [position]) count

/-- The told check: whether the claim is true or no position is zero. From true, each round keeps
whether the positions so far are all positive. -/
def acceptsCode {V : Type} (places claim : V) : Code V :=
  .compute .bool (.boolean true) fun yes =>
  .loop (.tuple [.bool, .sequence unit count]) count .bool yes [places] unit
    (fun passed => .item fun item => .code (
      .compute position (.project item 0) fun place =>
      .compute .nat (.function Core.boundedNatural.key ⟨[bound], []⟩ [place]) fun number =>
      .compute .nat (.natural (.literal 0)) fun zero =>
      .compute .bool (.function Core.natLt.key ⟨[], []⟩ [zero, number]) fun positive =>
      .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [passed, positive]) fun kept =>
      .compute unit (.tuple []) fun nothing =>
      .compute (.tuple [.bool, unit]) (.tuple [kept, nothing]) .ret)) fun done =>
  .compute .bool (.project done 0) fun none =>
  .compute .bool (.function Core.boolOr.key ⟨[], []⟩ [claim, none]) .ret

/-- The told check, at the two naturals: of the positions and the claim. -/
def accepts : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [sampled, .bool], .bool, ⟨[], []⟩⟩
  body := (acceptsCode (V := Nat) 0 1).body 2

/-- The prover, which says nothing. -/
def prover : Role := ⟨false, unit, unit, ⟨[], []⟩, [], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- **The description**: the verifier draws the positions in one row, and the check is told. -/
def sampling : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [accepts.signature]
  packages := []
  protocols := []
  signature := { naturals := 2, roles := [prover, verifier], claim := .bool, output := unit,
                 transcript := .tuple [sampled], decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop count [] [] (.mk [.coin 1 position] []),
    .tell 0 [count, .parameter 1] [0, 3],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The description linked with its check. -/
def samplingLinked : ResolvedDescription :=
  .mk sampling 0 [] [] [(.mk accepts 0 [] [] [] [], [])] [] []

/-- It is typed, and its public verifier only hears and draws. -/
def samplingExport : Exported vocabulary := ⟨samplingLinked, by decide +kernel⟩

/-! ## In the class, and what is read off -/

theorem sampling_isRound : Round.isRound samplingLinked = true := by decide +kernel

/-- It is no plain round: it has a row. -/
example : Round.isPlain samplingLinked = false := by decide +kernel

/-- What everyone sees: the row, the told check and the computation of the output. -/
example : (Round.publicView samplingLinked).body.steps =
    [.loop count [] [] (.mk [.given position] []), .check 0 [count, .parameter 1] [0, 1],
      .shared (.compute unit (.tuple []))] := rfl

/-- The wire is one row of challenges, at the sizes of the run. -/
example (positions top : Nat) : Round.wire samplingLinked [positions, top] =
    [.row ((Round.scaleOf samplingLinked [positions, top]).size count)
      (Round.rowTypes (Round.scaleOf samplingLinked [positions, top]) count [.given position])] :=
  rfl

/-- The row has as many rounds as the first natural, -/
example (positions top : Nat) :
    (Round.scaleOf samplingLinked [positions, top]).size count = positions :=
  (Size.value_eq [positions, top] count).symm

/-- and each of its challenges is a position below the second. -/
example (positions top : Nat)
    (round : Fin ((Round.scaleOf samplingLinked [positions, top]).size count)) :
    Round.rowTypes (Round.scaleOf samplingLinked [positions, top]) count [.given position] round =
      [.bounded ((Round.scaleOf samplingLinked [positions, top]).size bound)] := rfl

/-- The row is one block of challenges. -/
example (positions top : Nat) :
    Round.blocks false (Round.wire samplingLinked [positions, top]) = 1 := rfl

/-! ## The author's part, stated -/

variable {I : Interpretation vocabulary} {At : OracleLabel → Type}

/-- The conditions of the sampling at a claim: the claim is true, and after the row the claim is
true or no position is zero. -/
def samplingPoints (positions top : Nat) (claim : Bool) :
    Round.Points I At false (Round.wire samplingLinked [positions, top]) :=
  (claim = true, fun row => claim = true ∨ ∀ round, (row round).1.val ≠ 0)

/-- **The one error of the row**: that no position of the row is zero, at positions below the
second natural and one. -/
noncomputable def samplingErrors (positions top : Nat) :
    Round.Errors false (Round.wire samplingLinked [positions, top]) :=
  (((top : ENNReal) / (top + 1)) ^ positions, ())

variable [∀ type, SampleableType (CoinOf I type)]

/-- **What the author of the sampling owes**, at a number of positions and a bound: the
conditions along the wire with the one error of the row, and that an accepted run ends where the
last condition holds. -/
structure SamplingOwes (behind : Round.Behind I At) (positions top : Nat) : Prop where
  sound : ∀ claim, (samplingPoints (I := I) (At := At) positions top claim).Sound
    (samplingErrors positions top)
  finish : ∀ claim values output,
    Round.gives behind samplingLinked [positions, top] claim values = some output →
      (samplingPoints positions top claim).last values

/-- **What is owed of the row is one bound, over the whole row**: the row draws a challenge, and
at a false claim no position of a uniform row is zero with at most the error of the row. -/
theorem sampling_owes_iff (positions top : Nat) (claim : Bool) :
    (samplingPoints (I := I) (At := At) positions top claim).Sound
        (samplingErrors positions top) ↔
      (∃ round, Round.rowTypes (Round.scaleOf samplingLinked [positions, top]) count
          [.given position] round ≠ []) ∧
        (∀ coins : Round.Drawable vocabulary (Round.wire samplingLinked [positions, top]),
          ¬ claim = true →
          Pr{let row ← Round.drawRow I _ _ coins.1}[claim = true ∨ ∀ round, (row round).1.val ≠ 0]
            ≤ ((top : ENNReal) / (top + 1)) ^ positions) ∧
        ∀ _ : (round : Fin ((Round.scaleOf samplingLinked [positions, top]).size count)) →
          ElAll I.carrier (Round.rowTypes (Round.scaleOf samplingLinked [positions, top]) count
            [.given position] round), True := by
  refine and_congr Iff.rfl (and_congr (forall_congr' fun coins => imp_congr_right fun _ => ?_)
    Iff.rfl)
  rw [show Round.Points.after coins (samplingPoints (I := I) (At := At) positions top claim).2 =
    (Round.drawRow I _ _ coins.1 >>= fun row =>
      pure (claim = true ∨ ∀ round, (row round).1.val ≠ 0)) from rfl, Round.prEvent_after_last]
  exact Iff.rfl

/-- A row of no position draws no challenge, so nothing is owed truly of it. -/
example (top : Nat) (claim : Bool) :
    ¬ (samplingPoints (I := I) (At := At) 0 top claim).Sound (samplingErrors 0 top) := by
  rw [sampling_owes_iff]
  rintro ⟨⟨round, -⟩, -⟩
  exact Nat.not_lt_zero _ (round.isLt.trans_eq (Size.value_eq [0, top] count).symm)

/-- **The author's part of the sampling**, from what its author owes. -/
noncomputable def samplingArgument (behind : Round.Behind I At) (positions top : Nat)
    (owes : SamplingOwes behind positions top) :
    Round.Argument behind samplingLinked [positions, top] (fun claim : Bool => claim = true)
      (fun _ => True) where
  points := samplingPoints positions top
  errors := samplingErrors positions top
  start _ held := held
  sound := owes.sound
  finish claim values output given _ := owes.finish claim values output given

/-- The error of the block is that of the row. -/
example (behind : Round.Behind I At) (positions top : Nat)
    (owes : SamplingOwes behind positions top) :
    (samplingArgument behind positions top owes).errors.at 0 =
      ((top : ENNReal) / (top + 1)) ^ positions := rfl

/-! ## From the author's part to the code -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **The sampling commits to no message**, so the case of a committed message asks nothing of
it. -/
theorem sampling_commits (positions top : Nat) :
    Round.CommittedStands I samplingLinked [positions, top] :=
  Round.committedStands_of_each fun _ member => by
    rw [show Round.commitments (Round.publicView samplingLinked).body.steps = [] from rfl] at member
    cases member

variable {Message : Type} (read : Reader I Message) (answers : QueryImpl (Asks I) Id)

/-- **The export of the sampling, with the error of the row**, from what its author owes. The code
of the description is its round by the theorem for the class, where its row of challenges is as
the case of a row says, which is a premise. -/
noncomputable def samplingSound (positions top : Nat)
    (owes : SamplingOwes (I := I) (.fixed answers) positions top)
    (follows : Round.RowFollows I samplingLinked [positions, top]) :
    Export (samplingExport.interaction I read answers [positions, top])
      (Round.reads I .bool (fun claim : Bool => claim = true))
      (Round.reads I (.tuple []) fun _ => True) :=
  (samplingArgument (.fixed answers) positions top owes).interaction read answers
    (.of_cases samplingExport rfl sampling_isRound (sampling_commits positions top) follows) rfl

end DemonstrandumTests.Source.Round.Sampling
