module

import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Source.Round.Spoken
import DemonstrandumTests.Support.KernelRfl
import Quod.Bytes.Frame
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
position would have to carry an error of `(n - 1) / n`. With one error for the row it is proved
here, at every bound and every positive number of positions.

- **In the class, by the kernel**, and plain: it commits to nothing.
- **Read off**: the wire is one row, and it is one block.
- **What the check means** (`accepts_meaning`), at every number of positions and every bound, by the
  rule of a loop over a list. So what the decision gives is known at every row (`sampling_gives`).
- **The author's part of the verifiers**: the conditions (`samplingPoints`) and the one error of the
  row (`samplingErrors`). An accepted run ends where the last condition holds, by the meaning of the
  check. What is left (`SamplingOwes`) is one bound on a probability over the whole row, which the
  kernel spells out (`sampling_owes_iff`). The rounds draw their positions apart, so it is the
  power of the bound of one (`sampling_owes`, by
  `Demonstrandum.Source.Round.prEvent_drawRow_le`). It holds at no row of no position, where no
  challenge is drawn, so the number of positions is positive there.
- **From the author's part to the code** (`samplingSound`): the export of the description, with
  the error of the row and no premise. The code of the description is its round by the theorem for
  the class (`Demonstrandum.Source.Round.Code.of_round`).
- **The prover of the round** (`sampling_prover`), at every number of positions and every bound, by
  the theorem for its class (`Demonstrandum.Source.Round.Prover.of_round`). Its author says that the
  round completes at a true claim (`sampling_completes`), and the run of the speaking role passes
  the round there (`sampling_passes`). At a false claim with a position neither holds: the round
  does not complete (`sampling_incomplete`), and at the bound one, where every position is zero, the
  run does not pass (`sampling_fails`).
- **Over the line**, of the programs that the compiler gives: the prover's is accepted at a true
  claim (`sampling_accepts`), and the verifier's two have the record of soundness with the error of
  the row (`sampling_programsSound`).
- **That these are the compiler's is asked.** With code that accepts everything in the place of the
  decision, or code that draws nothing in that of the hearer, the two programs are not inside the
  interaction of the export (`accepting_outside`, `silent_outside`), and the second is not in step
  with the round (`silent_apart`).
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

/-- It commits to nothing: its row of challenges is a plain step. -/
theorem sampling_isPlain : Round.isPlain samplingLinked = true := by decide +kernel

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

/-! ## What the check means -/

variable {I : Interpretation vocabulary} {At : OracleLabel → Type}

/-- A row of the sampling: a position in each round. -/
abbrev Row (I : Interpretation vocabulary) (positions top : Nat) : Type :=
  (round : Fin ((Round.scaleOf samplingLinked [positions, top]).size count)) →
    ElAll I.carrier (Round.rowTypes (Round.scaleOf samplingLinked [positions, top]) count
      [.given position] round)

/-- The type of the positions of a run, below the second natural and one. -/
abbrev positionType (positions top : Nat) : GroundTy :=
  .bounded ((Round.scaleOf samplingLinked [positions, top]).size bound)

/-- A position of a run is below a positive bound, -/
theorem bound_pos (positions top : Nat) :
    0 < (Round.scaleOf samplingLinked [positions, top]).size bound :=
  (Nat.add_pos_left Nat.one_pos top).trans_eq (Size.value_eq [positions, top] bound)

/-- and where the first natural is positive there is a round. -/
theorem count_pos (positions top : Nat) :
    0 < (Round.scaleOf samplingLinked [positions + 1, top]).size count :=
  (Nat.succ_pos positions).trans_eq (Size.value_eq [positions + 1, top] count)

/-- A round of the check keeps whether the positions so far are all positive. -/
def keeps {limit : Nat} (kept : Bool) (item : El I.carrier (.tuple [.bounded limit])) : Bool :=
  kept && decide (0 < item.1.val)

theorem foldl_keeps {limit : Nat} (kept : Bool)
    (items : List (El I.carrier (.tuple [.bounded limit]))) :
    items.foldl keeps kept = true ↔ kept = true ∧ ∀ item ∈ items, item.1.val ≠ 0 := by
  induction items generalizing kept with
  | nil => simp
  | cons item rest ih => simp [ih, keeps, and_assoc, Nat.pos_iff_ne_zero]

/-- The rounds of the check perform nothing: the last of what they keep is the fold of what a round
keeps. -/
theorem rounds_keep {limit : Nat} : (items : List (El I.carrier (.tuple [.bounded limit]))) →
    (start : Nat) → (kept : Bool) → ∃ nothing : List Unit,
      roundsOver (m := Process I) (fun _ item kept => pure (keeps kept item, ())) start items kept =
        pure (items.foldl keeps kept, nothing)
  | [], _, _ => ⟨[], rfl⟩
  | item :: rest, start, kept => by
    obtain ⟨nothing, known⟩ := rounds_keep rest (start + 1) (keeps kept item)
    exact ⟨() :: nothing, by simp only [roundsOver, pure_bind, known, map_pure, List.foldl_cons]⟩

/-- **What the check means**, at every number of positions and every bound: whether the claim is
true or no position of the row is zero. -/
theorem accepts_meaning (positions top : Nat) (claim : Bool) (row : Row I positions top) :
    ∃ passed : Bool, meaning I (.mk accepts 0 [] [] [] []) [positions, top]
        [encode I.carrier (Round.rowType _ (Round.rowTypes _ count [.given position])) row,
          .bool claim] = pure (.bool passed) ∧
      (passed = true ↔ claim = true ∨ ∀ round, (row round).1.val ≠ 0) := by
  let places : El I.carrier (.sequence _ fun _ => .tuple [positionType positions top]) := row
  let items := List.ofFn (itemAt places)
  have fold : items.foldl keeps true = true ↔ ∀ round, (row round).1.val ≠ 0 := by
    rw [foldl_keeps, List.forall_mem_ofFn_iff]
    exact and_iff_right rfl
  refine ⟨claim || items.foldl keeps true, ?_, by rw [Bool.or_eq_true, fold]⟩
  have limited (indices : List Nat) : sized [positions, top] indices bound =
      .ok ((Round.scaleOf samplingLinked [positions, top]).size bound) := by
    simp only [sized_eq, bound, Round.Scale.size, Size.eval_add, Size.eval_parameter,
      Size.eval_literal]
    rfl
  rw [meaning_mk]
  refine Eq.trans (b := evalBody I ⟨[], [], []⟩ [positions, top] accepts.body []
    [.bool claim, encode I.carrier _ places])
    rfl ?_
  refine (Code.adequate_body I ⟨[], [], []⟩ [positions, top]
    (values := [.bool claim, encode I.carrier _ places])
    (right := acceptsCode (encode I.carrier _ places) (.bool claim)) ?_ []).trans ?_
  · repeat (first | intro _ | exact rfl | constructor)
  unfold acceptsCode
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind]
  refine (Code.run_loop_over ⟨[], [], []⟩ [positions, top]
    (itemType := .tuple [positionType positions top]) Val.bool (fun _ : Unit => .tuple []) _ _ _ _
    _ _ [] _ ((sized_eq _ _ _).trans rfl) places (fun _ item kept => pure (keeps kept item, ())) ?_
    true).trans ?_
  · intro index carried
    have natural := I.apply_boundedNatural _ (itemAt places index).1
    have read : projectAt (encode I.carrier (.tuple [positionType positions top])
        (itemAt places index)) 0 = .ok (.nat (itemAt places index).1.val) := rfl
    simp only [Round.run_item, Round.run_code, Code.run_compute, Code.run_ret, Expression.value,
      orEnd, List.mapM_cons, List.mapM_nil, List.map_nil, limited, Bytes.ok_bind, exceptBind_ok,
      except_pure_ok, Except.map_ok, strict_literal, pure_bind, read, natural]
    rfl
  · obtain ⟨nothing, kept⟩ := rounds_keep items 0 true
    exact (congrArg (· >>= _) kept).trans rfl

/-- **What the decision of the sampling gives**, at every number of positions and every bound: the
empty tuple where the claim is true or no position of the row is zero, and nothing elsewhere. -/
theorem sampling_gives (behind : Round.Behind I At) (positions top : Nat) (claim : Bool)
    (row : Row I positions top) :
    Round.gives behind samplingLinked [positions, top] claim (row, ()) =
      if claim = true ∨ ∀ round, (row round).1.val ≠ 0 then some () else none := by
  obtain ⟨passed, means, passes⟩ := accepts_meaning positions top claim row
  rw [← ite_congr (propext passes) (fun _ => rfl) fun _ => rfl]
  refine Round.gives_of_outcomes behind [some (.bool passed), some (.tuple [])]
    (And.intro (Round.valueOf_of_pure means) fun _ =>
      And.intro (Round.valueOf_pure _ _) trivial) ?_
  cases passed <;> rfl

/-! ## The author's part of the prover -/

/-- **The round completes at a true claim**, whatever the row. -/
theorem sampling_completes (positions top : Nat) :
    Round.Completes I samplingExport [positions, top] true ((), ()) fun _ _ => True := by
  refine .of_steps (by cbv) ?_
  intro row
  obtain ⟨passed, means, passes⟩ := accepts_meaning positions top true row
  exact And.intro (Round.valueOf_of_holds means (passes.mpr (.inl rfl)))
    (Exists.intro () (Exists.intro ((), ()) ⟨rfl, rfl, trivial⟩))

/-- **At a false claim it does not complete** where there is a position, whatever is asked of what
the prover returns: at the row of zeros the check fails. -/
theorem sampling_incomplete (positions top : Nat)
    (holds : El I.carrier (Round.outputType samplingLinked [positions + 1, top]) →
      ElAll I.carrier (Round.resultTypes samplingLinked [positions + 1, top]) → Prop) :
    ¬ Round.Completes I samplingExport [positions + 1, top] false ((), ()) holds := by
  intro completes
  let zeros : Row I (positions + 1) top := fun _ => (⟨0, bound_pos _ _⟩, ())
  obtain ⟨passed, means, passes⟩ := accepts_meaning (positions + 1) top false zeros
  have holds := (Round.valueOf_of_pure means).symm.trans (completes.owed zeros).1
  exact (passes.mp (Val.bool.inj (Option.some.inj holds))).elim Bool.false_ne_true
    fun positive => positive ⟨0, count_pos _ _⟩ rfl

/-! ## The author's part of the verifiers -/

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

/-- **What the author of the sampling owes**, at a number of positions and a bound: at every claim
the conditions along the wire, with the one error of the row. -/
def SamplingOwes (I : Interpretation vocabulary) [∀ type, SampleableType (CoinOf I type)]
    (At : OracleLabel → Type) (positions top : Nat) : Prop :=
  ∀ claim, (samplingPoints (I := I) (At := At) positions top claim).Sound
    (samplingErrors positions top)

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

/-- A uniform position below a positive bound is not zero with the error of one round. -/
theorem prEvent_position (limit top : Nat) [SampleableType (Fin limit)]
    (bounded : limit = top + 1) :
    Pr{let value ← $ᵗ (Fin limit)}[value.val ≠ 0] = (top : ENNReal) / (top + 1) := by
  classical
  subst bounded
  have others : (Finset.univ.filter fun value : Fin (top + 1) => value.val ≠ 0) =
      Finset.univ.erase 0 := by
    ext value
    rw [Finset.mem_filter_univ, Finset.mem_erase, and_iff_left (Finset.mem_univ _),
      ← Fin.val_ne_zero_iff]
  rw [SampleableType.prEvent_uniformSample, others, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- **What the author of the sampling owes holds** where there is a position, at every bound: the
positions are drawn apart, so the error of the row is the power of the error of one. -/
theorem sampling_owes (positions top : Nat) : SamplingOwes I At (positions + 1) top := by
  intro claim
  rw [sampling_owes_iff]
  refine ⟨⟨⟨0, count_pos _ _⟩, List.cons_ne_nil _ _⟩, fun coins false => ?_, fun _ => trivial⟩
  refine (prEvent_mono _ _ (fun row => ∀ round, (row round).1.val ≠ 0)
    fun row held => held.resolve_left false).trans ?_
  refine (Round.prEvent_drawRow_le _ _ coins.1 (fun round values => values.1.val ≠ 0)
    (fun _ => (top : ENNReal) / (top + 1)) fun round => ?_).trans_eq ?_
  · have limited : Size.eval [positions + 1, top] [round.val,
        (Round.scaleOf samplingLinked [positions + 1, top]).size count - round.val - 1] bound =
          top + 1 := by
      simp only [bound, Size.eval_add, Size.eval_parameter, Size.eval_literal]
      rfl
    exact ((Round.prEvent_drawAll_one (coins.1 round) fun value => value.val ≠ 0).trans
      (@prEvent_position _ top (_) limited)).le
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg _ (show Size.eval [positions + 1, top] [] count = _ from by
      rw [Size.eval_parameter]
      rfl)

/-- **The author's part of the sampling**, where there is a position. That an accepted run ends
where the last condition holds is the meaning of the check. -/
noncomputable def samplingArgument (behind : Round.Behind I At) (positions top : Nat) :
    Round.Argument behind samplingLinked [positions + 1, top] (fun claim : Bool => claim = true)
      (fun _ => True) where
  points := samplingPoints (positions + 1) top
  errors := samplingErrors (positions + 1) top
  start _ held := held
  sound := sampling_owes positions top
  finish claim := fun (row, ()) output accepted _ => by
    have given := (sampling_gives behind (positions + 1) top claim row).symm.trans accepted
    split at given
    · assumption
    · cases given

/-- The error of the block is that of the row. -/
example (behind : Round.Behind I At) (positions top : Nat) :
    (samplingArgument behind positions top).errors.at 0 =
      ((top : ENNReal) / (top + 1)) ^ (positions + 1) := rfl

/-! ## From the author's part to the code -/

variable {Message : Type} (read : Reader I Message) (answers : QueryImpl (Asks I) Id)

/-- **The export of the sampling, with the error of the row**, where there is a position. The code
of the description is its round by the theorem for the class. -/
noncomputable def samplingSound (positions top : Nat) :
    Export (samplingExport.interaction I read answers [positions + 1, top])
      (Round.reads I .bool (fun claim : Bool => claim = true))
      (Round.reads I (.tuple []) fun _ => True) :=
  (samplingArgument (.fixed answers) positions top).interaction read answers
    (.of_round samplingExport rfl sampling_isRound) rfl

/-! ## The prover of the round -/

/-- What the speaking role does: it is given the row, passes the check and computes the output. -/
example : (Round.speakingView samplingLinked).body.steps =
    [.loop count [] [] (.mk [.given position] []), .check 0 [count, .parameter 1] [0, 2],
      .shared (.compute unit (.tuple []))] := rfl

/-- It is of the class of the prover of a round, -/
theorem sampling_isSpoken : Round.isSpoken samplingLinked = true := by decide +kernel

/-- **so it is the prover of its round**, at every number of positions and every bound. -/
theorem sampling_prover (positions top : Nat) : Round.Prover I samplingExport [positions, top] :=
  .of_round samplingExport rfl sampling_isRound sampling_isSpoken

/-- **So the run of the speaking role passes the round at a true claim**, over universal values, at
every tape, at the addresses of a caller and whatever answers an operation of its own. -/
theorem sampling_passes (positions top : Nat) (addresses : List Nat)
    (counted : addresses.length = 2) (answer : QueryImpl (signature I) (OptionT ProbComp))
    (tape : Tape I) :
    Round.Passes (.values I) samplingExport [positions, top] addresses answer tape true ((), ())
      fun _ _ => True :=
  (sampling_prover positions top).passes (sampling_completes positions top) (.values I)
    (Round.Writing.values_writes sampling_isPlain) addresses counted answer tape

/-- **At a false claim it does not pass** at the bound one where there is a position, whatever the
tape: every position is zero, so the decision gives nothing at every row. -/
theorem sampling_fails (positions : Nat) (tape : Tape I)
    (holds : El I.carrier (Round.outputType samplingLinked [positions + 1, 0]) →
      ElAll I.carrier (Round.resultTypes samplingLinked [positions + 1, 0]) → Prop) :
    ¬ Round.Passes (.values I) samplingExport [positions + 1, 0] [0, 1]
      (fixedly ⟨fun _ => none⟩) tape false ((), ()) holds := by
  intro passes
  obtain ⟨mine, path, ⟨row, ⟨⟩⟩, -, -, output, results, -, gave, -⟩ :=
    FailsAtMost.chosen passes.values fun _ type =>
      Classical.choice (SampleableType.nonempty (CoinOf I type))
  have none_given := (sampling_gives (.names (Round.nothingKnown I)) (positions + 1) 0 false
    row).symm.trans gave
  split at none_given
  · rename_i passed
    exact passed.elim Bool.false_ne_true fun positive => positive ⟨0, count_pos _ _⟩
      (Nat.lt_one_iff.mp ((row ⟨0, count_pos _ _⟩).1.isLt.trans_eq
        (Size.value_eq [positions + 1, 0] bound).symm))
  · cases none_given

/-! ## Over the line -/

/-- The programs that the compiler gives of the public verifier, -/
def hearing : Resolved := (samplingLinked.hearer? vocabulary).get (by decide +kernel)
def decision : Resolved :=
  (samplingLinked.roleProgram? vocabulary .decide).get (by decide +kernel)

/-- and of the speaking role. -/
def speaker : Resolved := (samplingLinked.roleProgram? vocabulary
  (.live (Round.speakers samplingLinked))).get (by decide +kernel)

/-- **The generated prover is accepted at a true claim**, at every number of positions, every bound
and every tape: the hearing of the generated verifier is passed, and the generated decision accepts
the transcript. -/
theorem sampling_accepts (positions top : Nat)
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (tape : Tape I) :
    FailsAtMost answer uniformly
      ((valueInteraction I hearing decision [positions, top] .bool).hearing true)
      (simulateQ (classify I) (resolved I tape
        (meaning I speaker [positions, top, 0, 1] [.bool true, .tuple []])))
      (fun transcript _ => (valueInteraction I hearing decision [positions, top] .bool).accepts
        true transcript ()) 0 :=
  (sampling_prover positions top).accepts rfl sampling_isPlain (Option.some_get _).symm
    (Option.some_get _).symm (Option.some_get _).symm (sampling_completes positions top) answer tape

/-- **The generated verifier is sound with the error of the row**, where there is a position. -/
noncomputable def sampling_programsSound (positions top : Nat) :
    RoundByRound (valueInteraction I hearing decision [positions + 1, top] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _)
      (fun _ path => (samplingErrors (positions + 1) top).at (Path.messages path).length) :=
  Round.Argument.programsSound (exported := samplingExport) answers (Option.some_get _).symm
    (Option.some_get _).symm rfl (samplingArgument (.fixed answers) positions top)
    (.of_plain samplingExport rfl sampling_isPlain)

/-! ## Other code in the place of the programs

`Exported.programs_inside` and `Round.Code.hearer_inStep` speak of the programs that the compiler
gives. With other code in the place of one of them neither holds, at one position below one. -/

section Others

omit [∀ type, SampleableType (CoinOf I type)]

/-- The interaction of the export at a claim, where any output accepts. -/
abbrev outer (answers : QueryImpl (Asks I) Id) (positions top : Nat) :=
  (samplingExport.interaction I (decode I.carrier) answers [positions, top]).acceptance.comap
    (encode I.carrier .bool)

/-- What the round of the description hears at a claim. -/
abbrev round (I : Interpretation vocabulary) (positions top : Nat) (claim : Bool) :=
  Round.hears (Round.Reading.names (decode I.carrier)) Round.byName
    (benchOf I samplingLinked [positions, top]) (Round.scaleOf samplingLinked [positions, top])
    (Round.publicView samplingLinked).body.steps [] [encode I.carrier .bool claim]

-- The two theorems, at every number of positions and every bound.
example (positions top : Nat) :
    (valueInteraction I hearing decision [positions, top] .bool).Inside
      (outer answers positions top) :=
  Exported.programs_inside (exported := samplingExport) answers (Option.some_get _).symm
    (Option.some_get _).symm .bool

example (positions top : Nat) (claim : Bool) :
    Hearing.InStep (fun transcript values =>
        transcript = Val.tuple (Round.fields Round.byName _ [] values))
      (hearingOfBy I (decode I.carrier)
        (meaning I hearing [positions, top] [encode I.carrier .bool claim]))
      (round I positions top claim) :=
  (Round.Code.of_plain samplingExport rfl sampling_isPlain).hearer_inStep
    (Option.some_get _).symm (decode I.carrier) _

/-- Code of the claim and the transcript that accepts whatever they are. -/
def acceptsAll : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, .tuple [sampled]], unit, ⟨[], []⟩⟩
  body := .mk [.compute unit (.tuple [])] 0

/-- Code of the claim that draws nothing. -/
def drawsNothing : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool], unit, ⟨[], []⟩⟩
  body := .mk [.compute unit (.tuple [])] 0

/-- The two in hand. -/
def accepting : Resolved := .mk acceptsAll 0 [] [] [] []
def silent : Resolved := .mk drawsNothing 0 [] [] [] []

/-- The path of one position, which is zero, -/
def drawn : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) :=
  [.coin ⟨.bounded 1, by decide +kernel⟩ (⟨0, Nat.one_pos⟩ : Fin 1)]

/-- and the transcript at its end. -/
def zeros : Val I.carrier := .tuple [.sequence #[.tuple [.nat 0]]]

/-- The export hears that path to its end. -/
theorem outer_hears (claim : Bool) :
    ((outer (I := I) answers 1 0).hearing claim).advance drawn = some (.done zeros) := by
  kernel_rfl

/-- **Control of the premise on the decision** (`Exported.programs_inside`). The code in its place
accepts the false claim where the one position is zero, and the export accepts nothing there. -/
theorem accepting_outside : ¬ (valueInteraction I hearing accepting [1, 0] .bool).Inside
    (outer answers 1 0) := by
  intro inside
  have ends : ((valueInteraction I hearing accepting [1, 0] .bool).hearing false).advance drawn =
      some (.done zeros) := by kernel_rfl
  have refuses : answeredBy I answers
      (linkedDecision I samplingLinked [1, 0] (.bool false) zeros) = none := by kernel_rfl
  obtain ⟨later, found, carries⟩ := (inside false).swap.endAt drawn ends
  obtain rfl := Hearing.done.inj (Option.some.inj (found.symm.trans (outer_hears answers false)))
  obtain ⟨output, taken⟩ := carries () ⟨.tuple [], by kernel_rfl⟩
  exact Option.some_ne_none _ (taken.symm.trans refuses)

/-- **Control of the premise on the hearer** (`Exported.programs_inside`). The code in its place is
done at once, and the export draws a position first. -/
theorem silent_outside : ¬ (valueInteraction I silent decision [1, 0] .bool).Inside
    (outer answers 1 0) := by
  intro inside
  obtain ⟨_, reached, -⟩ := (inside true).endAt drawn (outer_hears answers true)
  rw [show (valueInteraction I silent decision [1, 0] .bool).hearing true = .done (.tuple []) from
    rfl] at reached
  cases reached

/-- **Control of the premise on the hearer** (`Round.Code.hearer_inStep`). That code is not in step
with the round either, at any claim. -/
theorem silent_apart (claim : Bool) : ¬ Hearing.InStep (fun transcript values =>
      transcript = Val.tuple (Round.fields Round.byName _ [] values))
    (hearingOfBy I (decode I.carrier) (meaning I silent [1, 0] [encode I.carrier .bool claim]))
    (round I 1 0 claim) := by
  intro stepped
  obtain ⟨next, draws⟩ : ∃ next, round I 1 0 claim =
    .coin ⟨.bounded 1, by decide +kernel⟩ next := ⟨_, rfl⟩
  rw [draws, show hearingOfBy I (decode I.carrier) (meaning I silent [1, 0]
    [encode I.carrier .bool claim]) = .done (.tuple []) from rfl] at stepped
  cases stepped

end Others

end DemonstrandumTests.Source.Round.Sampling
