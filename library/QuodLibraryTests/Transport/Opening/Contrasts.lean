module

public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibraryTests.Transport.Opening.Applications
public import QuodLibraryTests.Transport.Opening.Stated
public import QuodLibraryTests.HashTree.Datum
public import DemonstrandumTests.Support.KernelRfl

/-! Controls of the stage: each states that a premise fails where one part is changed. Formats that
write every value as one byte are not canonical (`loose`, `aliases`); where the formats of primitive
types read nothing, the chunk reader does not read back every occurrence of the tree, whose digests
are of such a type (`no_roundtrip`); the line cannot say a handle (`no_handle_chunk`); and the
formats of the tree and of the payload in the clear read nothing at two given byte strings
(`cannot_read_leftovers`).
`names` has no kinds by place at the function of no kind (`missing_kind`), and at the claim
`tagUnit` it hears more than no value (`one_handle`); the hearer does not perform only the kind's
query, nor the speaker only the send and `getCoin` (`only_queries`, `only_sends`); and no operation
of the interaction or of the kind is of the speaking group itself (`no_interaction`). The families
of the stage have other lengths and another second family (`wrong_arity`, `wrong_input`), the
package of checks at both uses together fails its check (`authority`), the deployment over the line
alone does not commit to the kind of the stage, as the one with the tree does (`unserved`), a ratio
over zero and an advantage have no error (`wrong_entry`), and the tree's cost at the zero budget is
positive (`positive`).

At the payload in the clear, the answer 4 at the position 0 is not valid (`wrong`, `wrong_answer`),
so the provider's check with it does not pass (`multiple`), and the check does not separate at the
validity that holds of every item (`all_answers`). The test that accepts every item does not test
validity and is not the check of the use (`yes`, `different_test`, `different_check`); the programs
that commit the vector of zeros do not commit as the prover and are not what a prover runs of the
use (`discard`, `sent`, `different_commit`, `different_code`); and at the tree's tariff the
interaction at names is bounded neither at the count 1 and the work 6 nor at the count 2 and the
work 5 (`count_short`, `work_short`). -/

@[expose] public section

/-! ## Controls for formats, schedules, services and written goals -/

namespace QuodLibraryTests.Commitment.Premises.Controls

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse unread)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.FixedRun (digestOf)
open scoped Classical

/-- Formats at the unit type that write every value as the byte 0 and read all bytes as the unit,
with nothing left. -/
def loose : Formats (fun _ => Unit) where
  write _ _ _ := ⟨#[0]⟩
  read _ _ _ := some ((), ⟨#[]⟩)

/-- `loose` is not canonical at the profile 0. -/
theorem aliases : ¬ loose.canonical 0 := by
  intro h
  have same := h Tag ⟨#[1]⟩ () ⟨#[]⟩ rfl
  have diff : (⟨#[1]⟩ : ByteArray) ≠ loose.write 0 Tag () ++ ⟨#[]⟩ := by decide +kernel
  exact diff same

/-- At the library whose formats of primitive types read nothing, the chunk reader at the profile 0
does not read back every occurrence of the tree written at the profile 0. -/
theorem no_roundtrip :
    ¬ ∀ l (v : El unread.interpretation.carrier (Tree.g.occurrence (v := jointAt 3) l)),
      chunkReader unread.interpretation 0 _ (writeValue unread.interpretation.formats 0 _ v) =
        some v := by
  intro exact
  have wrong := exact served ((4 : Nat), fun _ => digestOf 0, ())
  cases wrong

/-- A handle of `Tag` is not sayable. -/
theorem no_handle_chunk : ¬ Sayable J (.handle Tag [] []) := by
  intro said
  have sends := (said ⟨⟨0⟩⟩).1
  cases sends

/-- At the label served, the format of the tree reads nothing at the bytes `[4, 1, 35, 0]`, nor the
format of the payload in the clear at `[5, 0]`. -/
theorem cannot_read_leftovers : Tree.format.read served [4,1,35,0] = none ∧
    Clear.format.read served [5,0] = none := by constructor <;> kernel_rfl

/-- The claim of the stage: the empty tuple. -/
def tagUnit : El J.carrier claim := ()

/-- `names` has no kinds by place at the function that gives no kind. -/
theorem missing_kind : ¬names.KindsByPlace (fun _ _ => none) := by
  intro wrong
  have here := wrong tagUnit
  rw [hearing, Hearing.KindsByPlace] at here
  obtain ⟨_,h,_⟩ := here
  cases h

/-- At `tagUnit`, the hearing of `names` does not hear at most no value. -/
theorem one_handle : ¬(names.hearing tagUnit).heardAtMost 0 := by
  rw [hearing]
  exact id

/-- The hearer `hear` does not perform only the query of `Tag`. -/
theorem only_queries : ¬ Effects.Only [.ofKind Tag .query] hear := by
  intro h
  have impossible : (.ofKind Tag .receive : OperationKey) ∈ [.ofKind Tag .query] := h.1
  revert impossible
  decide +kernel

/-- The speaker `say` does not perform only `Core.send` and `Core.getCoin`. -/
theorem only_sends : ¬ Effects.Only [Core.send.key, Core.getCoin.key] say := by
  intro h
  have impossible : (.ofKind Tag .send : OperationKey) ∈ [Core.send.key, Core.getCoin.key] := h.1
  revert impossible
  decide +kernel

/-- None of the send, the receive, and the query, the send and the receive of `Tag` is an operation
of the speaking group itself. -/
theorem no_interaction : [Core.send.key, Core.receive.key, .ofKind Tag .query,
    .ofKind Tag .send, .ofKind Tag .receive].map Apart = List.replicate 5 false := by
  decide +kernel

/-- The verifier's families are not five and the sender's are not three. -/
theorem wrong_arity : ¬ verifierFamilies.length = 5 ∧ ¬ senderFamilies.length = 3 := by
  decide +kernel

/-- The first two families of the sender are not two families of the claim. -/
theorem wrong_input : senderFamilies.take 2 ≠ [unitTy, unitTy] := by
  intro eq
  have bad := congrArg (fun fs => fs.map (fun f => f [])) eq
  cases bad

/-- The package of checks at the uses of `Run` and of `Run.clear` together fails its check. -/
theorem authority : (checkingPackage (jointAt 3) (Run.uses ++ Run.clear)).check ≠ .ok () := by
  intro ok
  cases ok

/-- The deployment over the line with the tree commits to the kind of the stage, and the one over
the line alone does not. -/
theorem unserved : [QuodLibrary.Transport.committedDeployment (jointAt 3) Run.committed [7] 0 1 1
      fun _ => none, QuodLibrary.Transport.lineDeployment [7] 0 1 1 fun _ => none].map
        Finite.usingTree.kindsProvided = [true, false] := by decide +kernel

/-- At every budget, the error of the ratio of 1 over 0 and the error of the advantage 0 evaluate to
none. -/
theorem wrong_entry (b : Budget) :
    errorAt [] b [] (.ratio (.literal 1) (.literal 0)) = none ∧
    errorAt [] b [] (.advantage 0) = none := by
  constructor <;> rfl

/-- The tree's cost at the zero budget is positive. -/
theorem positive : 0 < Finite.cost (fun _ => 0) := by
  unfold Finite.cost
  norm_num

end QuodLibraryTests.Commitment.Premises.Controls

/-! ## Premises distinguish a wrong answer, a wrong prover and an undercharge -/

namespace QuodLibraryTests.Commitment.Premises.Controls

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open Refused (clearPrograms)
open scoped Classical

/-- The item at the label served of the vector `known`, the position 0 and the answer 4. -/
def wrong : Clear.Item := ⟨served, known, address 0, (4 : Nat), ()⟩

/-- `wrong` is not valid: the entry of `known` at the position 0 is 5. -/
theorem wrong_answer : ¬Clear.valid wrong := by
  change ¬(5 : Nat) = 4
  decide

/-- The provider's check at the valid item with the answer 5 and at `wrong`, under `Clear.answers`,
does not pass. -/
theorem multiple : (simulateQ Clear.answers
    (Clear.provider.check [⟨served,known,address 0,(5 : Nat),()⟩, wrong])).run ≠ .pass := by
  intro accepted
  exact wrong_answer ((Clear.separate _).mp accepted wrong (by simp))

/-- The test that accepts every item. -/
def yes (_ : Clear.Item) : Process J Bool := pure true

/-- `yes` does not test `Clear.valid` at the fixed functions. -/
theorem different_test : ¬Tests J Clear.g yes Clear.fixed Clear.valid := by
  intro ok
  have failed := ok wrong
  rw [decide_eq_false wrong_answer] at failed
  cases failed

/-- `yes` is not the check of the use `clear` at its setup. -/
theorem different_check : ¬ ∀ entry ∈ withSetups J (uses := Run.clear) Clear.setups,
    CheckShare J Clear.g yes entry.1 entry.2 := by
  intro ok
  have bad := ok _ (List.mem_singleton_self _) wrong rfl
  rw [Clear.shares _ (List.mem_singleton_self _) wrong rfl] at bad
  cases bad

/-- The provider's check does not separate at `Clear.answers` and the validity that holds of every
item. -/
theorem all_answers : ¬Opening.Separate Clear.provider Clear.answers (fun _ => True) := by
  intro ok
  exact multiple ((ok _).mpr fun _ _ => trivial)

/-- The programs that commit the vector of zeros, and present as the programs of the payload in the
clear. -/
def discard : Programs J Clear.g Clear.keeps where
  commit l y := pure (by obtain rfl := sent_label y; exact ((fun _ : Fin 3 => (0 : Nat)), ()))
  present := clearPrograms.present

/-- The vector `known` as sent at the label served. -/
def sent : Clear.Sent served := ⟨known, by decide +kernel⟩

/-- `discard` does not commit as the prover of the payload in the clear. -/
theorem different_commit :
    ¬Commits J Clear.g discard Clear.prover Clear.keptAs Clear.fixed Clear.answers := by
  intro ok
  have bad := ok.commit served sent
  have eq := congrArg (fun v => v.map fun x => (show Vector from x.1) 0) bad
  cases eq

/-- `discard` is not what a prover runs of the use `clear` at its setup. -/
theorem different_code : ¬ ∀ entry ∈ withSetups J (uses := Run.clear) Clear.setups,
    CommitShare J Clear.g discard ⟨entry.1, Run.clearRuns entry.1⟩ entry.2 := by
  intro ok
  have bad := (ok _ (List.mem_singleton_self _)).commit served sent rfl
  rw [(Clear.commitShares _ (List.mem_singleton_self _)).commit served sent rfl] at bad
  cases bad

/-- The interaction at names is not bounded at `Tree.tariff`, the count 1 and the work 6. -/
theorem count_short : ¬Opening.Bounded names Tree.tariff 1 6 := by
  intro ok
  have both := ok tagUnit Tree.transcript
  have late := both.2.2 (4 : Nat)
  exact Nat.lt_irrefl 0 late.1

/-- The interaction at names is not bounded at `Tree.tariff`, the count 2 and the work 5. -/
theorem work_short : ¬Opening.Bounded names Tree.tariff 2 5 := by
  intro ok
  have both := ok tagUnit Tree.transcript
  have late := both.2.2 (4 : Nat)
  have under : (3 : Nat) ≤ 2 := late.2.1
  omega

end QuodLibraryTests.Commitment.Premises.Controls

end
