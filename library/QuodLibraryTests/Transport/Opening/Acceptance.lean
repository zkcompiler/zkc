module

public import QuodLibraryTests.Transport.Opening.Hearing
public import QuodLibrary.Transport.Opening.Cell
public import DemonstrandumTests.Support.KernelRfl

/-! Acceptance of the stage's verifier at every proof. At a valid assembly, the line's cell of a
submission at the chunks heard is the line's random oracle at the cell of the tagged claim read
and the chunks (`cellAt`, `answers`). `ends` is the meaning of `finish` at a tagged claim and the
values of a record; where its acceptance at every two caches is that of the check of the rules at
the occurrences of the record's transcript (`EndsEqually`), it is the verdict of the rules
(`decision`), and the run of `verify`, whose meaning is that of `lineForm` (`as_lineForm`),
accepts exactly where the proof is accepted on the line `written` (`agrees`).

`ends` runs the code's check at the commitment, the position and each occurrence in turn and joins
the two results (`env`, `against`, `joined`, `first_then_second`), and its last branch is `verdict`
(`tail_checked`). Where the check is shared by a test, `ends` is the verdict of the test at both
occurrences (`both_checked`): at the payload in the clear, whether both answers match
(`clear_end`), and at the tree, whether both compare with the commitment (`tree_end`). At the
payload in the clear the acceptance of `ends` is that of the provider's check (`run_verdict`,
`passed_iff`, `clear_correct`, `clear_equal`), so the run of `verify clear` accepts exactly where
the proof is accepted on the line (`clear_accepts`) and at most as often (`clear_reads`). -/

@[expose] public section

/-! ## Acceptance on arbitrary proofs reduces to two checks -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineCell lineInstance_accepts lineInput)
open scoped Classical

/-- A cache of the line's random oracle, from byte arrays to the seeds of `drawing`. -/
abbrev LC := (ByteArray →ₒ drawing.Seed).QueryCache

/-- The line's random oracle at the cell that `written` writes of a tagged claim and the chunks
heard before. -/
noncomputable def cellAt (x : Tagged) (before : Chunks) :=
  (ByteArray →ₒ drawing.Seed).randomOracle (written.write (x,before))

variable (hs : List (HashService J)) (u : Use) {g : Grounds}
    (P : Rules (table hs).prim (ComOf J g) (SentOf J g) (QueryPosition J)
      (AnswerOf J) (EvidenceOf J g))

/-- At a valid assembly, the run of the line's cell at the root of `Run`, the line's input of a
submission and the chunks heard, at the table's state, is `cellAt` at the tagged claim read from
the submission, with the cache of the primitives as it was. -/
theorem answers (valid : (table hs).assembly.valid = true) (given : Submitted)
    (cache : (table hs).prim.QueryCache) (before : Chunks) (lc : LC) :
    (Execution.run (table hs).model.services (lineCell J install.admitted
      Run.root.data.toList (lineInput J 0 [] claim given.1 given.2.1) before)).run
        ((table hs).state lc cache) =
      (fun answer => (Except.ok answer.1, (table hs).state answer.2 cache)) <$>
        (cellAt (read given).1 before).run lc :=
  QuodLibrary.Transport.ServiceTable.line_answer (table hs) valid install.admitted
    (addressCell Run.root.data.toList (lineInput J 0 [] claim given.1 given.2.1) before)
    rfl rfl lc cache

/-- The meaning of `finish` at a use, at the claim of a tagged claim and the values of a record. -/
def ends (r : Record g) (x : Tagged) :=
  meaning J (finish u) [] [encode J.carrier claim x.2, values r]

/-- At every record, tagged claim and two caches, the acceptance of the run of `ends` at the table's
state is whether the check of `P` at the occurrences of the record's transcript passes, under the
random oracle of the primitive. -/
def EndsEqually : Prop :=
  ∀ r : Record g, ∀ (x : Tagged) (lc : LC) (cache : (table hs).prim.QueryCache),
    (accepts <$> Execution.run (table hs).model.services (ends u r x)).run'
      ((table hs).state lc cache) =
    (Report.passed <$> simulateQ (table hs).prim.randomOracle (P.check (record r).2.2)).run'
      cache

/-- Where `EndsEqually` holds, the acceptance of the run of `ends` at a record and a tagged claim is
the verdict of `P` at the tagged claim and the record's transcript. -/
theorem decision (same : EndsEqually hs u P) (r : Record g) (x : Tagged)
    (lc : LC) (cache : (table hs).prim.QueryCache) :
    (accepts <$> Execution.run (table hs).model.services (ends u r x)).run'
      ((table hs).state lc cache) =
    (P.verdict (Message := List UInt8) (CoinType := CoinTypeOf (jointAt 3)) (Coin := CoinOf J)
      (table hs).prim.randomOracle (fun _ => False) cache x [] (record r) ()).run' cache := by
  rw [same]
  simp [Rules.verdict]

/-- The meaning of `verify` at a use, at the interpretation of the table's model, is the meaning of
`lineForm`. -/
theorem as_lineForm :
    meaning (table hs).model.interpretation (verify u) =
      meaning (table hs).model.interpretation (lineForm u) := same u

/-- **The verifier accepts exactly where the wire does**: at a valid assembly, where `receive` is
checked code, its hearing is `both` mapped to values, the hearing `wire` is `both` mapped to
transcripts and `EndsEqually` holds, the acceptance of the run of `verify` at a submission and two
caches is the acceptance of the proof on the line `written` at the read of the submission. -/
theorem agrees (valid : (table hs).assembly.valid = true)
    (checked : (receive u).checked (jointAt 3) true = true)
    (wire : Tagged → H (T g))
    (hearing : ∀ x, received u x = (both g).map values)
    (compiled : ∀ x, wire x = (both g).map record)
    (same : EndsEqually hs u P)
    (given : Submitted) (lc : LC) (cache : (table hs).prim.QueryCache) :
    (accepts <$> (table hs).model.runs (verify u) [] (encodeAll J.carrier _ given)).run'
      ((table hs).state lc cache) =
    wireAccepts P wire written drawing (table hs).prim.randomOracle (read given) lc cache := by
  have run := lineInstance_accepts (table hs).model install
    (fun s => (table hs).state s cache) Run.root 0 (receive u) (finish u) []
    Core.unit (view u) Core.unit (asks u) claim rfl given
    (cellAt (read given).1) (answers hs valid given cache) (only checked _) lc
  unfold Model.runs
  rw [as_lineForm]
  refine run.trans ?_
  unfold wireAccepts
  unfold read taggedRead
  dsimp only
  cases parsed : chunkFrames.parse given.2.2.1.data.toList with
  | none => rfl
  | some said =>
    have heard := hearing (read given).1
    unfold received at heard
    dsimp only
    erw [heard, compiled, replay_map drawing.draw (cellAt (read given).1) values (both g)
      [] said]
    simp only [replay_map, StateT.run_map, StateT.run'_eq, Functor.map_map, bind_map_left]
    erw [StateT.run_map, bind_map_left]
    congr 1
    funext a
    rcases a with ⟨_ | ⟨path,r⟩,state⟩
    · rfl
    · exact decision hs u P same r (read given).1 state cache

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## The decision runs the two shared check slots, in order -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds}

/-- The code that computes the conjunction of `first` and `second`, and then rejects where it is
false and ends with `setup` where it is true. -/
def joined {Z : Type} (setup first second : Z) : Binders.Code Z :=
  .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [first,second]) fun both =>
  .branch Core.unit both (rejected Core.unit) (.ret setup) .ret

/-- The environment of the decision at a use: the meaning of the use's check, and nothing else. -/
def env (u : Use) : Environment J := ⟨[], [meaning J u.code.check], []⟩

/-- The meaning of the use's check at `stated`, the commitment, the position as a natural, and the
answer and the evidence of an occurrence. -/
def against (u : Use) (c : Root g) (p : Fin 3) (a : Said g) :=
  meaning J u.code.check [] [stated, encode J.carrier (g.com served) c, .nat p.val,
    encode J.carrier (served.answer (jointAt 3)) a.1, encode J.carrier (g.evidence served) a.2.1]

/-- `ends` at a record runs `against` at the first occurrence, then at the second, and then `joined`
at `stated` and the two results. -/
theorem first_then_second (u : Use) (r : Record g) (x : Tagged) :
    ends u r x = (do
      let a ← against u r.c r.p r.a
      let b ← against u r.c r.p r.b
      (joined stated a b).run J (env u) [] []) := by
  change evalBody J (env u) [] ((verifyCode u (V := Nat) 1).body 2) []
    [values r, encode J.carrier claim x.2] = _
  refine (Binders.Code.adequate_body J (env u) [] (left := verifyCode u 1)
    (right := verifyCode u (values r))
    (values := [values r, encode J.carrier claim x.2]) ?_ []).trans ?_
  · repeat (first | intro _ | exact rfl | constructor)
  · kernel_rfl

/-- `stated` where `yes` is true, and an exit with a rejection where it is false. -/
def verdict (yes : Bool) : Process J V := if yes then pure stated else exit .reject

/-- The branch on a boolean that rejects where it is false and ends with `stated` where it is true
runs as `verdict`. -/
theorem tail_checked (u : Use) (b : Bool) :
    (Binders.Code.branch Core.unit (.bool b) (rejected Core.unit) (.ret stated) .ret).run J
      (env u) [] [] = verdict b := by
  rw [Binders.Code.run_branch]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, rejected,
      Binders.Code.run_exit, exit_bind]
    rfl
  · rfl

/-- **The end checks both occurrences by the shared test**: where the use's kind is `Tag` and its
check is shared by `test` at `stated`, `ends` at a record runs `test` at the item of the first
occurrence, then at the item of the second, and gives the `verdict` of both. -/
theorem both_checked (u : Use) (r : Record g) (x : Tagged)
    (test : Occurrence J g → Process J Bool)
    (same : u.kind.key = Tag) (share : CheckShare J g test u stated) :
    ends u r x = (do
      let a ← test (item r.c r.p r.a)
      let b ← test (item r.c r.p r.b)
      verdict (a && b)) := by
  have h (a : Said g) :
      against u r.c r.p a = Val.bool <$> test (item r.c r.p a) :=
    share (item r.c r.p a) same.symm
  rw [first_then_second]
  simp only [h, bind_map_left]
  congr 1
  funext a
  congr 1
  funext b
  rw [← tail_checked u]
  cases a <;> cases b <;> kernel_rfl

/-- At the use `clear`, `ends` at a record is the `verdict` of whether both answers match the
commitment at the position (`Clear.matchesAt`). -/
theorem clear_end (r : Record Clear.g) (x : Tagged) :
    ends clear r x = verdict
      (Clear.matchesAt r.c r.p r.a.1 && Clear.matchesAt r.c r.p r.b.1) := by
  rw [both_checked clear r x Clear.test rfl
    (Clear.shares (clear, stated) (List.mem_singleton.mpr rfl))]
  rfl

/-- At the use `tree`, `ends` at a record compares both occurrences with the commitment at the
position (`Tree.compareAt`) and gives the `verdict` of both. -/
theorem tree_end (r : Record Tree.g) (x : Tagged) :
    ends tree r x = (do
      let a ← Tree.compareAt r.c r.p r.a.1 r.a.2.1
      let b ← Tree.compareAt r.c r.p r.b.1 r.b.2.1
      verdict (a && b)) :=
  both_checked tree r x Tree.test rfl (Tree.shares (tree, stated) (List.mem_singleton.mpr rfl))

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## All-cache acceptance for the clear payload -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- At every list of hash services and two caches, the run of `verdict` at a boolean accepts exactly
at that boolean. -/
theorem run_verdict (hs : List (HashService J)) (b : Bool) (lc : LC)
    (cache : (table hs).prim.QueryCache) :
    (accepts <$> Execution.run (table hs).model.services (verdict b)).run'
      ((table hs).state lc cache) = pure b := by
  cases b <;> rfl

/-- A report has passed exactly where it is `.pass`. -/
theorem passed_iff {A : Type} (report : Report A) :
    report.passed = true ↔ report = .pass := by cases report <;> simp [Report.passed]

/-- An item at the payload in the clear is valid exactly where its answer matches the commitment at
the position. -/
theorem clear_correct (c : Root Clear.g) (p : Fin 3) (a : Said Clear.g) :
    Clear.valid (item c p a) ↔ Clear.matchesAt c p a.1 = true := by
  simp only [Clear.matchesAt, decide_eq_true_eq]
  rfl

/-- A computation over oracles with no query is a value. -/
private theorem computation_eq_pure_of_isEmpty {ι : Type} {spec : OracleSpec.{0, 0} ι} [IsEmpty ι]
    {α : Type} (computation : OracleComp spec α) : ∃ value, computation = pure value := by
  match computation with
  | .pure value => exact ⟨value, rfl⟩
  | .liftBind asked _ => exact (IsEmpty.false asked).elim

/-- At no hash services, the use `clear` and the provider of the payload in the clear, `EndsEqually`
holds. -/
theorem clear_equal : EndsEqually [] clear Clear.provider := by
  intro r x lc cache
  rw [clear_end, run_verdict]
  have changes := Clear.separate (record r).2.2
  obtain ⟨report, hx⟩ := computation_eq_pure_of_isEmpty (Clear.provider.check (record r).2.2)
  rw [hx] at changes ⊢
  simp only [simulateQ_pure, Id.run_pure] at changes
  have eq : (Clear.matchesAt r.c r.p r.a.1 && Clear.matchesAt r.c r.p r.b.1) = report.passed := by
    apply Bool.eq_iff_iff.mpr
    rw [passed_iff, changes]
    simp [record, clear_correct]
  rw [eq]
  erw [simulateQ_pure]
  rfl

/-- **The verifier at the payload in the clear accepts exactly where the wire does**: at the table
of the payload in the clear, a submission and two caches, the acceptance of the run of
`verify clear` is the acceptance of the proof on the line `written`. -/
theorem clear_accepts (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache) :
    (accepts <$> Clear.services.model.runs (verify clear) [] (encodeAll J.carrier _ given)).run'
      (Clear.services.state lc cache) =
    wireAccepts Clear.provider Clear.taggedWire written drawing Clear.world
      (read given) lc cache :=
  agrees [] clear Clear.provider Clear.serviceInstalled clear_receive Clear.taggedWire
    receive_clear wire_clear clear_equal given lc cache

/-- At the table of the payload in the clear, every submission and two caches, the run of
`verify clear` accepts at most as often as the proof is accepted on the line `written`: the premise
`reads` of `entry_le`. -/
theorem clear_reads (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Clear.services.model.runs (verify clear) []
      (encodeAll J.carrier _ given)).run' (Clear.services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts Clear.provider Clear.taggedWire written drawing Clear.world
      (read given) lc cache)}[accepted = true] := by
  rw [clear_accepts]

end QuodLibraryTests.Commitment.Premises.Finite

end
