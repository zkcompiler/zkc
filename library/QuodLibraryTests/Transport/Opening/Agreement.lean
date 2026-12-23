module

public import QuodLibraryTests.Transport.Opening.Deferred
public import QuodLibraryTests.HashTree.Reads

/-! The verifier's run agrees with the specialized verifier and with the game over wire messages. At
a valid table of services and a use at the stage's kind whose check at the claim is the test, the
stage at the cell of a submission and its chunks (`oneDraw`) accepts with the probability of the
replay of `both` at the submission's tagged claim, ending in the decision (`when_said`); where the
hearing of the use is checked code that hears as `both`, the stage at a submission accepts with the
probability of the specialized verifier `verify` at every state of both caches (`preserves`). So, at
the tree and at the payload in the clear, the verifier's wrapper run by `eval` at the claim of the
stage (`stageClaim`) accepts with the probability of `verify` (`tree_agreement`, `clear_agreement`)
and with that of the acceptance on the line of wire messages (`tree_wire`, `clear_wire`). -/

@[expose] public section

/-! ## The line's cell followed by both replies agrees with the replay -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds} (hs : List (HashService J)) (u : Use)
    (test : Occurrence J g → Process J Bool)
    (valid : (table hs).assembly.valid = true)
    (tag : u.kind.key = Tag) (share : CheckShare J g test u stated)

include valid tag share in
/-- At a valid table of services and a use at the stage's kind whose check at the claim is the test,
`oneDraw` at the cell of a submission and the chunks `said` accepts, at the state of the cache of
the line's hash `lc` and the cache `cache`, with the probability of the replay of `both` at the
submission's tagged claim from no chunk heard, ending in the decision. -/
theorem when_said (submission : Submitted) (lc : LC) (cache : (table hs).prim.QueryCache)
    (said : Chunks) :
    probability (result hs (oneDraw (cellQuery submission) test said) ((table hs).state lc cache)) =
      probability (resume (read submission).1 (last hs u (read submission).1 cache)
        (both g) [] said lc) := by
  unfold oneDraw both
  cases said with
  | nil =>
    rw [listen_empty]
    exact congrArg probability (no hs _)
  | cons msg more =>
    rw [readNext, listen_more]
    cases chunkReader J 0 (g.com served) msg with
    | none => exact congrArg probability (no hs _)
    | some c =>
      dsimp only
      erw [draw_once (read submission).1 (last hs u (read submission).1 cache)
        [msg] more lc (g.occurrence (v := jointAt 3) served) (fun p a =>
          listen (g.occurrence (v := jointAt 3) served) fun b => .done ⟨c,p,a,b⟩), sequence]
      unfold cellQuery
      rw [answers hs valid submission cache [msg] lc]
      erw [bind_map_left]
      refine same_after _ _ _ ?_
      rintro ⟨seed,state⟩
      dsimp only
      cases drawing.draw 0 draw seed with
      | none => exact congrArg probability (no hs _)
      | some p =>
        change _ = probability (resume (read submission).1
          (last hs u (read submission).1 cache) (readReplies c p) [msg] more state)
        exact (later test c p hs _ more).trans (congrArg probability
          (final_two hs u test tag share (read submission).1 cache c p [msg] more state).symm)

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## The specialized verifier preserves acceptance at all states of both caches -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineInstance_accepts)

variable {g : Grounds} (hs : List (HashService J)) (u : Use)
    (test : Occurrence J g → Process J Bool)
    (valid : (table hs).assembly.valid = true)
    (tag : u.kind.key = Tag) (share : CheckShare J g test u stated)

include valid tag share in
/-- **The stage accepts with the probability of the specialized verifier**: at a valid table of
services and a use at the stage's kind whose check at the claim is the test, whose hearing is
checked code that hears as `both`, `submitted` at every submission accepts at every state of both
caches with the probability of the run of `verify` at the use. -/
theorem preserves (checked : (receive u).checked (jointAt 3) true = true)
    (hearing : ∀ x, received u x = (both g).map values)
    (given : Submitted) (lc : LC) (cache : (table hs).prim.QueryCache) :
    probability (result hs (submitted test given) ((table hs).state lc cache)) =
      probability ((accepts <$> (table hs).model.runs (verify u) []
        (encodeAll J.carrier _ given)).run' ((table hs).state lc cache)) := by
  have run := lineInstance_accepts (table hs).model install
    (fun s => (table hs).state s cache) Run.root 0 (receive u) (finish u) []
    Core.unit (view u) Core.unit (asks u) claim rfl given
    (cellAt (read given).1) (answers hs valid given cache) (only checked _) lc
  unfold Model.runs
  rw [as_lineForm]
  refine Eq.trans ?_ (congrArg probability run.symm)
  unfold submitted
  cases parsed : chunkFrames.parse given.2.2.1.data.toList with
  | none => exact congrArg probability (no hs _)
  | some said =>
    refine (when_said hs u test valid tag share given lc cache said).trans ?_
    have heard := hearing (read given).1
    unfold received at heard
    dsimp only
    erw [heard, replay_map drawing.draw (cellAt (read given).1) values (both g) [] said,
      StateT.run_map, bind_map_left]
    unfold resume
    apply congrArg probability
    refine bind_congr (m := ProbComp) fun r => ?_
    rcases r with ⟨_ | ⟨path,r⟩,state⟩ <;> rfl

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## The verifier's run agrees at every submission and cache, at the tree and in the clear -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The claim of the stage as stated by default: the unit, with the empty tuple as its value. -/
abbrev stageClaim : Run.Stated := {}

/-- **At the tree the verifier's run agrees with the specialized verifier**: at every submission and
every state of both caches, the verifier's wrapper `Run.verifier` at the uses of the tree, run by
`eval` at `stageClaim`, accepts with the probability of `verify tree`. -/
theorem tree_agreement (given : Submitted) (lc : LC) (cache : Tree.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Execution.run Tree.services.model.services
      (Run.verifier Run.uses stageClaim [] (encodeAll J.carrier _ given))).run'
        (Tree.services.state lc cache)}[accepted = true] =
    Pr{let accepted ← (accepts <$> Tree.services.model.runs (verify tree) []
      (encodeAll J.carrier _ given)).run' (Tree.services.state lc cache)}[accepted = true] := by
  rw [source_tree]
  exact preserves [treeHash] tree Tree.test Tree.serviceInstalled rfl
    (Tree.shares (tree,stated) (List.mem_singleton.mpr rfl)) tree_receive receive_tree given lc
    cache

/-- **At the tree the verifier's run accepts as on the line of wire messages**: at every submission
and every state of both caches, the verifier's wrapper at the uses of the tree, run by `eval` at
`stageClaim`, accepts with the probability of the acceptance of the submission's read on the line
`written`, at the tree's provider and the hearing of chunks `Tree.taggedWire`. -/
theorem tree_wire (given : Submitted) (lc : LC) (cache : Tree.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Execution.run Tree.services.model.services
      (Run.verifier Run.uses stageClaim [] (encodeAll J.carrier _ given))).run'
        (Tree.services.state lc cache)}[accepted = true] =
    Pr{let accepted ← (wireAccepts Tree.provider Tree.taggedWire written drawing
      Tree.world (read given) lc cache)}[accepted = true] := by
  rw [tree_agreement, tree_accepts]

/-- **In the clear the verifier's run agrees with the specialized verifier**: at every submission
and every state of both caches, the verifier's wrapper `Run.verifier` at the uses `Run.clear`, run
by `eval` at `stageClaim`, accepts with the probability of `verify clear`. -/
theorem clear_agreement (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Execution.run Clear.services.model.services
      (Run.verifier Run.clear stageClaim [] (encodeAll J.carrier _ given))).run'
        (Clear.services.state lc cache)}[accepted = true] =
    Pr{let accepted ← (accepts <$> Clear.services.model.runs (verify clear) []
      (encodeAll J.carrier _ given)).run' (Clear.services.state lc cache)}[accepted = true] := by
  rw [source_clear]
  exact preserves [] clear Clear.test Clear.serviceInstalled rfl
    (Clear.shares (clear,stated) (List.mem_singleton.mpr rfl)) clear_receive receive_clear given lc
    cache

/-- **In the clear the verifier's run accepts as on the line of wire messages**: at every submission
and every state of both caches, the verifier's wrapper at the uses `Run.clear`, run by `eval` at
`stageClaim`, accepts with the probability of the acceptance of the submission's read on the line
`written`, at the provider of the payload in the clear and the hearing of chunks
`Clear.taggedWire`. -/
theorem clear_wire (given : Submitted) (lc : LC) (cache : Clear.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Execution.run Clear.services.model.services
      (Run.verifier Run.clear stageClaim [] (encodeAll J.carrier _ given))).run'
        (Clear.services.state lc cache)}[accepted = true] =
    Pr{let accepted ← (wireAccepts Clear.provider Clear.taggedWire written drawing
      Clear.world (read given) lc cache)}[accepted = true] := by
  rw [clear_agreement, clear_accepts]

end QuodLibraryTests.Commitment.Premises.Finite.Stage

end
