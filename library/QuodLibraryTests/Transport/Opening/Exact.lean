module

public import QuodLibraryTests.Transport.Opening.Acceptance
public import DemonstrandumTests.Support.KernelRfl

/-! The specialized verifier at fixed caches, the verifier's run in the form of the line's process,
and the stage under the handler that checks. At the cache of the line's hash `fixedLine` and the
cache of the tree's hashes `hashes`, `verify` accepts the proof bytes of the payload in the clear
and of the tree, given with the empty tag (`give`, `clear_run`, `tree_run`). At every submission,
the verifier's wrapper run by `eval` at either use is the verifier's process of the line at the
hearer and the decision (`Tree.lineForm`, `Clear.lineForm`). The hearing receives a commitment and
draws a position (`first`), and the decision asks the query at that position twice (`queried`).
Under the handler that checks (`during`, `step`), one query receives an occurrence and tests it,
rejecting where the test fails (`one`), so the decision checks both occurrences with early rejection
(`examine`, `check`); the hearing and then the decision, from the empty table, receive a commitment,
draw a position and are `examine` at the two (`normal`). -/

@[expose] public section

/-! ## The specialized verifier accepts the proof bytes at fixed caches -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Exact

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- The submission of the empty tag, the claim of the stage and the bytes `proof`. -/
def give (proof : List UInt8) : Submitted := (⟨#[]⟩, (), ⟨proof.toArray⟩, ())

/-- The cache of the line's hash that holds at every key the seed `seed` of the key. -/
def fixedLine : LC := ⟨fun key => some (seed key)⟩

/-- The cache of the tree's primitive that holds at every query of the tree's hashes the answer of
the test functions `Tree.functions`. -/
def hashes : Tree.services.prim.QueryCache := ⟨fun
  | .inl q => some (Tree.functions q)
  | .inr p => nomatch p⟩

/-- **The specialized verifier accepts the proof bytes in the clear**: at the table of the payload
in the clear, from the state of `fixedLine` and the empty cache, the run of `verify clear` at the
submission of `Clear.proofBytes` accepts with certainty. -/
theorem clear_run :
    (accepts <$> Clear.services.model.runs (verify clear) []
      (encodeAll J.carrier _ (give Clear.proofBytes))).run'
        (Clear.services.state fixedLine ∅) = pure true := by
  have run := QuodLibrary.Transport.lineInstance_accepts (table []).model install
    (fun s => Clear.services.state s ∅) Run.root 0 (receive clear) (finish clear) []
    Core.unit (view clear) Core.unit (asks clear) claim rfl (give Clear.proofBytes)
    (cellAt (read (give Clear.proofBytes)).1)
    (answers [] Clear.serviceInstalled (give Clear.proofBytes) ∅) (only clear_receive _) fixedLine
  unfold Model.runs
  erw [as_lineForm [] clear]
  refine run.trans ?_
  kernel_rfl

/-- **The specialized verifier accepts the proof bytes at the tree**: at the table of the tree, from
the state of `fixedLine` and `hashes`, the run of `verify tree` at the submission of
`Tree.proofBytes` accepts with certainty. -/
theorem tree_run :
    (accepts <$> Tree.services.model.runs (verify tree) []
      (encodeAll J.carrier _ (give Tree.proofBytes))).run'
        (Tree.services.state fixedLine hashes) = pure true := by
  have run := QuodLibrary.Transport.lineInstance_accepts (table [treeHash]).model install
    (fun s => Tree.services.state s hashes) Run.root 0 (receive tree) (finish tree) []
    Core.unit (view tree) Core.unit (asks tree) claim rfl (give Tree.proofBytes)
    (cellAt (read (give Tree.proofBytes)).1)
    (answers [treeHash] Tree.serviceInstalled (give Tree.proofBytes) hashes) (only tree_receive _)
    fixedLine
  unfold Model.runs
  erw [as_lineForm [treeHash] tree]
  refine run.trans ?_
  kernel_rfl

end QuodLibraryTests.Commitment.Premises.Finite.Exact

/-! ## The verifier's run in the form of the line's process, at every submission -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.Transport (lineDraw lineInput lineCell)
open scoped Classical

namespace Tree

/-- **The verifier's run at the tree in the form of the line's process**: at every submission, the
verifier's wrapper `Run.verifier` at the uses of the tree, run by `eval` with the claim stated by
default, is the verifier's process at the profile 0, the line's draw at the width 1 and the capacity
1, the line's cell at the root of `Run` and the submission's tag and claim, the tree's grounds and
test, the hearer and the decision at the claim, and the bytes of the proof. -/
theorem lineForm (given : Finite.Submitted) :
    Run.verifier Run.uses {} [] (encodeAll J.carrier _ given) =
      QuodLibrary.Transport.verifierProcess J 0 (lineDraw J 1 1)
        (lineCell J install.admitted Run.root.data.toList
          (lineInput J 0 [] claim given.1 given.2.1))
        g test (meaning J (hearerAt 3) [] [encode J.carrier claim given.2.1])
        (fun view => meaning J (decisionAt 3 2) [] [encode J.carrier claim given.2.1, view])
        given.2.2.1.data.toList := by
  exact QuodLibrary.Transport.verifierDef_at_calls J install (jointAt 3) Premises.Tree.holds
    Run.uses
    test serves declared setups shares Run.root 0 (hearerAt 3) (decisionAt 3 2) [] verifierFamilies
    claim typed
    hears decision_only given (meaning J (hearerAt 3)) (meaning J (decisionAt 3 2))
    Run.naturalsMeaning (({} : Run.Stated).setups Run.uses) rfl rfl rfl (carried given.2.1)

end Tree

namespace Clear

/-- **The verifier's run in the clear in the form of the line's process**: at every submission, the
verifier's wrapper `Run.verifier` at the uses `Run.clear`, run by `eval` with the claim stated by
default, is the verifier's process at the profile 0, the line's draw at the width 1 and the capacity
1, the line's cell at the root of `Run` and the submission's tag and claim, the grounds and the test
of the payload in the clear, the hearer and the decision at the claim, and the bytes of the
proof. -/
theorem lineForm (given : Finite.Submitted) :
    Run.verifier Run.clear {} [] (encodeAll J.carrier _ given) =
      QuodLibrary.Transport.verifierProcess J 0 (lineDraw J 1 1)
        (lineCell J install.admitted Run.root.data.toList
          (lineInput J 0 [] claim given.1 given.2.1))
        g test (meaning J (hearerAt 3) [] [encode J.carrier claim given.2.1])
        (fun view => meaning J (decisionAt 3 2) [] [encode J.carrier claim given.2.1, view])
        given.2.2.1.data.toList := by
  exact QuodLibrary.Transport.verifierDef_at_calls J install (jointAt 3) Premises.Tree.holds
    Run.clear
    test serves declared setups shares Run.root 0 (hearerAt 3) (decisionAt 3 2) [] verifierFamilies
    claim typed
    hears decision_only given (meaning J (hearerAt 3)) (meaning J (decisionAt 3 2))
    Run.naturalsMeaning (({} : Run.Stated).setups Run.clear) rfl rfl rfl (carried given.2.1)

end Clear

end QuodLibraryTests.Commitment.Premises

/-! ## The operations that the hearing and the decision of the stage perform -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The kind's operation `receive`, which hears a commitment, at no naturals and no types. -/
abbrev takeRoot : Operation J :=
  ⟨Run.kind.operation .receive, [], [], by decide +kernel, ()⟩

/-- The coin of the stage as an operation: a natural below three. -/
abbrev toss : Operation J :=
  ⟨Core.coin, [], [.bounded 3], by decide +kernel, ()⟩

/-- The kind's operation `query` at the handle 0 and the position `p`. -/
abbrev inspectAt (p : Fin 3) : Operation J :=
  ⟨Run.kind.operation .query, [], [], by decide +kernel, (⟨0⟩, p, ())⟩

/-- The view of the handle 0 and the position `p`, in the universal form. -/
def atPosition (p : Fin 3) : V := .tuple [.handle Tag [] [] 0, .nat p.val]

/-- The hearing at the claim performs `takeRoot` and then `toss`, and gives the view of the
commitment's handle and the position. -/
theorem first :
    hear = (do
      let n ← perform takeRoot
      let p ← perform toss
      pure (.tuple [.handle Tag [] [] n.name, .nat p.val])) := by
  kernel_rfl

/-- At the view of the handle 0 and the position `p`, the decision performs the query at `p` twice
and gives the claim. -/
theorem asks_twice (p : Fin 3) :
    ask (atPosition p) = (do
      let _ ← perform (inspectAt p)
      let _ ← perform (inspectAt p)
      pure stated) := by
  fin_cases p <;> kernel_rfl

/-- The query of `inspectAt p` is at the label served, the handle 0 and the position `p`. -/
theorem queried (p : Fin 3) :
    (inspectAt p).query? = some ⟨served,0,address p⟩ := by
  fin_cases p <;> kernel_rfl

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## One handle, a position, and the two checked occurrences -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds} (test : Occurrence J g → Process J Bool)

/-- The table of handles that holds the commitment `c` at the label served. -/
abbrev saves (c : Root g) : Checking.Table J g := [⟨served,c⟩]

/-- The process `p` under the handler that checks at the test `test`, from the table `t`, with the
table at its end dropped. -/
def during (p : Process J V) (t : Checking.Table J g) : Process J V :=
  Prod.fst <$> (simulateQ (checking J g test) p).run t

/-- Under the handler that checks, an operation and then `k` is the handler's answer at the
operation from the table `t`, then `k` at the reply under the handler from the table that the answer
leaves. -/
theorem step (op : Operation J) (k : El J.carrier op.reply → Process J V)
    (t : Checking.Table J g) :
    during test (perform op >>= k) t =
      ((checking J g test (.inl op)).run t >>= fun x => during test (k x.1) x.2) := by
  unfold during perform
  erw [simulateQ_run_query_bind, map_bind]

/-- Under the handler that checks from the table of `c`, the query at the position `p` and then
`rest` receives an occurrence, goes on with `rest` where the test of the occurrence at `c` and `p`
passes, and rejects where it fails. -/
theorem one (c : Root g) (p : Fin 3) (rest : Process J V) :
    during test (perform (inspectAt p) >>= fun _ => rest) (saves c) =
      (do
        let a ← receiveAt J (g.occurrence (v := jointAt 3) served)
        if ← test (item c p a) then during test rest (saves c)
        else exit .reject) := by
  rw [step]
  simp only [checking, StateT.run_mk, KindDecl.operation, queried, saves, List.getElem?_cons_zero,
    ↓reduceDIte,
    bind_assoc]
  refine bind_congr (m := OracleComp (signature J)) fun a => ?_
  refine bind_congr (m := OracleComp (signature J)) fun result => ?_
  cases result
  · simp [exit_bind]
  · simp only [↓reduceIte, Checking.decoded (show (inspectAt p).reply =
      served.answer (jointAt 3) from rfl), pure_bind]

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Under the handler that checks, the decision tests both replies and rejects early -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds} (test : Occurrence J g → Process J Bool)

/-- The decision's check at the commitment `c` and the position `p`: it receives an occurrence and
tests it, then a second and tests it, and gives the claim where both pass; it rejects at the first
that fails. -/
def examine (c : Root g) (p : Fin 3) : Process J V := do
  let a ← receiveAt J (g.occurrence (v := jointAt 3) served)
  if ← test (item c p a) then
    let b ← receiveAt J (g.occurrence (v := jointAt 3) served)
    if ← test (item c p b) then pure stated else exit .reject
  else exit .reject

/-- Under the handler that checks from the table of `c`, the decision at the view of the position
`p` is `examine` at `c` and `p`. -/
theorem check (c : Root g) (p : Fin 3) :
    during test (ask (atPosition p)) (saves c) = examine test c p := by
  rw [asks_twice, one]
  have done : during test (pure stated) (saves c) = pure stated := by
    simp only [during, simulateQ_pure, StateT.run_pure, map_pure]
  simp only [one, done, examine]

/-- **The stage under the handler that checks receives, draws and examines**: the hearing and then
the decision under the handler that checks, from the empty table, receive a commitment, perform
`toss` and are `examine` at the commitment and the position. -/
theorem normal :
    during test (hear >>= ask) [] = (do
      let c ← receiveAt J (g.com served)
      let p ← perform toss
      examine test c p) := by
  rw [first]
  simp only [bind_assoc, pure_bind]
  rw [step]
  simp only [checking, StateT.run_mk, KindDecl.operation, List.length_nil, bind_assoc]
  refine bind_congr (m := OracleComp (signature J)) fun c => ?_
  change during test (perform toss >>= fun p => ask (atPosition p)) (saves c) = _
  rw [step]
  change ((fun n => (n,saves c)) <$> perform toss >>= _) = _
  erw [bind_map_left]
  exact bind_congr (fun p => check test c p)

end QuodLibraryTests.Commitment.Premises.Finite.Stage

end
