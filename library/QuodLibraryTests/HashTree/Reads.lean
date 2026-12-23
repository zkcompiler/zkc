module

public import QuodLibraryTests.Transport.Opening.Acceptance
public import DemonstrandumTests.Support.KernelRfl

/-! Acceptance of the stage's verifier at the tree at every proof. The operation that asks an input
of the tree's hash performs the tree's primitive in the model (`askOp`, `pays`, `projects`, `reply`,
`forward`): each query is answered by the primitive's random oracle with the line's cache as it was
(`state`, `full_state`, `step`), so a computation of the primitive simulated by `forward` and then
`verdict` accepts as the computation runs lazily at the cache (`realized`). The end at the use
`tree` recomputes the root of each occurrence's path and compares it with the commitment (`path`,
`pair`, `forwarded`, `tree_program`), and it accepts as `pair` runs lazily (`tree_run`).

The check of the tree's hash at the two questions of a record passes as `pair` does
(`passed_checks`, `Question`, `question`, `asked`, `batch`, `checked_pair`), and the provider's
check, through its presentation and the rules of the labels not served, passes as `pair` lifted to
the family (`presented`, `listed`, `in_left`, `viaHash`, `viaPair`). So `EndsEqually` holds at the
tree (`tree_equal`), and the run of `verify tree` accepts exactly where the proof is accepted on the
line `written` (`tree_accepts`) and at most as often (`tree_reads`). -/

@[expose] public section

/-! ## The two ports of the tree realize its primitive in the model -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open Premises.Tree (prim services leaf node)
open scoped Classical

/-- The state of the tree's model at a cache of the line and a cache of the tree's primitive. -/
noncomputable def state (lc : LC) (cache : prim.QueryCache) : services.model.world.State :=
  services.model.state [] [] (lc, cache, ())

/-- The table's state at a cache of the tree's family is `state` at the cache of the tree's
primitive, its first part. -/
theorem full_state (lc : LC) (cache : services.prim.QueryCache) :
    services.state lc cache = state lc (show Tree.family.QueryCache from cache).fst := by rfl

/-- The operation that asks an input of the tree's hash: the hash of a leaf at its bytes, or of a
node at its two digests. -/
def askOp (t : Input) : Operation J :=
  match t with
  | .inl xs => leaf ⟨xs.toArray⟩
  | .inr (a,b) => node a b

/-- Every `askOp` is among the keys of the tree's hash. -/
theorem pays (t : Input) : within Tree.hashKeys (askOp t) = true := by cases t <;> rfl

/-- The tree's port projects every `askOp` to its input. -/
theorem projects (t : Input) : (Tree.port.project ⟨askOp t, pays t⟩).val = t := by
  cases t with
  | inl xs =>
    change Sum.inl xs.toArray.toList = (Sum.inl xs : Input)
    erw [List.toList_toArray]
  | inr _ => kernel_rfl

/-- The reply of every `askOp` is a `Word`. -/
theorem reply (t : Input) : El J.carrier (askOp t).reply = Word := by cases t <;> rfl

/-- The tree's primitive as processes: each input asked by `askOp`, its reply read as a `Word`. -/
def forward : QueryImpl prim (Process J) :=
  ⟨fun t => cast (reply t) <$> perform (askOp t)⟩

/-- At the tree's table, the run of `forward` at an input and then `rest` is the primitive's random
oracle at the input, and then `rest` at its answer, with the line's cache as it was. -/
theorem step (t : Input) (rest : Word → Process J V) (lc : LC) (cache : prim.QueryCache) :
    (Execution.run services.model.services (forward t >>= rest)).run (state lc cache) =
      (prim.randomOracle t).run cache >>= fun answer =>
        (Execution.run services.model.services (rest answer.1)).run (state lc answer.2) := by
  change (Execution.run services.model.services
    ((cast (reply t) <$> perform (askOp t)) >>= rest)).run (state lc cache) = _
  erw [bind_map_left]
  let ref : Ideal.Reference treeHash.service.install services.model.ideals := .there _ (.here _)
  refine (Assembly.run_service_bind Tree.serviceInstalled ref (askOp t) (pays t)
    (fun v => rest (cast (reply t) v)) [] [] (lc, cache, ())).trans ?_
  erw [Tree.port.answer ⟨_, pays t⟩ cache, bind_map_left]
  simp only [cast_cast, cast_eq]
  erw [projects]
  rfl

/-- **The tree's ports realize its primitive**: a computation of the primitive ending in a boolean,
simulated by `forward` and then `verdict`, accepts as the computation runs lazily at the cache. -/
theorem realized (prog : OracleComp prim Bool) (lc : LC) (cache : prim.QueryCache) :
    (accepts <$> Execution.run services.model.services (simulateQ forward prog >>= verdict)).run'
      (state lc cache) = Tables.lazily prog cache := by
  induction prog using OracleComp.inductionOn generalizing cache with
  | pure b =>
    erw [simulateQ_pure, pure_bind, Tables.lazily_pure]
    cases b <;> rfl
  | query_bind t k ih =>
    erw [simulateQ_query_bind, bind_assoc]
    unfold Tables.lazily
    simp only [StateT.run'_eq, simulateQ_query_bind, StateT.run_bind, map_bind]
    erw [StateT.run'_eq, StateT.run_map, Functor.map_map, step t, map_bind]
    exact bind_congr fun a => by
      have eq := ih a.1 a.2
      erw [StateT.run'_eq, StateT.run_map, Functor.map_map] at eq
      exact eq

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## Recomputing two roots under the shared random function -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open Premises.Tree (prim services compareAt reversePair encoding sameDigest)
open scoped Classical

/-- The root recomputed at a position from the encoded answer of an occurrence and its siblings,
reversed. -/
def path (p : Fin 3) (a : Said Tree.g) : OracleComp prim Word :=
  pathRoot (encoding.put () a.1) (reversePair a.2.1) p.val

/-- Whether the roots of both occurrences of a record are its commitment. -/
def pair (r : Record Tree.g) : OracleComp prim Bool := do
  let first ← path r.p r.a
  let second ← path r.p r.b
  pure (sameDigest first r.c && sameDigest second r.c)

/-- `Tree.compareAt` at a root and an occurrence is whether the root of `path`, simulated by
`forward`, is that root. -/
theorem forwarded (p : Fin 3) (a : Said Tree.g) (root : Word) :
    compareAt root p a.1 a.2.1 =
      (fun d => sameDigest d root) <$> simulateQ forward (path p a) := by
  fin_cases p <;> kernel_rfl

/-- At the use `tree`, `ends` at a record is `pair` simulated by `forward` and then `verdict`. -/
theorem tree_program (r : Record Tree.g) (x : Tagged) :
    ends tree r x = (simulateQ forward (pair r) >>= verdict) := by
  erw [tree_end, forwarded r.p r.a, forwarded r.p r.b]
  simp only [pair, simulateQ_bind, simulateQ_pure, bind_map_left, bind_assoc, pure_bind]

/-- At the tree's table and two caches, the acceptance of the run of `ends` at the use `tree` is
`pair` run lazily at the cache of the tree's primitive. -/
theorem tree_run (r : Record Tree.g) (x : Tagged) (lc : LC) (cache : Tree.family.QueryCache) :
    (accepts <$> Execution.run services.model.services (ends tree r x)).run'
      (services.state lc cache) =
    Tables.lazily (pair r) cache.fst := by
  erw [tree_program, full_state]
  exact realized (pair r) lc cache.fst

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## The report bit of two openings is the conjunction of both path tests -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open Premises.Tree (prim encoding reversePair sameDigest hash layout)
open scoped Classical

/-- Whether the report of `checkEach` at two items has passed is whether the test succeeds at both,
run in turn. -/
theorem passed_checks {ι α : Type} {spec : OracleSpec.{0,0} ι}
    (test : α → OptionT (OracleComp spec) PUnit.{1}) (a b : α) :
    Report.passed <$> checkEach test [a,b] = (do
      let x ← (test a).run
      let y ← (test b).run
      pure (x.isSome && y.isSome)) := by
  simp only [checkEach, pure_bind, map_bind, bind_assoc]
  apply bind_congr
  intro x
  apply bind_congr
  intro y
  cases x <;> cases y <;> rfl

/-- An assertion of the tree's hash: a root, a position of the layout, a natural as the answer and a
list of words as the evidence. -/
abbrev Question := HashAssertion Word layout.Index (fun _ => Nat) (fun _ => List Word)

/-- The question of an occurrence at a root and a position: its answer and its siblings,
reversed. -/
def question (root : Word) (p : Fin 3) (a : Said Tree.g) : Question :=
  ⟨(), root, p, a.1, reversePair a.2.1⟩

/-- The test of the tree's hash at `question` runs `path` and succeeds exactly where the root
recomputed is the root asked. -/
theorem asked (root : Word) (p : Fin 3) (a : Said Tree.g) :
    (hash.test (question root p a)).run = (do
      let t ← path p a
      pure (if sameDigest t root then some ⟨⟩ else none)) := by
  change (checkOpening (OpeningFormat.self (List UInt8) Word)
    2 root ⟨p.val, encoding.put () a.1, reversePair a.2.1⟩).run = _
  have small : p.val < 2 ^ 2 := lt_trans p.isLt (by decide)
  have length : (reversePair a.2.1).length = 2 := rfl
  simp only [checkOpening, OpeningFormat.self, small, length, and_self, ↓reduceIte,
    OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind, Option.elim_some,
    path]
  apply bind_congr
  intro t
  have eq : sameDigest t root = true ↔ t = root := by
    unfold sameDigest
    exact @decide_eq_true_iff _
      (El.decEq J.carrier J.equal (QuodLibrary.HashTree.digestType 1) t root)
  by_cases h : t = root
  · rw [ite_eq_left h, ite_eq_left (eq.mpr h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt eq.mp h)]
    rfl

/-- The two questions of a record, at its commitment and its position. -/
def batch (r : Record Tree.g) : List Question :=
  [question r.c r.p r.a, question r.c r.p r.b]

/-- Whether the check of the tree's hash at `batch` passes is `pair`. -/
theorem checked_pair (r : Record Tree.g) :
    Report.passed <$> hash.rules.check (batch r) = pair r := by
  unfold batch
  rw [Hash.rules]
  dsimp only
  rw [passed_checks]
  erw [asked, asked]
  simp only [pair, bind_assoc, pure_bind]
  apply bind_congr
  intro x
  apply bind_congr
  intro y
  cases sameDigest x r.c <;> cases sameDigest y r.c <;> rfl

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## Presenting commitments and adjoining the unserved part preserve the report bit -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open Premises.Tree (prim family hash across target provider)
open scoped Classical

/-- Whether the check of a presentation's rules at items passes is whether the check of the rules
presented passes at the items mapped by the presentation. -/
theorem presented {ι : Type} {spec : OracleSpec.{0, 0} ι} {L M : Type}
    {C Y N R E : L → Type} {C' Y' N' R' E' : M → Type}
    {P : Rules spec C' Y' N' R' E'} {read : ∀ l, Y l → N l → R l}
    (change : Presentation (C := C) (E := E) P read)
    (items : List (Assertion C N R E)) :
    Report.passed <$> change.rules.check items =
      Report.passed <$> P.check (items.map change.item) := by
  simp only [Presentation.rules, Functor.map_map]
  congr 1
  funext report
  cases report <;> rfl

/-- The occurrences of a record's transcript as items of the tree's target rules. -/
noncomputable def listed (r : Record Tree.g) := (record r).2.2.map across.item

/-- The items of the left kind in `listed` are `batch`. -/
theorem in_left (r : Record Tree.g) :
    (listed r).filterMap takeLeft = batch r := by kernel_rfl

/-- Whether the check of the tree's target rules at `listed` passes is the check of the tree's hash
at `batch`, lifted to the family. -/
theorem viaHash (r : Record Tree.g) :
    Report.passed <$> target.check (listed r) =
      liftComp (Report.passed <$> hash.rules.check (batch r)) family := by
  simp only [Tree.target, Rules.separate, Rules.sum, Rules.extend, Tree.missing, unserved,
    liftComp_pure, pure_bind, map_bind, map_pure]
  erw [in_left]
  simp only [map_eq_bind_pure_comp, liftComp_bind]
  apply bind_congr
  intro report
  cases report <;> rfl

/-- Whether the provider's check at the occurrences of a record's transcript passes is `pair`,
lifted to the family. -/
theorem viaPair (r : Record Tree.g) :
    Report.passed <$> provider.check (record r).2.2 = liftComp (pair r) family := by
  rw [presented]
  exact (viaHash r).trans (by rw [checked_pair])

/-- At the tree's hash, the use `tree` and the tree's provider, `EndsEqually` holds. -/
theorem tree_equal : EndsEqually [treeHash] tree provider := by
  intro r x lc cache
  erw [tree_run]
  let noDraws : ∀ i, SampleableType (([]ₒ : OracleSpec PEmpty.{1}).Range i) := fun i => nomatch i
  have w : Tree.world = family.randomOracle := by
    unfold Tree.world
    congr 1
    all_goals first | exact Subsingleton.elim _ _ | (funext q; cases q with
      | inl x => rfl
      | inr y => exact nomatch y)
  change family.QueryCache at cache
  change Tables.lazily (pair r) cache.fst =
    (Report.passed <$> simulateQ Tree.world (provider.check (record r).2.2)).run' cache
  erw [w, ← simulateQ_map, viaPair]
  exact (LeftPrimitive.checks (other := ([]ₒ : OracleSpec PEmpty.{1})) (pair r) cache).symm

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## All-cache acceptance for the tree-backed source stage -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- **The verifier at the tree accepts exactly where the wire does**: at the tree's table, a
submission and two caches, the acceptance of the run of `verify tree` is the acceptance of the proof
on the line `written`. -/
theorem tree_accepts (given : Submitted) (lc : LC) (cache : Tree.services.prim.QueryCache) :
    (accepts <$> Tree.services.model.runs (verify tree) [] (encodeAll J.carrier _ given)).run'
      (Tree.services.state lc cache) =
    wireAccepts Tree.provider Tree.taggedWire written drawing Tree.world
      (read given) lc cache :=
  agrees [treeHash] tree Tree.provider Tree.serviceInstalled tree_receive Tree.taggedWire
    receive_tree wire_tree tree_equal given lc cache

/-- At the tree's table, every submission and two caches, the run of `verify tree` accepts at most
as often as the proof is accepted on the line `written`: the premise `reads` of `entry_le`. -/
theorem tree_reads (given : Submitted) (lc : LC) (cache : Tree.services.prim.QueryCache) :
    Pr{let accepted ← (accepts <$> Tree.services.model.runs (verify tree) []
      (encodeAll J.carrier _ given)).run' (Tree.services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts Tree.provider Tree.taggedWire written drawing Tree.world
      (read given) lc cache)}[accepted = true] := by
  rw [tree_accepts]

end QuodLibraryTests.Commitment.Premises.Finite

end
