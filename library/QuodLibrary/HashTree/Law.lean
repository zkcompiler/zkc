module

public import QuodLibrary.HashTree.Levels

/-!
# The laws of the tree's three programs at fixed functions

At fixed functions whose answers to the tree's two operations are the theory's (`TreeAnswers`), the
tree's three programs are the theory's. **The tree's check is the theory's check at the siblings
turned round** (`treeCheck_law`): it gives whether `checkOpening` passes at the depth, the root and
the opening of the index, the answer in the format of the profile and the siblings from the root
down. **The tree's present is the siblings of the theory's tree, turned round** (`treePresent_law`),
and asks nothing. **The tree's commit is the root and the levels of the theory's tree**
(`treeCommit_law`): the tree built from the leaves of the items (`leavesOf`), its root and its rows
kept (`rowsOf`).

At such functions the unit's hashes of a leaf and of a node give the theory's answers
(`response_leaf`, `response_node`), and so does the path (`response_path`). The levels asked are the
levels of the row under the answers of nodes (`fixed_levels`), and those at the answers of the
leaves are the root and the rows of the tree built (`collapsed`). Under the handler that settles the
operations of the unit, the check of a path gives whether the theory's path recomputes the root
(`checkPath_settled`).

SKELETON: real.
-/

@[expose] public section

/-! ## Fixed leaf and node operations with typed replies -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {use : Key} {width : Nat}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {answers : QueryImpl (TreeHash (List UInt8) (D I width)) Id}

/-- Where fixed functions give a process's value, written, they give the value itself at the
process. -/
theorem unwrite {t : GroundTy} (m : Process I (El I.carrier t)) (x : El I.carrier t)
    (ok : simulateQ (fixedAll I fixed) (encode I.carrier t <$> m) =
      some (encode I.carrier t x)) :
    simulateQ (fixedAll I fixed) m = some x := by
  rw [simulateQ_map] at ok
  have back := congrArg (Option.map (decode I.carrier t)) ok
  cases e : simulateQ (fixedAll I fixed) m <;> simp [e,decode_encode] at back
  exact congrArg some back

/-- At fixed functions whose answers are the theory's, the hash of a leaf asked at bytes gives the
theory's answer at the bytes. -/
theorem response_leaf (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (b : ByteArray) :
    simulateQ (fixedAll I fixed) (askLeaf install b) = some (answers (.inl b.data.toList)) := by
  have ok := same.leaf b
  rw [askAt, ofValues_leaf install] at ok
  exact unwrite _ _ ok

/-- At fixed functions whose answers are the theory's, the hash of a node asked at a pair of digests
gives the theory's answer at the pair. -/
theorem response_node (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (p : D I width × D I width) :
    simulateQ (fixedAll I fixed) (askNode install p) = some (answers (.inr p)) := by
  have ok := same.node p.1 p.2
  rw [askAt, ofValues_node install] at ok
  exact unwrite _ _ ok

/-- The theory's hash of a leaf, simulated, is the answer at the leaf. -/
theorem sim_leaf {L B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : QueryImpl (TreeHash L B) m) (x : L) :
    simulateQ a (hashLeaf x) = a (.inl x) := by
  unfold hashLeaf
  erw [simulateQ_spec_query]

/-- The theory's hash of a node, simulated, is the answer at the two children. -/
theorem sim_node {L B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (a : QueryImpl (TreeHash L B) m) (x y : B) :
    simulateQ a (hashNode x y) = a (.inr (x,y)) := by
  unfold hashNode
  erw [simulateQ_spec_query]

/-- At fixed functions whose answers are the theory's, the theory's path asked as the unit's
operations gives the theory's path under the answers. -/
theorem response_path (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (b : ByteArray) (ns : List (D I width)) (i : Nat) :
    simulateQ (fixedAll I fixed) (simulateQ
        (treeAnswer I install.leafAdmitted install.nodeAdmitted) (pathRoot b ns i)) =
      some (simulateQ answers (pathRoot b.data.toList ns i)).run := by
  induction ns generalizing i with
  | nil =>
    simp only [pathRoot,sim_leaf]
    exact response_leaf same install b
  | cons n ns ih =>
    simp only [pathRoot]
    split
    · simp only [simulateQ_bind, ih, Option.bind_eq_bind, Option.bind_some,sim_node]
      exact response_node same install (_,n)
    · simp only [simulateQ_bind, ih, Option.bind_eq_bind, Option.bind_some,sim_node]
      exact response_node same install (n,_)


end QuodLibrary.HashTree

/-! ## The check of a path under the handler that settles the unit's operations -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {use : Key} {width : Nat}
  {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}

/-- A process to which fixed functions give a value settles to the value, where they give nothing
at an operation of the interaction. -/
theorem settled {α : Type}
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none)
    (process : Process I α) (value : α)
    (given : simulateQ (fixedAll I fixed) process = some value) :
    simulateQ (settling I fixed) process = pure value := by
  induction process using OracleComp.inductionOn with
  | pure result =>
    rw [simulateQ_pure] at given ⊢
    exact congrArg pure (Option.some.inj given)
  | query_bind node next ih =>
    rw [simulateQ_query_bind] at given ⊢
    cases node with
    | inr which =>
      change Option.none.bind _ = some value at given
      cases given
    | inl operation =>
      change (fixed operation).bind (fun reply => simulateQ (fixedAll I fixed) (next reply)) =
        some value at given
      change (settling I fixed (.inl operation) >>= fun reply =>
        simulateQ (settling I fixed) (next reply)) = pure value
      cases answered : fixed operation with
      | none =>
        rw [answered] at given
        cases given
      | some reply =>
        rw [answered] at given
        have plain : Core.isInteraction operation.declaration.key = false := by
          by_contra interacts
          rw [quiet operation (Bool.eq_true_of_not_eq_false interacts)] at answered
          cases answered
        have here : settling I fixed (.inl operation) = pure reply := by
          simp only [settling, plain, answered]
          rfl
        rw [here]
        exact (pure_bind (m := Process I) reply fun reply =>
          simulateQ (settling I fixed) (next reply)).trans (ih reply given)

/-- Fixed functions with nothing at an operation of the interaction. -/
def quieted (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (operation : Operation I) : Option (El I.carrier operation.reply) :=
  if Core.isInteraction operation.declaration.key then none else fixed operation

/-- The handler that settles reads no fixed function at an operation of the interaction. -/
theorem settling_quieted
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply)) :
    settling I (quieted fixed) = settling I fixed := by
  apply QueryImpl.ext
  rintro (operation | which)
  · change (if Core.isInteraction operation.declaration.key then perform operation else _) =
      (if Core.isInteraction operation.declaration.key then perform operation else _)
    cases plain : Core.isInteraction operation.declaration.key with
    | true => rfl
    | false =>
      have unchanged : quieted fixed operation = fixed operation := by
        unfold quieted
        exact ite_eq_right (by rw [plain]; simp)
      rw [unchanged]
  · rfl

/-- An operation that is not of the interaction, asked at values, has the answer of the fixed
functions with nothing at the interaction. -/
theorem ask_quieted (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (key : OperationKey) (values : List (Val I.carrier)) (operation : Operation I)
    (given : Operation.ofValues I key [] [] values = .ok operation)
    (plain : Core.isInteraction operation.declaration.key = false) :
    simulateQ (fixedAll I (quieted fixed)) (askAt I key values) =
      simulateQ (fixedAll I fixed) (askAt I key values) := by
  have unchanged : quieted fixed operation = fixed operation := by
    unfold quieted
    exact ite_eq_right (by rw [plain]; simp)
  unfold askAt
  rw [given]
  dsimp only
  rw [simulateQ_map, simulateQ_map, simulateQ_perform, simulateQ_perform]
  exact congrArg (encode I.carrier operation.reply <$> ·) unchanged

/-- Fixed functions whose answers are the theory's are so with nothing at the interaction: the
two hashes are no operations of the interaction. -/
theorem quieted_same {answers : QueryImpl (TreeHash (List UInt8) (D I width)) Id}
    (install : TreeInstallation I use width)
    (same : TreeAnswers I use width (digestType width) fixed answers) :
    TreeAnswers I use width (digestType width) (quieted fixed) answers where
  type := same.type
  leaf bytes := (ask_quieted fixed _ _ _ (ofValues_leaf install bytes)
    (leaf_plain use width)).trans (same.leaf bytes)
  node left right := (ask_quieted fixed _ _ _ (ofValues_node install left right)
    (node_plain use width)).trans (same.node left right)

/-- **The check of a path settles to whether the theory's path recomputes the root**, at fixed
functions whose answers are the theory's. -/
theorem checkPath_settled {answers : QueryImpl (TreeHash (List UInt8) (D I width)) Id}
    (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (profile : Nat) (root : D I width) (index : Nat)
    {item : GroundTy} (answer : El I.carrier item) (siblings : List (D I width)) :
    simulateQ (settling I fixed) (checkPath install profile root index answer siblings) =
      pure (equal I (simulateQ answers
        (pathRoot (writeValue I.formats profile item answer) siblings.reverse
          index)).run root) := by
  rw [← settling_quieted]
  refine settled (fixed := quieted fixed)
    (fun operation is => by unfold quieted; exact ite_eq_left is) _ _ ?_
  rw [checkPath, simulateQ_map, response_path (quieted_same install same) install]
  rfl

end QuodLibrary.HashTree

/-! ## Checking an opening and presenting the retained siblings -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment


variable {v : Vocabulary} (I : Interpretation v)

variable (use : Key) (profile width : Nat) (types : List TypeDecl) (kind : KindDecl)
  (layout : Layout)
  (naturals : List Nat) (digest : GroundTy)

open Classical in
/-- **The tree's check is the theory's check at the siblings turned round**: the wire has
the leaf's sibling first, the theory the root's first. -/
theorem treeCheck_law (shaped : HashTree.shape? kind = some layout) (fixed)
    (answers : QueryImpl (TreeHash (List UInt8) (El I.carrier digest)) Id)
    (same : TreeAnswers I use width digest fixed answers)
    (holds : v.holds (HashTree.code use profile width types kind layout).vocabulary = true)
    (counted : naturals.length = kind.statics.naturals) (scope : HashTree.Scoped layout naturals)
    (root : El I.carrier digest) (index : Nat) (inside : index < layout.length.eval naturals [])
    (answer : El I.carrier (kind.answer.eval naturals [] []))
    (siblings : List (El I.carrier digest))
    (long : siblings.length = layout.depth.eval naturals []) :
    simulateQ (fixedAll I fixed)
        (meaning I (HashTree.code use profile width types kind layout).check naturals
          [.tuple [], encode I.carrier _ root, .nat index, encode I.carrier _ answer,
            .sequence (siblings.map (encode I.carrier _)).toArray]) =
      some (.bool (simulateQ answers (checkOpening (OpeningFormat.self (List UInt8) _)
        (layout.depth.eval naturals []) root
        ⟨index, writeValue I.formats profile _ answer, siblings.reverse⟩).run).run.isSome) := by
  have digestEq := same.type
  subst digest
  have below : index < 2 ^ layout.depth.eval naturals [] := by
    rw [← HashTree.sum shaped naturals]; omega
  have size : siblings.reverse.length = layout.depth.eval naturals [] :=
    List.length_reverse.trans long
  rw [HashTree.checkMeaning scope shaped (types := types) holds counted profile root index inside
    answer siblings long]
  simp only [simulateQ_map,HashTree.checkPath]
  erw [HashTree.response_path same (HashTree.installed (types := types) holds)]
  simp only [checkOpening,OpeningFormat.self,below,size,and_self,↓reduceIte,
    OptionT.run_bind,OptionT.run_lift,Option.elimM,bind_assoc,pure_bind,Option.elim_some,
    simulateQ_bind]
  by_cases eq : (simulateQ answers (pathRoot (writeValue I.formats profile _ answer)
      siblings.reverse index)).run = root
  · simp [HashTree.equal,eq]
  · simp [HashTree.equal,eq]

/-- **The tree's present is the siblings of the theory's tree, turned round**, and asks
nothing. -/
theorem treePresent_law (shaped : HashTree.shape? kind = some layout)
    (holds : v.holds (HashTree.code use profile width types kind layout).vocabulary = true)
    (counted : naturals.length = kind.statics.naturals) (scope : HashTree.Scoped layout naturals)
    (typed : digest = QuodLibrary.HashTree.digestType width)
    (payload : Val I.carrier) (tree : DigestTree (El I.carrier digest)
      (layout.depth.eval naturals []))
    (index : Nat) (inside : index < layout.length.eval naturals []) :
    meaning I (HashTree.code use profile width types kind layout).present naturals
        [.tuple [], payload, .sequence ((rowsOf tree).map fun row =>
          .sequence (row.map (encode I.carrier _)).toArray).toArray, .nat index] =
      pure (.sequence ((tree.siblings index).reverse.map (encode I.carrier _)).toArray) := by
  subst digest
  exact HashTree.presentMeaning (width := width) (types := types) scope shaped holds counted
    profile payload tree index inside

end QuodLibrary.HashTree

/-! ## The retained rows of a recursively built tree -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {Leaf Digest : Type}

/-- The levels of the leaves' answers, under the answers of nodes, are the root and the rows kept of
the theory's tree built under the answers. -/
theorem collapsed (answers : QueryImpl (TreeHash Leaf Digest) Id) (zero : Digest) (d : Nat)
    (x : Fin (2^d) → Leaf) :
    collapse (fun p => answers (.inr p)) zero d
        ((List.ofFn x).map fun item => answers (.inl item)) =
      let built := (simulateQ answers (buildTree d x)).run
      (built.digest,rowsOf built) := by
  induction d with
  | zero =>
    rw [buildTree,simulateQ_map,sim_leaf]
    rfl
  | succ d ih =>
    rw [ofFn_halves, List.map_append, halves _ _ d _ _
      (by rw [List.length_map,List.length_ofFn]) (by rw [List.length_map,List.length_ofFn])]
    rw [ih (lowerHalf x), ih (upperHalf x)]
    rw [buildTree]
    simp only [simulateQ_bind,sim_node,simulateQ_pure]
    rfl

/-- The leaves of the theory's tree at items and `n` places past them are the items in the format of
the profile, then `n` empty leaves. -/
theorem padded_leaves {v : Vocabulary} (I : Interpretation v) {item : GroundTy} (profile : Nat)
    (xs : List (El I.carrier item)) (d n : Nat) (length : xs.length + n = 2^d) :
    List.ofFn (leavesOf I profile xs d) =
      xs.map (writeValue I.formats profile item) ++ List.replicate n [] := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_map,List.length_replicate,length]
  intro i a b
  by_cases inside : i < xs.length
  · rw [List.getElem_append_left (by simpa using inside)]
    simp only [List.getElem_ofFn, leavesOf,List.getElem?_eq_getElem inside,
      Option.map_some,Option.getD_some,List.getElem_map]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt inside)]
    simp only [List.getElem_ofFn,leavesOf,List.getElem?_eq_none (Nat.le_of_not_gt inside),
      Option.map_none,Option.getD_none,List.getElem_replicate]


end QuodLibrary.HashTree

/-! ## Level by level evaluation at the two fixed operations -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {use : Key} {width : Nat}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}
  {answers : QueryImpl (TreeHash (List UInt8) (D I width)) Id}

/-- Where fixed functions give the action at each item a value, they give the map of the action over
a list the list of those values. -/
theorem run_mapM {α β : Type} (f : α → Process I β) (h : α → β)
    (step : ∀ x, simulateQ (fixedAll I fixed) (f x) = some (h x)) (xs : List α) :
    simulateQ (fixedAll I fixed) (xs.mapM f) = some (xs.map h) := by
  induction xs with
  | nil => rw [List.mapM_nil,simulateQ_pure]; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,simulateQ_bind,step,ih,simulateQ_pure,
      Option.bind_eq_bind,Option.bind_some]
    rfl

/-- At fixed functions whose answers are the theory's, the levels of a row asked are the levels of
the row under the answers of nodes. -/
theorem fixed_levels (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (d : Nat) (xs : List (D I width)) :
    simulateQ (fixedAll I fixed) (levels install d xs) =
      some (collapse (fun p => answers (.inr p)) (fallback I width) d xs) := by
  induction d generalizing xs with
  | zero => rw [levels,simulateQ_pure]; rfl
  | succ d ih =>
    have pairsAt := run_mapM (askNode install) (fun p => answers (.inr p))
      (response_node same install) (pairs xs)
    rw [levels, simulateQ_bind, pairsAt, Option.bind_eq_bind, Option.bind_some,
      simulateQ_bind, ih, Option.bind_eq_bind, Option.bind_some, simulateQ_pure]
    rfl

/-- At fixed functions whose answers are the theory's, the commit under the unit's operations, at
items as many as the length, gives the root and the rows kept of the theory's tree of the items'
leaves, built under the answers. -/
theorem fixed_commit (same : TreeAnswers I use width (digestType width) fixed answers)
    (install : TreeInstallation I use width) (profile : Nat) {s : Layout} {kind : KindDecl}
    (shaped : shape? kind = some s) (ns : List Nat) {item : GroundTy}
    (xs : List (El I.carrier item)) (long : xs.length = s.length.eval ns []) :
    simulateQ (fixedAll I fixed) (commitPath install profile s ns xs) =
      let built := (simulateQ answers (buildTree (s.depth.eval ns []) (leavesOf I profile xs
        _))).run
      some (built.digest,rowsOf built) := by
  have writes := run_mapM (fixed := fixed) (askItem install profile item)
    (fun x => answers (.inl (writeValue I.formats profile item x))) (fun x => by
      unfold askItem
      rw [response_leaf same]) xs
  have eq := collapsed answers (fallback I width) _ (leavesOf I profile xs (s.depth.eval ns []))
  rw [padded_leaves I profile xs _ (s.pad.eval ns []) (by rw [long]; exact sum shaped ns),
    List.map_append,List.map_map,List.map_replicate] at eq
  rw [commitPath,simulateQ_bind,writes,Option.bind_eq_bind,Option.bind_some,simulateQ_bind,
    response_leaf same,Option.bind_eq_bind,Option.bind_some,fixed_levels same]
  exact congrArg some eq


end QuodLibrary.HashTree

/-! ## The root and every retained row of the tree commitment -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment


variable {v : Vocabulary} (I : Interpretation v)

variable (use : Key) (profile width : Nat) (types : List TypeDecl) (kind : KindDecl)
  (layout : Layout)
  (naturals : List Nat) (digest : GroundTy)

/-- **The tree's commit is the root and the levels of the theory's tree.** -/
theorem treeCommit_law (shaped : HashTree.shape? kind = some layout) (fixed)
    (answers : QueryImpl (TreeHash (List UInt8) (El I.carrier digest)) Id)
    (same : TreeAnswers I use width digest fixed answers)
    (holds : v.holds (HashTree.code use profile width types kind layout).vocabulary = true)
    (counted : naturals.length = kind.statics.naturals) (scope : HashTree.Scoped layout naturals)
    (items : List (El I.carrier (kind.answer.eval naturals [] [])))
    (long : items.length = layout.length.eval naturals []) :
    let built := (simulateQ answers (buildTree (layout.depth.eval naturals [])
      (leavesOf I profile items _))).run
    simulateQ (fixedAll I fixed)
        (meaning I (HashTree.code use profile width types kind layout).commit naturals
          [.tuple [], .sequence (items.map (encode I.carrier _)).toArray]) =
      some (.tuple [encode I.carrier _ built.digest, .sequence ((rowsOf built).map fun row =>
        .sequence (row.map (encode I.carrier _)).toArray).toArray]) := by
  have digestEq := same.type
  subst digest
  dsimp only
  erw [HashTree.commitMeaning (I := I) (width := width) (types := types) scope shaped holds counted
    profile items long,simulateQ_map,HashTree.fixed_commit same _ profile shaped naturals items
      long]
  rfl

end QuodLibrary.HashTree

end
