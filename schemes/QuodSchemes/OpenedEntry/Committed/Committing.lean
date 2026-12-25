module

public import QuodSchemes.OpenedEntry.Committed.Tree

/-!
# An entry opened: the prover of its commitment

The prover keeps the rows of the tree of a payload, the leaves first. What is kept in the type of
the code is a list of two rows and back (`listed`, `keptRows`, `listed_rows`), and the universal
form writes the two alike (`written_listed`). The use has two programs (`programs`): the commit
under the tree's hashes, which keeps its rows, and the siblings of a position read off the rows. The
code of the use runs them (`commitShares`).

The theory's prover of the tree, at the types of the code (`prover`), builds the tree of a payload
(`built`), commits its root, keeps the tree, and presents the siblings of a position. The path of an
entry in the tree built recomputes the root (`built_path`), so the prover opens the rules of the
scheme's commitment, read at the payloads that the use commits (`sent`, `opens`). At fixed functions
whose answers are the theory's, the two programs are this prover, with the tree kept as its rows
(`keptAs`, `commits`).
-/

namespace QuodSchemes.OpenedEntry.Committed.Tree

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.HashTree (Digest digestType Complete commitPath fallback writtenRows sequence
  select)
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated

@[expose] public section

variable (I : Interpretation vocabulary)

/-! ## What is kept -/

/-- What the prover keeps of a payload, in the type of the code: a row of four digests and a row of
two. -/
abbrev Kept := KeptOf I grounds entriesLabel

/-- Rows as what is kept, the digest of zeros where a row has no item. -/
def keptRows (rows : List (List (Digest 1))) : Kept I :=
  fun row => fun place => (rows[row.val]?.getD [])[place.val]?.getD (fallback I 1)

/-- What is kept, as a list of its two rows. -/
def listed (kept : Kept I) : List (List (Digest 1)) :=
  [List.ofFn (show Fin 4 → Digest 1 from kept (0 : Fin 2)),
    List.ofFn (show Fin 2 → Digest 1 from kept (1 : Fin 2))]

/-- The rows of what is kept are those of a tree of the depth two. -/
theorem listed_complete (kept : Kept I) : Complete 2 (listed I kept) :=
  ⟨List.length_ofFn, List.length_ofFn, rfl⟩

/-- A list is the list of its items by place, whatever stands past its end. -/
theorem ofFn_getD {α : Type} (other : α) (items : List α) {count : Nat}
    (long : items.length = count) :
    List.ofFn (fun place : Fin count => items[place.val]?.getD other) = items := by
  subst long
  refine List.ext_getElem List.length_ofFn fun place _ inside => ?_
  rw [List.getElem_ofFn, List.getElem?_eq_getElem inside, Option.getD_some]

/-- Complete rows are kept whole. -/
theorem listed_rows (rows : List (List (Digest 1))) (complete : Complete 2 rows) :
    listed I (keptRows I rows) = rows := by
  match rows, complete with
  | [first, second], ⟨four, two, _⟩ =>
    exact congrArg₂ (fun left right => [left, right]) (ofFn_getD (fallback I 1) first four)
      (ofFn_getD (fallback I 1) second two)

/-- What is kept is written as its rows are. -/
theorem written_listed (kept : Kept I) :
    writtenRows (width := 1) I (listed I kept) =
      encode I.carrier (grounds.kept entriesLabel) kept := by
  rfl

/-! ## The two programs of the use -/

/-- The entries of a payload that the use commits, as a list. -/
abbrev entriesOf (payload : SentOf I grounds entriesLabel) : List (El I.carrier .nat) :=
  List.ofFn (show Fin length → Nat from payload.val)

/-- The siblings of a place read off what is kept, the leaf's first. -/
def siblingsIn (kept : Kept I) (place : Nat) : EvidenceOf I grounds entriesLabel :=
  fun level => (select (fallback I 1) (listed I kept) place)[level.val]?.getD (fallback I 1)

/-- The siblings read off what is kept are written as the list of them is. -/
theorem written_siblings (kept : Kept I) (place : Nat) :
    sequence I (select (fallback I 1) (listed I kept) place) =
      encode I.carrier (grounds.evidence entriesLabel) (siblingsIn I kept place) := by
  obtain ⟨low, high, same⟩ := List.length_eq_two.mp
    (QuodLibrary.HashTree.select_length (fallback I 1) (listed I kept) place)
  unfold siblingsIn
  rw [same]
  rfl

/-- **The two programs of the use**: the commit under the tree's hashes, with its rows kept, and the
siblings of a position read off the rows. -/
def programs : Programs I grounds where
  commit label payload := by
    obtain rfl := served_label payload.property
    exact (fun made => (made.1, keptRows I made.2)) <$>
      commitPath (installed I) 0 layout [] (entriesOf I payload)
  present label payload kept place := by
    obtain rfl := served_label payload.property
    exact pure (siblingsIn I kept (show Fin length from place.val).val)

/-- **The code of the use runs the two programs**, at any values of the setups. -/
theorem commitShares (setups : SetupsOf I uses) : ∀ entry ∈ withSetups I setups,
    CommitShare I grounds (programs I) entry.1 entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  constructor
  · intro label payload _
    obtain rfl := served_label payload.property
    refine (QuodLibrary.HashTree.commitBody layout_scoped shaped (installed I) 0
      (entriesOf I payload) List.length_ofFn).trans ?_
    refine Eq.trans ?_ (Functor.map_map _ _ _).symm
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    refine QuodLibrary.HashTree.after_commit (installed I) 0 shaped [] (entriesOf I payload)
      List.length_ofFn fun made complete => congrArg pure ?_
    refine congrArg (fun rows : Val I.carrier => Val.tuple [encode I.carrier _ made.1, rows]) ?_
    exact (congrArg (writtenRows I) (listed_rows I made.2 complete)).symm.trans
      (written_listed I _)
  · intro label payload kept place _
    obtain rfl := served_label payload.property
    exact (QuodLibrary.HashTree.presentBody layout_scoped shaped (fallback I 1)
      (encode I.carrier (entriesLabel.payload vocabulary) payload.val) (listed I kept)
      (listed_complete I kept) (show Fin length from place.val).val
      (show Fin length from place.val).isLt).trans (congrArg pure (written_siblings I kept _))

/-! ## The prover -/

/-- The siblings of a tree at a place, the leaf's first. -/
def siblingsOf (tree : DigestTree (Digest 1) 2) (place : Nat) :
    EvidenceOf I grounds entriesLabel :=
  fun level => (tree.siblings place).reverse[level.val]?.getD (fallback I 1)

/-- **The theory's prover of the tree at the types of the code**: it commits a payload by the root
of its tree, keeps the tree, and presents the siblings of a position. -/
def prover : Opening.Prover Family (ComOf I grounds) (SentOf I grounds) (QueryPosition I)
    (EvidenceOf I grounds) where
  Kept _ := DigestTree (Digest 1) 2
  commit label payload := by
    obtain rfl := served_label payload.property
    exact liftComp ((Opening.Tree.prover (Digest 1) (encoding I) shape).commit () payload.val)
      Family
  present label payload kept place := by
    obtain rfl := served_label payload.property
    exact pure (siblingsOf I kept (show Fin length from place.val).val)

/-- The tree that the prover keeps, in the type of the code: its rows. -/
def keptAs (label : OracleLabel) (serves : grounds.serves label = true)
    (tree : (prover I).Kept label) : KeptOf I grounds label := by
  obtain rfl := served_label serves
  exact keptRows I (rowsOf (show DigestTree (Digest 1) 2 from tree))

/-! ## The openings of the prover -/

/-- The siblings presented of a tree are the tree's, turned round twice. -/
theorem siblings_of (tree : DigestTree (Digest 1) 2) (place : Nat) :
    siblings I (siblingsOf I tree place) = tree.siblings place := by
  have long : (tree.siblings place).reverse.length = 2 :=
    List.length_reverse.trans (QuodLibrary.HashTree.siblings_length tree place)
  exact (congrArg List.reverse (ofFn_getD (fallback I 1) _ long)).trans (List.reverse_reverse _)

/-- The leaves of the tree of a payload. -/
abbrev leaves (payload : SentOf I grounds entriesLabel) : Fin (2 ^ 2) → List UInt8 :=
  Opening.Tree.padded (encoding I) shape () payload.val

/-- The leaf at a place of the vector is the entry there, written. -/
theorem leaves_entry (payload : SentOf I grounds entriesLabel) (place : Fin length) :
    leaves I payload place =
      writeValue I.formats 0 .nat ((show Fin length → Nat from payload.val) place) :=
  dite_eq_left_of_eq_true (eq_true place.isLt)

/-- The tree of a payload at answers of the tree's hash. -/
def built (answers : QueryImpl Prim Id) (payload : SentOf I grounds entriesLabel) :
    DigestTree (Digest 1) 2 :=
  (simulateQ answers (buildTree 2 (leaves I payload))).run

/-- At answers of the hashes, the prover commits a payload by the root of its tree and keeps the
tree. -/
theorem committed_built (answers : QueryImpl Family Id)
    (payload : SentOf I grounds entriesLabel) :
    (simulateQ answers ((prover I).commit entriesLabel payload)).run =
      ((built I (treeAnswers answers) payload).digest,
        built I (treeAnswers answers) payload) :=
  (congrArg Id.run (simulateQ_liftComp_restrict answers _)).trans
    (congrArg Id.run (simulateQ_map _ _ _))

/-- **The path of an entry, at the siblings presented of the tree of its payload, recomputes the
root.** -/
theorem built_path (answers : QueryImpl Prim Id) (payload : SentOf I grounds entriesLabel)
    (place : Fin length) :
    (simulateQ answers (pathRoot
      (writeValue I.formats 0 .nat ((show Fin length → Nat from payload.val) place))
      (siblings I (siblingsOf I (built I answers payload) place.val)) place.val)).run =
        (built I answers payload).digest := by
  rw [siblings_of, ← leaves_entry]
  exact (pathRoot_buildTree answers 2 (leaves I payload) place.val place.isLt).2

/-- The rules of the scheme's commitment, read at the payloads that the use commits. -/
noncomputable abbrev sent := sentRules I (groundsOf_only I uses) (rules I)

/-- **The prover opens the rules of the scheme's commitment**: at every answers of the hashes, the
check passes at its openings. -/
theorem opens : Opening.Opens (sent I) (prover I) := by
  intro answers items issued
  refine (separate I answers items).mpr fun occurrence member => ?_
  obtain ⟨label, payload, place, rfl⟩ := issued occurrence member
  obtain rfl := served_label payload.property
  refine (valid_iff I answers _ place _ _).mpr ?_
  have path : ∀ made, made = (simulateQ answers ((prover I).commit entriesLabel payload)).run →
      (simulateQ (treeAnswers answers) (pathRoot
        (writeValue I.formats 0 .nat ((show Fin length → Nat from payload.val) place.val))
        (siblings I (siblingsOf I made.2 (show Fin length from place.val).val))
        (show Fin length from place.val).val)).run = made.1 := by
    rintro _ rfl
    rw [committed_built]
    exact built_path I (treeAnswers answers) payload place.val
  exact path _ rfl

/-! ## The programs are the prover -/

/-- The leaves that the commit hashes are those of the tree of the payload. -/
theorem leaves_same (payload : SentOf I grounds entriesLabel) :
    leavesOf I 0 (entriesOf I payload) 2 = leaves I payload := by
  funext place
  have inside : place.val < length := place.isLt
  refine Eq.trans ?_ (leaves_entry I payload place).symm
  unfold leavesOf
  rw [show (entriesOf I payload)[place.val]? = some ((show Fin length → Nat from payload.val) place)
    from List.getElem?_ofFn.trans (dite_eq_left_of_eq_true (eq_true inside))]
  rfl

/-- The siblings read off the rows kept of a tree are those presented of the tree. -/
theorem siblings_kept (tree : DigestTree (Digest 1) 2) (place : Fin length) :
    siblingsIn I (keptRows I (rowsOf tree)) place.val = siblingsOf I tree place.val := by
  refine congrArg (fun (row : List (Digest 1)) (level : Fin 2) =>
    row[level.val]?.getD (fallback I 1)) ?_
  exact (congrArg (select (fallback I 1) · place.val)
    (listed_rows I _ (QuodLibrary.HashTree.complete tree))).trans
      (QuodLibrary.HashTree.selects (fallback I 1) tree place.val place.isLt)

/-- The root of a tree with its rows. -/
abbrev rooted {depth : Nat} (tree : DigestTree (Digest 1) depth) :
    Digest 1 × List (List (Digest 1)) := (tree.digest, rowsOf tree)

/-- The depth of the layout is two. -/
theorem layout_depth : layout.depth.eval [] [] = 2 := by decide +kernel

/-- **The commit under the tree's hashes gives the root and the rows of the tree of the payload**,
at fixed functions whose answers are the theory's. -/
theorem commit_built (answers : QueryImpl Prim Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : TreeAnswers I entries.key 1 (digestType 1) fixed answers)
    (payload : SentOf I grounds entriesLabel) :
    simulateQ (fixedAll I fixed) (commitPath (installed I) 0 layout [] (entriesOf I payload)) =
      some (rooted (built I answers payload)) := by
  refine (QuodLibrary.HashTree.fixed_commit same (installed I) 0 shaped []
    (entriesOf I payload) List.length_ofFn).trans (congrArg some ?_)
  have at_ : ∀ depth, depth = 2 → rooted (simulateQ answers (buildTree depth
      (leavesOf I 0 (entriesOf I payload) depth))).run = rooted (built I answers payload) := by
    rintro _ rfl
    exact congrArg (fun items => rooted (simulateQ answers (buildTree 2 items)).run)
      (leaves_same I payload)
  exact at_ _ layout_depth

/-- **The two programs are the prover**, with the tree kept as its rows, at fixed functions whose
answers are the theory's and that give nothing at an operation of the interaction. -/
theorem commits (answers : QueryImpl Family Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : TreeAnswers I entries.key 1 (digestType 1) fixed (treeAnswers answers))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Commits I grounds (programs I) (prover I) (keptAs I) fixed answers where
  quiet := quiet
  commit label payload := by
    obtain rfl := served_label payload.property
    refine (simulateQ_map _ _ _).trans
      ((congrArg (_ <$> ·) (commit_built I (treeAnswers answers) same payload)).trans ?_)
    exact congrArg (fun made : Digest 1 × DigestTree (Digest 1) 2 =>
      some (made.1, keptRows I (rowsOf made.2))) (committed_built I answers payload).symm
  present label payload kept place := by
    obtain rfl := served_label payload.property
    exact congrArg some (siblings_kept I kept place.val)

end

end QuodSchemes.OpenedEntry.Committed.Tree
