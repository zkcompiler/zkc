module

public import Demonstrandum.Theory.Provider.TreeKept
public import Demonstrandum.Theory.Provider.Referee

/-!
# Paths of the log, and the tree provider's check under the logged hash

Where the state of the hash keeps what it keeps (`TreeKept`), a path that the check verified
against a root noted is a path of the vector extracted at the root's log. This module proves
it, in three steps.

A path in the log (`PathLogged`): the log holds the query of the leaf and the query of every
node above it, up to a root. Under the invariant, the answers of the log are apart, so the
extraction finds exactly these queries; and a log that is closed under the children of its
nodes, and holds every entry that answers the root, holds the whole path, so the leaf extracted
at the position is the leaf of the path (`extractLeaves_of_logged`). The log of a root noted is
such a log (`extractLeaves_of_noted`).

A run of the check under the logged hash (`TreeRuns`): it adds queries to the log and notes
nothing (`TreeGrows`), one query for the leaf and one for each sibling of a path
(`TreeRuns.path_logged`). An opening that the check accepts has its path in the log afterwards
(`checkOpening_logged`), and so has every opening of every row where the provider's check gives
a table, within the queries of the bound of each label and the depth of each label opened
(`Provider.tree_check_logged`).

Together: a position that the table answers is answered at the leaf extracted at the log of
its root noted (`treeTable_agrees`), so the table breaks no commitment noted
(`Provider.tree_unbroken`). The roots noted are no input of the check: its result is the same
at any of them (`treeLogged_run'_seen`).

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Leaf Digest Plain Label : Type} {Position Reply : Label → Type}

/-! ## A path in the log -/

/-- The log holds the path of a leaf at a position with the digests of its siblings, from the
root down, up to a root: the query of the leaf, and the query of each node above it. An entry
of the log may be of any time: the order of the log is not read. -/
def PathLogged (log : QueryLog (TreeHash Leaf Digest)) (leaf : Leaf) :
    List Digest → Nat → Digest → Prop
  | [], _, root => ⟨.inl leaf, root⟩ ∈ log
  | sibling :: rest, position, root =>
    if position < 2 ^ rest.length then
      ∃ below, PathLogged log leaf rest position below ∧ ⟨.inr (below, sibling), root⟩ ∈ log
    else
      ∃ below, PathLogged log leaf rest (position - 2 ^ rest.length) below ∧
        ⟨.inr (sibling, below), root⟩ ∈ log

/-- A path in a log is a path in a log that holds it. -/
theorem PathLogged.mono {log wider : QueryLog (TreeHash Leaf Digest)} {leaf : Leaf}
    {siblings : List Digest} {position : Nat} {root : Digest}
    (logged : PathLogged log leaf siblings position root) (within : log ⊆ wider) :
    PathLogged wider leaf siblings position root := by
  induction siblings generalizing position root with
  | nil => exact within logged
  | cons sibling rest step =>
    rw [PathLogged] at logged ⊢
    split <;> rename_i below
    · rw [ite_eq_left below] at logged
      obtain ⟨digest, lower, member⟩ := logged
      exact ⟨digest, step lower, within member⟩
    · rw [ite_eq_right below] at logged
      obtain ⟨digest, lower, member⟩ := logged
      exact ⟨digest, step lower, within member⟩

/-- Under what the state keeps, a leaf that a part of the log hashed to a digest is the leaf
that the part gives for the digest: answers of the log are apart. -/
theorem leafOf_of_logged [DecidableEq Digest] {state : TreeState Leaf Digest Label}
    (kept : TreeKept state) {log : QueryLog (TreeHash Leaf Digest)} (within : log ⊆ state.2.1)
    {leaf : Leaf} {digest : Digest} (member : ⟨.inl leaf, digest⟩ ∈ log) :
    leafOf digest log = some leaf := by
  refine findSome?_of_agree _ _ _ _ member (by simp) ?_
  rintro ⟨asked, reply⟩ inLog
  by_cases same : (reply : Digest) = digest
  · have here : asked = .inl leaf := kept.apart _ (within inLog) _ (within member) same
    subst asked
    simp [same]
  · cases asked <;> simp [same]

/-- Under what the state keeps, two digests that a part of the log hashed to a digest are the
children that the part gives for the digest. -/
theorem nodeOf_of_logged [DecidableEq Digest] {state : TreeState Leaf Digest Label}
    (kept : TreeKept state) {log : QueryLog (TreeHash Leaf Digest)} (within : log ⊆ state.2.1)
    {left right digest : Digest} (member : ⟨.inr (left, right), digest⟩ ∈ log) :
    nodeOf digest log = some (left, right) := by
  refine findSome?_of_agree _ _ _ _ member (by simp) ?_
  rintro ⟨asked, reply⟩ inLog
  by_cases same : (reply : Digest) = digest
  · have here : asked = .inr (left, right) :=
      kept.apart _ (within inLog) _ (within member) same
    subst asked
    simp [same]
  · cases asked <;> simp [same]

/-- **A path of the whole log is a path of the vector extracted at a part.** Under what the
state keeps, at a part of the log that is closed under the children of its nodes and holds
every entry that answers the root, the leaf extracted at the position of a path in the whole
log up to the root is the leaf of the path. The part need not be a prefix of the log. -/
theorem extractLeaves_of_logged [DecidableEq Digest] [Inhabited Leaf]
    {state : TreeState Leaf Digest Label} (kept : TreeKept state)
    (log : QueryLog (TreeHash Leaf Digest)) (within : log ⊆ state.2.1)
    (closed : ∀ left right digest, ⟨.inr (left, right), digest⟩ ∈ log →
      ∀ entry ∈ state.2.1, entry.2 = left ∨ entry.2 = right → entry ∈ log)
    {leaf : Leaf} {siblings : List Digest} {position : Nat} {root : Digest}
    (inside : position < 2 ^ siblings.length)
    (logged : PathLogged state.2.1 leaf siblings position root)
    (rooted : ∀ entry ∈ state.2.1, entry.2 = root → entry ∈ log) :
    extractLeaves log siblings.length root ⟨position, inside⟩ = leaf := by
  induction siblings generalizing position root with
  | nil =>
    rw [PathLogged] at logged
    simp only [List.length_nil, extractLeaves,
      leafOf_of_logged kept within (rooted _ logged rfl), Option.getD_some]
  | cons sibling rest step =>
    rw [PathLogged] at logged
    simp only [List.length_cons] at inside ⊢
    rw [extractLeaves]
    split at logged
    · rename_i below
      obtain ⟨digest, lower, member⟩ := logged
      have inLog := rooted _ member rfl
      rw [nodeOf_of_logged kept within inLog]
      simpa only [joinHalves, dite_eq_left below] using step below lower
        (fun entry inState same => closed digest sibling root inLog entry inState (Or.inl same))
    · rename_i above
      obtain ⟨digest, lower, member⟩ := logged
      have inLog := rooted _ member rfl
      rw [nodeOf_of_logged kept within inLog]
      rw [Nat.pow_succ] at inside
      have upper : position - 2 ^ rest.length < 2 ^ rest.length := by omega
      simpa only [joinHalves, dite_eq_right above] using step upper lower
        (fun entry inState same => closed sibling digest root inLog entry inState (Or.inr same))

/-- **A path of the log up to a root noted is a path of the vector extracted at the root's
log.** What the state keeps makes the log of a root noted closed under children and under the
answers of the root. -/
theorem extractLeaves_of_noted [DecidableEq Digest] [Inhabited Leaf]
    {state : TreeState Leaf Digest Label} (kept : TreeKept state) {label : Label} {root : Digest}
    {log : QueryLog (TreeHash Leaf Digest)} (isNoted : (⟨label, root⟩, log) ∈ state.2.2)
    {leaf : Leaf} {siblings : List Digest} {position : Nat}
    (inside : position < 2 ^ siblings.length)
    (logged : PathLogged state.2.1 leaf siblings position root) :
    extractLeaves log siblings.length root ⟨position, inside⟩ = leaf :=
  extractLeaves_of_logged kept log (fun _ member => kept.within _ isNoted _ member)
    (fun left right _ inNode => kept.closed _ isNoted _ inNode left right rfl) inside logged
    (kept.rooted _ isNoted)

/-- An opened plain value has its path in the log: it reads as an opening of a position below
`2 ^ depth`, with `depth` siblings, whose path up to the root the log holds. -/
def OpeningLogged (format : OpeningFormat Plain Leaf Digest) (depth : Nat) (root : Digest)
    (plain : Plain) (log : QueryLog (TreeHash Leaf Digest)) : Prop :=
  ∃ opening, format.read plain = some opening ∧ opening.position < 2 ^ depth ∧
    opening.siblings.length = depth ∧
    PathLogged log opening.leaf opening.siblings opening.position root

/-- An opening with its path in a log has its path in a log that holds it. -/
theorem OpeningLogged.mono {format : OpeningFormat Plain Leaf Digest} {depth : Nat}
    {root : Digest} {plain : Plain} {log wider : QueryLog (TreeHash Leaf Digest)}
    (logged : OpeningLogged format depth root plain log) (within : log ⊆ wider) :
    OpeningLogged format depth root plain wider := by
  obtain ⟨opening, read, below, length, path⟩ := logged
  exact ⟨opening, read, below, length, path.mono within⟩

/-- Every opening of a row, a handle with the plain values opened at it, has its path in the
log, at the depth of the handle's label and up to its root. -/
def RowLogged (format : OpeningFormat Plain Leaf Digest)
    (layout : TreeLayout Label Position Reply Leaf) (row : ((_ : Label) × Digest) × List Plain)
    (log : QueryLog (TreeHash Leaf Digest)) : Prop :=
  ∀ plain ∈ row.2, OpeningLogged format (layout.depth row.1.1) row.1.2 plain log

/-- Lists opened of the lengths of the bounds of the handles' labels: each row has the bound of
its label. -/
theorem opened_length_of_shape {handles : Handles Label fun _ => Digest}
    {opened : List (List Plain)} {most : Label → Nat}
    (shape : opened.map List.length = handles.map fun handle => most handle.1) :
    ∀ row ∈ handles.zip opened, row.2.length = most row.1.1 := by
  induction handles generalizing opened with
  | nil => simp
  | cons handle rest step =>
    cases opened with
    | nil => simp at shape
    | cons plains others =>
      simp only [List.map_cons, List.cons.injEq] at shape
      intro row member
      rcases List.mem_cons.mp member with rfl | inside
      · exact shape.1
      · exact step shape.2 _ inside

/-! ## A run under the logged hash -/

/-- A state of the hash after another, in a run that asks the hash and notes nothing: the log
holds the earlier log, the roots noted are those noted, and at most `count` entries are
added. -/
structure TreeGrows (before after : TreeState Leaf Digest Label) (count : Nat) : Prop where
  /-- The log holds the earlier log. -/
  logged : before.2.1 ⊆ after.2.1
  /-- The roots noted are those noted before. -/
  seen : after.2.2 = before.2.2
  /-- At most `count` entries are added. -/
  bound : after.2.1.length ≤ before.2.1.length + count

/-- A state grows to itself, by any count. -/
theorem TreeGrows.refl (state : TreeState Leaf Digest Label) (count : Nat) :
    TreeGrows state state count :=
  ⟨fun _ member => member, rfl, Nat.le_add_right _ _⟩

/-- A state that grows by a count grows by a larger one. -/
theorem TreeGrows.mono {before after : TreeState Leaf Digest Label} {count more : Nat}
    (grows : TreeGrows before after count) (le : count ≤ more) : TreeGrows before after more :=
  ⟨grows.logged, grows.seen, grows.bound.trans (Nat.add_le_add_left le _)⟩

/-- States that grow one after another grow by the sum. -/
theorem TreeGrows.trans {before middle after : TreeState Leaf Digest Label} {count more : Nat}
    (first : TreeGrows before middle count) (second : TreeGrows middle after more) :
    TreeGrows before after (count + more) :=
  ⟨fun _ member => second.logged (first.logged member), second.seen.trans first.seen, by
    rw [← Nat.add_assoc]
    exact second.bound.trans (Nat.add_le_add_right first.bound _)⟩

section Runs

variable [DecidableEq Leaf] [DecidableEq Digest] [SampleableType Digest] {α β : Type}
  {before after : TreeState Leaf Digest Label}

/-- A program over the hash of the trees, run under the logged hash from a state, may give a
result and a state. -/
def TreeRuns (program : OracleComp (TreeHash Leaf Digest) α)
    (before : TreeState Leaf Digest Label) (result : α)
    (after : TreeState Leaf Digest Label) : Prop :=
  (result, after) ∈ support ((simulateQ (treeLogged Leaf Digest Label) program).run before)

/-- A run of one program and then another passes a result and a state of the first. -/
theorem TreeRuns.bind {program : OracleComp (TreeHash Leaf Digest) α}
    {next : α → OracleComp (TreeHash Leaf Digest) β} {result : β}
    (ran : TreeRuns (program >>= next) before result after) :
    ∃ value middle, TreeRuns program before value middle ∧
      TreeRuns (next value) middle result after := by
  simp only [TreeRuns, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at ran
  obtain ⟨⟨value, middle⟩, first, second⟩ := ran
  exact ⟨value, middle, first, second⟩

/-- A program that gives a value gives it and leaves the state as it was. -/
theorem TreeRuns.pure_eq {value result : α}
    (ran : TreeRuns (pure value) before result after) : result = value ∧ after = before := by
  simpa only [TreeRuns, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] using ran

/-- A query of the hash adds its entry to the log. -/
theorem TreeRuns.query_logged {asked : Leaf ⊕ Digest × Digest} {reply : Digest}
    (ran : TreeRuns (liftM ((TreeHash Leaf Digest).query asked)) before reply after) :
    TreeGrows before after 1 ∧ ⟨asked, reply⟩ ∈ after.2.1 := by
  simp only [TreeRuns, simulateQ_spec_query, treeLogged, CommitmentPackage.logged,
    StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at ran
  obtain ⟨⟨_, _⟩, _, rfl, rfl⟩ := ran
  exact ⟨⟨List.subset_append_left _ _, rfl, by simp⟩,
    List.mem_append_right _ List.mem_cons_self⟩

/-- **The root recomputed along a path leaves the path in the log**, with one query for the
leaf and one for each sibling. -/
theorem TreeRuns.path_logged {leaf : Leaf} {siblings : List Digest} {position : Nat}
    {root : Digest} (ran : TreeRuns (pathRoot leaf siblings position) before root after) :
    TreeGrows before after (siblings.length + 1) ∧
      PathLogged after.2.1 leaf siblings position root := by
  induction siblings generalizing position root after with
  | nil =>
    rw [pathRoot] at ran
    rw [PathLogged]
    exact ran.query_logged
  | cons sibling rest step =>
    rw [pathRoot] at ran
    rw [PathLogged, List.length_cons]
    split at ran <;> rename_i below
    · obtain ⟨digest, middle, lower, top⟩ := ran.bind
      obtain ⟨grows, logged⟩ := step lower
      obtain ⟨further, member⟩ := top.query_logged
      rw [ite_eq_left below]
      exact ⟨grows.trans further, digest, logged.mono further.logged, member⟩
    · obtain ⟨digest, middle, lower, top⟩ := ran.bind
      obtain ⟨grows, logged⟩ := step lower
      obtain ⟨further, member⟩ := top.query_logged
      rw [ite_eq_right below]
      exact ⟨grows.trans further, digest, logged.mono further.logged, member⟩

/-- A run of one program that may fail and then another: the first fails, and so does the run,
or the run passes a result and a state of the first. -/
theorem TreeRuns.some_bind {program : OptionT (OracleComp (TreeHash Leaf Digest)) α}
    {next : α → OptionT (OracleComp (TreeHash Leaf Digest)) β} {result : Option β}
    (ran : TreeRuns (program >>= next).run before result after) :
    (TreeRuns program.run before none after ∧ result = none) ∨
      ∃ value middle, TreeRuns program.run before (some value) middle ∧
        TreeRuns (next value).run middle result after := by
  simp only [OptionT.run_bind, Option.elimM] at ran
  obtain ⟨_ | value, middle, first, second⟩ := ran.bind
  · have ended : result = none ∧ after = middle := TreeRuns.pure_eq second
    exact .inl ⟨ended.2.symm ▸ first, ended.1⟩
  · exact .inr ⟨value, middle, first, second⟩

/-- **An opening that the check accepts has its path in the log**, and the check asks at most
one query more than the depth, whether it accepts or not. -/
theorem checkOpening_logged {format : OpeningFormat Plain Leaf Digest} {depth : Nat}
    {root : Digest} {plain : Plain} {result : Option PUnit}
    (ran : TreeRuns (checkOpening format depth root plain).run before result after) :
    TreeGrows before after (depth + 1) ∧
      (result = some ⟨⟩ → OpeningLogged format depth root plain after.2.1) := by
  unfold checkOpening at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := TreeRuns.pure_eq (value := none) ran
    exact ⟨TreeGrows.refl _ _, by simp⟩
  · rename_i opening read
    split at ran
    · rename_i valid
      rcases ran.some_bind with ⟨lost, _⟩ | ⟨computed, middle, first, rest⟩
      · rw [OptionT.run_lift] at lost
        obtain ⟨_, _, _, ended⟩ := lost.bind
        cases ended.pure_eq.1
      · rw [OptionT.run_lift] at first
        obtain ⟨digest, reached, path, ended⟩ := first.bind
        obtain ⟨same, rfl⟩ := ended.pure_eq
        cases same
        obtain ⟨grows, logged⟩ := path.path_logged
        rw [valid.2] at grows
        split at rest <;> rename_i equal
        · obtain ⟨rfl, rfl⟩ := TreeRuns.pure_eq (value := some (PUnit.unit : PUnit.{1})) rest
          exact ⟨grows, fun _ => ⟨opening, read, valid.1, valid.2, equal ▸ logged⟩⟩
        · obtain ⟨rfl, rfl⟩ := TreeRuns.pure_eq (value := none) rest
          exact ⟨grows, by simp⟩
    · obtain ⟨rfl, rfl⟩ := TreeRuns.pure_eq (value := none) ran
      exact ⟨TreeGrows.refl _ _, by simp⟩

/-- **Checks in turn that accept leave what each establishes of the log.** Where a check of an
item adds at most `count` entries and, accepting, establishes a property of the item at the
log that a longer log keeps, the checks of a list in turn, which stop at the first that does
not accept, add at most `count` for each item, and where all accept the property holds of
every item at the last log. -/
theorem TreeRuns.forM_logged {Item : Type} (items : List Item)
    (test : Item → OptionT (OracleComp (TreeHash Leaf Digest)) PUnit)
    (holds : Item → QueryLog (TreeHash Leaf Digest) → Prop) (count : Nat)
    (stable : ∀ item log wider, holds item log → log ⊆ wider → holds item wider)
    (each : ∀ item ∈ items, ∀ (start stop : TreeState Leaf Digest Label) result,
      TreeRuns (test item).run start result stop →
        TreeGrows start stop count ∧ (result = some ⟨⟩ → holds item stop.2.1))
    {result : Option PUnit} (ran : TreeRuns (items.forM test).run before result after) :
    TreeGrows before after (items.length * count) ∧
      (result = some ⟨⟩ → ∀ item ∈ items, holds item after.2.1) := by
  induction items generalizing before with
  | nil =>
    obtain ⟨_, rfl⟩ := TreeRuns.pure_eq (value := some (PUnit.unit : PUnit.{1})) ran
    exact ⟨TreeGrows.refl _ _, by simp⟩
  | cons item rest step =>
    simp only [List.forM] at ran
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rcases ran.some_bind with ⟨lost, rfl⟩ | ⟨⟨⟩, middle, first, later⟩
    · exact ⟨(each item List.mem_cons_self _ _ _ lost).1.mono (Nat.le_add_right _ _), by simp⟩
    · obtain ⟨grows, here⟩ := each item List.mem_cons_self _ _ _ first
      obtain ⟨further, there⟩ :=
        step (fun other member => each other (List.mem_cons_of_mem _ member)) later
      refine ⟨grows.trans further, fun accepted other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact stable _ _ _ (here rfl) further.logged
      · exact there accepted other inside

/-- **The tree provider's check leaves every opening of every row in the log.** At lists
opened of the lengths of the bounds, with at most `width` openings of each label and depth at
most `height` at each label that is opened at all, the check adds at most
`handles.length * width * (height + 1)` entries to the log and notes nothing, whether it gives
a table or not; and a table that it gives is the table of the openings, with the path of every
opening of every row in the log. -/
theorem Provider.tree_check_logged [DecidableEq Label] [Inhabited Leaf] {CoinType : Type}
    {Coin : CoinType → Type} (format : OpeningFormat Plain Leaf Digest)
    (layout : TreeLayout Label Position Reply Leaf) (handles : Handles Label fun _ => Digest)
    (opened : List (List Plain)) (most : Label → Nat) (width height : Nat)
    (narrow : ∀ label, most label ≤ width)
    (shallow : ∀ label, 0 < most label → layout.depth label ≤ height)
    (shape : opened.map List.length = handles.map fun handle => most handle.1)
    {result : Option (AnswerTable Label (fun _ => Digest) Position Reply)}
    (ran : TreeRuns ((Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).check
      handles opened).run before result after) :
    TreeGrows before after (handles.length * width * (height + 1)) ∧
      ∀ table, result = some table → table = treeTable format layout handles opened ∧
        ∀ row ∈ handles.zip opened, RowLogged format layout row after.2.1 := by
  have length : opened.length = handles.length := by
    simpa using congrArg List.length shape
  simp only [length, ite_true] at ran
  have rows : ∀ verdict stop, TreeRuns ((handles.zip opened).forM fun row =>
      row.2.forM (checkOpening format (layout.depth row.1.1) row.1.2)).run before verdict stop →
      TreeGrows before stop (handles.length * width * (height + 1)) ∧
        (verdict = some ⟨⟩ → ∀ row ∈ handles.zip opened, RowLogged format layout row stop.2.1) := by
    intro verdict stop checked
    rw [Nat.mul_assoc, ← show (handles.zip opened).length = handles.length by simp [length]]
    refine TreeRuns.forM_logged _ _ _ _ ?_ ?_ checked
    · intro row log wider logged within plain member
      exact (logged plain member).mono within
    intro row member start reached accepted checkedRow
    have size := opened_length_of_shape shape row member
    have one : TreeGrows start reached (row.2.length * (height + 1)) ∧
        (accepted = some ⟨⟩ → RowLogged format layout row reached.2.1) := by
      refine TreeRuns.forM_logged row.2 _
        (fun plain log => OpeningLogged format (layout.depth row.1.1) row.1.2 plain log) _
        (fun _ _ _ logged within => logged.mono within) ?_ checkedRow
      intro plain inRow earlier later one checkedOne
      obtain ⟨grows, logged⟩ := checkOpening_logged checkedOne
      have positive := List.length_pos_of_mem inRow
      rw [size] at positive
      exact ⟨grows.mono (Nat.succ_le_succ (shallow _ positive)), logged⟩
    exact ⟨one.1.mono (Nat.mul_le_mul_right _ (size.le.trans (narrow _))), one.2⟩
  rcases ran.some_bind with ⟨lost, rfl⟩ | ⟨⟨⟩, middle, checked, ended⟩
  · exact ⟨(rows _ _ lost).1, by simp⟩
  · obtain ⟨rfl, rfl⟩ :=
      TreeRuns.pure_eq (value := some (treeTable format layout handles opened)) ended
    obtain ⟨grows, logged⟩ := rows _ _ checked
    exact ⟨grows, fun table same => ⟨(Option.some.inj same).symm, logged rfl⟩⟩

end Runs

/-! ## The table agrees with the roots noted -/

section Agreement

variable [DecidableEq Digest] [DecidableEq Label] {state : TreeState Leaf Digest Label}
  {format : OpeningFormat Plain Leaf Digest} {layout : TreeLayout Label Position Reply Leaf}

/-- A handle noted has its log among the roots noted. -/
theorem treeSeen_logOf_note_mem (log : QueryLog (TreeHash Leaf Digest))
    (seen : Seen (TreeHash Leaf Digest) Label fun _ => Digest)
    (handles : Handles Label fun _ => Digest) {handle : (_ : Label) × Digest}
    (member : handle ∈ handles) :
    (handle, (seen.note log handles).logOf handle) ∈ seen.note log handles := by
  have found := Seen.lookup_note_of_mem log seen handles member
  rw [Seen.logOf, found, Option.getD_some]
  obtain ⟨earlier, later, split, _⟩ := List.lookup_eq_some_iff.mp found
  rw [split]
  exact List.mem_append_right _ List.mem_cons_self

/-- A position that the table of the openings answers is answered at an opening of its row: at
the position of the vector, with as many siblings as the depth of the label, and with its path
in the log where the path of every opening of every row is. -/
theorem treeTable_opened {handles : Handles Label fun _ => Digest} {opened : List (List Plain)}
    {label : Label} {root : Digest} {position : Position label} {reply : Reply label}
    (answered : treeTable format layout handles opened label root position = some reply)
    (rows : ∀ row ∈ handles.zip opened, RowLogged format layout row state.2.1) :
    ∃ opening : TreeOpening Leaf Digest,
      opening.position = (layout.index label position).val ∧
      opening.siblings.length = layout.depth label ∧
      PathLogged state.2.1 opening.leaf opening.siblings opening.position root ∧
      layout.reply label position opening.leaf = reply := by
  unfold treeTable at answered
  obtain ⟨leaf, found, same⟩ := Option.map_eq_some_iff.mp answered
  obtain ⟨⟨handle, plains⟩, member, hit⟩ := List.exists_of_findSome?_eq_some found
  simp only [Option.ite_none_right_eq_some] at hit
  obtain ⟨rfl, atPosition⟩ := hit
  unfold leafOpened at atPosition
  obtain ⟨plain, inRow, read⟩ := List.exists_of_findSome?_eq_some atPosition
  obtain ⟨opening, decoded, _, length, logged⟩ := rows _ member plain inRow
  simp only [decoded, Option.bind_some, Option.ite_none_right_eq_some,
    Option.some.injEq] at read
  exact ⟨opening, read.1, length, logged, read.2 ▸ same⟩

variable [Inhabited Leaf]

/-- **The table answers at the vector extracted.** Under what the state keeps, a position that
the table of the openings answers at a root noted is answered as the layout reads the vector
extracted at the root's log, where the path of every opening of every row is in the log. -/
theorem treeTable_agrees (kept : TreeKept state) {handles : Handles Label fun _ => Digest}
    {opened : List (List Plain)} {label : Label} {root : Digest} {position : Position label}
    {reply : Reply label} {log : QueryLog (TreeHash Leaf Digest)}
    (isNoted : (⟨label, root⟩, log) ∈ state.2.2)
    (answered : treeTable format layout handles opened label root position = some reply)
    (rows : ∀ row ∈ handles.zip opened, RowLogged format layout row state.2.1) :
    reply = layout.reply label position
      (extractLeaves log (layout.depth label) root (layout.index label position)) := by
  obtain ⟨opening, atPosition, length, logged, rfl⟩ :=
    treeTable_opened (state := state) answered rows
  rw [atPosition] at logged
  have extracted (depth : Nat) (index : Fin (2 ^ depth))
      (same : opening.siblings.length = depth)
      (path : PathLogged state.2.1 opening.leaf opening.siblings index.val root) :
      extractLeaves log depth root index = opening.leaf := by
    subst depth
    exact extractLeaves_of_noted kept isNoted index.isLt path
  rw [extracted _ _ length logged]

/-- **The table of the openings breaks no commitment noted.** Under what the state keeps, where
each handle is noted with its log and the path of every opening of every row is in the log, no
position that the table answers differs from the vector extracted. -/
theorem Provider.tree_unbroken {CoinType : Type} {Coin : CoinType → Type}
    {handles : Handles Label fun _ => Digest} {opened : List (List Plain)}
    (kept : TreeKept state)
    (noted : ∀ handle ∈ handles, (handle, state.2.2.logOf handle) ∈ state.2.2)
    (rows : ∀ row ∈ handles.zip opened, RowLogged format layout row state.2.1) :
    ¬ (Provider.tree format layout (CoinType := CoinType) (Coin := Coin)).Broken handles
      state.2.2 [treeTable format layout handles opened] := by
  rintro (⟨table, member, ⟨label, root⟩, inside, extract, holding, position, reply, answered,
    differs⟩ | ⟨handle, _, impossible, _⟩)
  · have same := List.mem_singleton.mp member
    subst table
    change Holding.extracts (fun root log => extractLeaves log (layout.depth label) root) =
      Holding.extracts extract at holding
    cases holding
    exact differs (treeTable_agrees kept (noted _ inside) answered rows)
  · cases impossible

end Agreement

/-- **The roots noted are no input of a run under the logged hash.** A program over the hash,
run from a state, gives its result as it does from the state with other roots noted: the
logged hash reads the cache and writes the cache and the log. -/
theorem treeLogged_run'_seen [DecidableEq Leaf] [DecidableEq Digest] [SampleableType Digest]
    {α : Type} (program : OracleComp (TreeHash Leaf Digest) α)
    (seen : Seen (TreeHash Leaf Digest) Label fun _ => Digest)
    (start : TreeState Leaf Digest Label) :
    (simulateQ (treeLogged Leaf Digest Label) program).run' start =
      (simulateQ (treeLogged Leaf Digest Label) program).run' (start.1, start.2.1, seen) := by
  let renote : TreeState Leaf Digest Label → TreeState Leaf Digest Label :=
    fun state => (state.1, state.2.1, seen)
  have every : AllQueriesSatisfy program (fun _ => True) := by
    induction program using OracleComp.inductionOn with
    | pure value => exact (allQueriesSatisfy_def _ _).mpr (isQueryBound_pure _ _ _ _)
    | query_bind asked next step =>
      exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨trivial, step⟩
  have commutes : ∀ asked, True → ∀ state,
      Prod.map id renote <$> (treeLogged Leaf Digest Label asked).run state =
        (treeLogged Leaf Digest Label asked).run (renote state) := by
    rintro asked _ ⟨cache, log, noted⟩
    simp only [renote, treeLogged, CommitmentPackage.logged, StateT.run_mk, map_bind, map_pure,
      Prod.map]
    rfl
  have mapped := every.map_run_simulateQ_eq_of_query_map_eq renote commutes start
  simp only [StateT.run'_eq]
  change _ = Prod.fst <$> (simulateQ (treeLogged Leaf Digest Label) program).run (renote start)
  rw [← mapped, Functor.map_map]
  rfl

end

end Demonstrandum
