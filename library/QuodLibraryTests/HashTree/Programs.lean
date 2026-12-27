module

public import QuodLibraryTests.HashTree.At

/-! The two programs of the tree at the stage and its test, as code at operations. The commit
(`make`) hashes the three entries and the empty leaf, the two pairs of leaves and the pair of nodes
above them, and gives the root and the rows (`rows`); the present reads the siblings off the rows
(`siblings`). At the fixed functions at any answers of the tree's primitive, these programs are the
theory's prover (`commitsAt`), and so at the test functions (`commits`). The test of an occurrence
(`test`) compares the root with the root recomputed from the reply and the siblings (`compareAt`).
At any answers it decides that the theory's path recomputes the root (`criterion`, `testsAt`), and
so at the test functions it decides `valid` (`tests`). -/

@[expose] public section

/-! ## Rows, paths and fixed functions for the three programs -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The types of what a prover keeps of the tree. -/
abbrev keeps : OracleLabel → GroundTy := keptOf Run.uses Run.runs

/-- What the prover keeps at the label served: the rows of the tree, the leaves first. -/
abbrev Rows := KeptOf J keeps served

/-- The rows of the leaves `a`, `b`, `c` and `d` and of the nodes `x` and `y` above them. -/
def rows (a b c d x y : Word) : Rows := by
  intro level
  change Fin 2 at level
  induction level using Fin.cases with
  | zero => exact ![a,b,c,d]
  | succ i =>
    induction i using Fin.cases with
    | zero => exact ![x,y]
    | succ j => exact Fin.elim0 j

/-- The row of the four leaves. -/
def first (k : Rows) : Fin 4 → Word := k (0 : Fin 2)
/-- The row of the two nodes above the leaves. -/
def second (k : Rows) : Fin 2 → Word := k (1 : Fin 2)

/-- The siblings at a position, read off the rows, the leaf's first: the other leaf of its pair, and
the other node. -/
def siblings (k : Rows) (p : Fin 3) : Siblings := ![
  if p.val = 0 then first k 1 else if p.val = 1 then first k 0 else first k 3,
  if p.val < 2 then second k 1 else second k 0]

/-- The rows of a tree: its four leaves and its two nodes below the root. -/
def retained : Full → Rows
  | .node _ (.node x (.leaf a) (.leaf b)) (.node y (.leaf c) (.leaf d)) => rows a b c d x y

/-- What `prover` keeps at a served label, as the rows of the tree. -/
def keptAs (l : OracleLabel) (h : g.serves l = true) (k : prover.Kept l) : KeptOf J keeps l := by
  obtain rfl := only_served Run.uses One.one h
  exact retained k

/-- The siblings read off the rows of a tree are its siblings, the leaf's first. -/
theorem retrieved (tree : Full) (p : Fin 3) :
    siblings (retained tree) p = wireSiblings tree p := by
  induction tree using all_trees
  funext i
  fin_cases p <;> fin_cases i <;> kernel_rfl

/-- The bytes of a natural in the stage's format. -/
def bytes (n : Nat) : ByteArray := ⟨(encoding.put () n).toArray⟩

/-- The commit at a vector: the hashes of the leaves of its three entries and of the empty leaf, of
the two pairs of leaves and of the pair of nodes above them; then the root and the rows. -/
def make (v : Vector) : Process J (Word × Rows) := do
  let a ← perform (leaf (bytes (v 0)))
  let b ← perform (leaf (bytes (v 1)))
  let c ← perform (leaf (bytes (v 2)))
  let d ← perform (leaf ⟨#[]⟩)
  let x ← perform (node a b)
  let y ← perform (node c d)
  let root ← perform (node x y)
  pure (root, rows a b c d x y)

/-- The two programs of the tree: the commit is `make`, and the present reads the siblings off the
rows. -/
def programs : Programs J g keeps where
  commit l y := by
    obtain rfl := sent_label y
    exact make y.val
  present l y k p := by
    obtain rfl := sent_label y
    exact pure (siblings k p.val)

/-- Whether two digests are equal, by the interpretation's equality of values. -/
def sameDigest (a b : Word) : Bool :=
  @decide (a = b) (El.decEq J.carrier J.equal (Digest.digestType 1) a b)

/-- Whether a root is the root recomputed at a position from an answer and two siblings: the hash of
the leaf of the answer's bytes, then of a node with the first sibling and of a node with the second,
each sibling on the side that the position gives. -/
def compareAt (root : Word) (p : Fin 3) (answer : Nat) (e : Siblings) : Process J Bool := do
  let low ← perform (leaf (bytes answer))
  let mid ← if p.val = 1 then perform (node (e 0) low) else perform (node low (e 0))
  let top ← if p.val < 2 then perform (node mid (e 1)) else perform (node (e 1) mid)
  pure (sameDigest top root)

/-- The test of an occurrence: `compareAt` at its commitment, the index of its position, its reply
and its evidence. -/
def test (a : Item) : Process J Bool := by
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  exact compareAt c p.val r e

/-- Under the fixed functions at `f`, the commit at a vector gives the root of the tree that
`baseProver` commits at `f`, and the tree's rows. -/
theorem follows (f : QueryImpl prim Id) (v : Vector) :
    simulateQ (fixedAll J (fixedAt f)) (make v) =
      let t := (simulateQ f (baseProver.commit () v)).run
      some (t.1, retained t.2) := by
  unfold make
  simp only [simulateQ_bind, simulateQ_pure]
  kernel_rfl

/-- **The programs are the theory's prover** at the fixed functions at any answers of the tree's
primitive. -/
theorem commitsAt (f : QueryImpl prim Id) :
    Commits J g programs prover keptAs (fixedAt f) (extend f) where
  quiet := quiet f
  commit l y := by
    obtain rfl := sent_label y
    dsimp only [programs, prover, keptAs]
    erw [simulateQ_liftComp_restrict]
    exact follows f y.val
  present l y k p := by
    obtain rfl := sent_label y
    exact congrArg some (retrieved k p.val)

/-- The programs are the theory's prover at the test functions. -/
theorem commits : Commits J g programs prover keptAs fixed worldAt := commitsAt functions

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## What the local check decides at arbitrary fixed hash functions -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

variable (f : QueryImpl prim Id)

/-- The root that the theory's path recomputes at `f` from the bytes of a reply and two siblings,
the second first, at a position. -/
def recomputed (p : Fin 3) (r : Nat) (e : Siblings) : Word :=
  (simulateQ f (pathRoot (encoding.put () r) (reversePair e) p.val)).run

/-- Settled at the fixed functions, `compareAt` gives whether the recomputed root is the root. -/
theorem recomputes (root : Word) (p : Fin 3) (r : Nat) (e : Siblings) :
    simulateQ (settling J (fixedAt f)) (compareAt root p r e) =
      pure (sameDigest (recomputed f p r e) root) := by
  fin_cases p <;> kernel_rfl

/-- An occurrence at the label served is valid at the answers exactly where the recomputed root is
its commitment. -/
theorem criterion (root : Word) (p : Fin 3) (r : Nat) (e : Siblings) :
    valid (extend f) ⟨served, root, address p, r, e⟩ ↔ recomputed f p r e = root := by
  change (simulateQ f (checkOpening (OpeningFormat.self (List UInt8) Word)
    2 root ⟨p.val, encoding.put () r, reversePair e⟩).run).run = some ⟨⟩ ↔ _
  have small : p.val < 2 ^ 2 := lt_trans p.isLt (by decide)
  have length : (reversePair e).length = 2 := rfl
  simp only [checkOpening, OpeningFormat.self, small, length, and_self, ↓reduceIte,
    OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind, Option.elim_some,
    simulateQ_bind, Id.run_bind]
  unfold recomputed
  split <;> simp_all

/-- **The test decides validity** at the fixed functions at any answers of the tree's primitive. -/
theorem testsAt : Tests J g test (fixedAt f) (valid (extend f)) := by
  rintro ⟨l, c, p, r, e⟩
  obtain rfl := at_served c
  have eq (root : Word) (index : Fin 3) (answer : Nat) (proof : Siblings) :
      sameDigest (recomputed f index answer proof) root =
        decide (valid (extend f) ⟨served, root, address index, answer, proof⟩) := by
    apply Bool.eq_iff_iff.mpr
    unfold sameDigest
    simp only [decide_eq_true_eq, criterion]
    exact @decide_eq_true_iff _ (El.decEq J.carrier J.equal (Digest.digestType 1) _ _)
  exact (recomputes f c p.val r e).trans (congrArg pure (eq c p.val r e))

/-- The test decides validity at the test functions. -/
theorem tests : Tests J g test fixed (valid worldAt) := testsAt functions


end QuodLibraryTests.Commitment.Premises.Tree

end
