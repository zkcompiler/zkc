module

public import QuodLibraryTests.HashTree.Programs
public import QuodLibrary.HashTree.Present
public import QuodLibrary.HashTree.Levels

/-! The code of the tree meets what a commitment owes at the stage, on both sides. Its check at the
setup is the test `test` (`shares`), since the theory's check of a path is `compareAt`
(`localCheck`). Its commit and present are the two programs (`commitShares`), since the commit's
path is `make` (`makeAt`) and the present at the rows of a tree gives its siblings (`presents`). The
present at rows of naturals that are not digests gives no value at the test functions
(`wrongDigest`). In `Outside`, a kind whose length is two to a natural that the kind does not take
has a layout whose sizes are not in scope (`outside`), and its check, commit and present give no
value at the test functions (`check`, `commit`, `present`). -/

@[expose] public section

/-! ## The verifier share and size premises at the installed tree -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.HashTree (shape? code checkBody space Scoped checkPath)

/-- The layout of the stage's kind of vectors of three. -/
abbrev sizes := Run.layout

/-- The layout of the stage's kind is `sizes`. -/
theorem shaped : shape? Run.kind = some sizes := rfl

/-- The sizes of the layout are in scope at no naturals. -/
theorem scope : Scoped sizes [] := ⟨rfl, rfl, rfl⟩

/-- The vocabulary of the stage holds the vocabulary of the tree's code at the stage's kind. -/
theorem holding : (jointAt 3).holds (code vectorUse 0 1 [] Run.kind sizes).vocabulary = true := by
  decide +kernel

/-- The stage's kind takes no natural. -/
theorem counted : ([] : List Nat).length = Run.kind.statics.naturals := rfl

/-- The theory's check of a path at a root, a position, a reply and two siblings is `compareAt`
there. -/
theorem localCheck (c : Word) (p : Fin 3) (r : Nat) (e : Siblings) :
    checkPath tree_installed 0 c p.val (item := .nat) r [e 0, e 1] =
      compareAt c p r e := by
  fin_cases p <;> kernel_rfl

/-- Two siblings in evidence are written as two digests are said. -/
theorem saidPair (e : Siblings) :
    encode J.carrier (g.evidence served) e = tree_packs.sequence (List.ofFn e) :=
  tree_packs.sequence_ofFn (count := 2) e

/-- **The check of the tree is the test**: at the use of the tree and its setup, the code's check at
an occurrence is `test`. -/
theorem shares : ∀ entry ∈ withSetups J (uses := Run.uses) setups,
    CheckShare J g test entry.1 entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  rintro ⟨l, c, ⟨p, ok⟩, r, e⟩ _
  obtain rfl := at_served c
  change Fin 3 at p
  refine (congrArg (fun evidence => evalBody J (QuodLibrary.HashTree.emptyEnv J) []
    ((QuodLibrary.HashTree.checkCode vectorUse 0 1 Run.kind.answer sizes (V := Nat) 1 2 3 4).body 5)
      [] [evidence, encode J.carrier .nat r, .nat p.val, tree_packs.written c, .tuple []])
        (saidPair e)).trans ?_
  refine (checkBody scope shaped tree_installed tree_packs 0 c p.val p.isLt r e).trans ?_
  exact congrArg (fun comp : Process J Bool => Val.bool <$> comp) (localCheck c p r e)

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## Presenting any two retained rows at an admitted position -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.HashTree (presentBody writtenRows complete selects sequence)

/-- The tree of the rows `k`: the root zero, the nodes of the second row and the leaves of the
first. -/
def shapedTree (k : Rows) := built (fun _ => 0) (second k 0) (second k 1)
  (first k 0) (first k 1) (first k 2) (first k 3)

/-- Rows written as a value are the rows of `shapedTree`, written. -/
theorem allRows (k : Rows) :
    encode J.carrier (keeps served) k = writtenRows (width := 1) J (rowsOf (shapedTree k)) := by
  kernel_rfl

/-- The code's present at the setup, a payload, written rows and a position gives the siblings read
off the rows, written. -/
theorem presents (payload : Val J.carrier) (k : Rows) (p : Fin 3) :
    meaning J (QuodLibrary.HashTree.committing vectorUse 0 1 [] Run.kind sizes).present []
        [.tuple [], payload, encode J.carrier (keeps served) k, .nat p.val] =
      pure (encode J.carrier (g.evidence served) (siblings k p)) := by
  rw [allRows]
  have presented := QuodLibrary.HashTree.presentMeaning (I := J) tree_packs scope shaped
    (width := 1) (types := []) holding counted 0 payload (shapedTree k) p.val p.isLt
  refine presented.trans ?_
  fin_cases p <;> kernel_rfl

/-- The same shapes, with naturals stored instead of one-byte digests. -/
def raw : DigestTree Nat 2 :=
  .node 0 (.node 1 (.leaf 3) (.leaf 4)) (.node 2 (.leaf 5) (.leaf 6))

/-- At the rows of `raw`, written as naturals, the code's present gives no value at the test
functions. -/
theorem wrongDigest :
    simulateQ (fixedAll J fixed)
      (meaning J (QuodLibrary.HashTree.committing vectorUse 0 1 [] Run.kind sizes).present []
        [.tuple [], .tuple [], .sequence ((rowsOf raw).map fun row =>
          .sequence (row.map Val.nat).toArray).toArray, .nat 0]) = none := by kernel_rfl

/-- The siblings of `raw` at the position zero, the second first, are four and two. -/
theorem typedSiblings : (raw.siblings 0).reverse = [4, 2] := rfl

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## Both shares at the actual commitment package -/

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.HashTree (commitBody commitPath commitOutput)

/-- A root and rows as the commit's output in the universal form. -/
def out (r : Word × Rows) : Val J.carrier :=
  .tuple [encode J.carrier (g.com served) r.1, encode J.carrier (keeps served) r.2]

/-- The commit's path at the three entries of a vector, output, is `make` at the vector, output. -/
theorem makeAt (v : Vector) :
    commitOutput tree_packs <$> commitPath tree_installed 0 sizes []
        (t := .nat) [v 0,v 1,v 2] = out <$> make v := by
  kernel_rfl

/-- **The commit and the present of the tree are the two programs**: at the use of the tree and its
setup, each is the program's, on encoded values. -/
theorem commitShares : ∀ entry ∈ withSetups J (uses := Run.uses) setups,
    CommitShare J g programs ⟨entry.1, Run.runs entry.1⟩ entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  constructor
  · intro l y _
    obtain rfl := sent_label y
    let v : Vector := y.val
    exact (commitBody scope shaped tree_installed tree_packs 0 [v 0, v 1, v 2] rfl).trans
      (makeAt v)
  · intro l y k p _
    obtain rfl := sent_label y
    exact presents (encode J.carrier (served.payload (jointAt 3)) y.val) k p.val

end QuodLibraryTests.Commitment.Premises.Tree

/-! ## A shape with a free natural gives a fault in each body -/

namespace QuodLibraryTests.Commitment.Premises.Outside

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibrary.HashTree (shape? code committing Scoped)

/-- The declaration takes zero naturals. The exponent reads its missing first one. -/
def size : Size := .mk [.mk 1 [] (.parameter 0)]

/-- The stage's kind with a payload of naturals of the length `size`, and an index below `size`. -/
def kind : KindDecl := { Run.kind with
  payload := .sequence .nat size
  index := .bounded size, readArgs := ⟨[size], [.nat]⟩ }

/-- The layout of `kind`. -/
def layout := (shape? kind).get (by decide +kernel)
/-- The tree's code at `kind` and `layout`. -/
def text := code vectorUse 0 1 [] kind layout
/-- What a prover runs of the tree at `kind` and `layout`. -/
def run := committing vectorUse 0 1 [] kind layout

/-- The layout of `kind` is `layout`. -/
theorem shaped : shape? kind = some layout := rfl
/-- The kind `kind` takes no natural. -/
theorem counted : ([] : List Nat).length = kind.statics.naturals := rfl
/-- The vocabulary of the stage holds the vocabulary of `text`. -/
theorem held : (jointAt 3).holds text.vocabulary = true := by decide +kernel
/-- At no naturals the length of the layout is one and its depth is zero. -/
theorem lengths : layout.length.eval [] [] = 1 ∧ layout.depth.eval [] [] = 0 := by decide +kernel
/-- The sizes of the layout are not in scope at no naturals: its length names a natural that is not
given. -/
theorem outside : ¬Scoped layout [] := fun s => Bool.false_ne_true s.length
/-- The fixed functions at the test functions are the theory's answers. -/
theorem functions : TreeAnswers J vectorUse 1 (Digest.digestType 1) Tree.fixed Tree.functions :=
  Tree.agrees _

/-- The digest of the byte zero. -/
abbrev zero : Word := fun _ => 0

/-- At the test functions, the check of `text` at the root `zero`, the position zero, the answer
seven and no siblings gives no value. -/
theorem check : simulateQ (fixedAll J Tree.fixed) (meaning J text.check []
    [.tuple [], tree_packs.written zero, .nat 0, .nat 7, .sequence #[]]) = none :=
  by kernel_rfl

/-- At the test functions, the commit of `run` at the one entry seven gives no value. -/
theorem commit : simulateQ (fixedAll J Tree.fixed) (meaning J run.commit []
    [.tuple [], .sequence #[.nat 7]]) = none := by kernel_rfl

/-- At the test functions, the present of `run` at the one entry seven, no rows and the position
zero gives no value. -/
theorem present : simulateQ (fixedAll J Tree.fixed) (meaning J run.present []
    [.tuple [], .sequence #[.nat 7], .sequence #[], .nat 0]) = none := by kernel_rfl

/-- The empty sequence returned under the fixed functions is a value: its simulation is not
`none`. -/
theorem required :
    simulateQ (fixedAll J Tree.fixed) (pure (Val.sequence #[] : Val J.carrier)) ≠ none :=
  by simp

end QuodLibraryTests.Commitment.Premises.Outside

end
