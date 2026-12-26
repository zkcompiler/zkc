module

public import QuodLibraryTests.Transport.Opening.Folding.Shares
public import QuodLibrary.HashTree.Programs
public import QuodLibrary.HashTree.Asked
public import QuodLibraryTests.Support.VectorStage

/-! The tree at every label, at the matrix of the folding description: a kind with two naturals, an
exponent and a count of rows. The use of the matrix's tree, alone, serves every label of the kind
(`serves`), with the sizes of its layout in scope at every list of two naturals (`scope`). At fixed
functions that answer the two hashes by the tree's port (`fixed`), which are the theory's answers
at a digest of one byte (`same`), the four laws hold at every list of naturals: the test that the
code gives decides the condition of an occurrence, the game of the commitment is bounded by the
loss of the hash, the theory's prover opens the rules, and the two programs that the code gives are
that prover. The tariff of an opening is one more than the depth at the label's naturals.

Controls: beside the flat hash of a layer the tree's use is not alone; the tree serves the use of
the flat hash at no key, profile, width, types or layout; it serves no use at an interpretation
whose formats read nothing; fixed functions that answer nothing are not the theory's answers. -/

namespace QuodLibraryTests.HashTree.Matrix

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibraryTests.Transport.Opening.Folding
open QuodLibrary.HashTree.Serves (Family treeAnswers)

@[expose] public section

/-- The use of the matrix's tree. -/
def use : Use := ⟨matrix, HashTree.code matrix.key 0 1 [] matrix layout⟩

/-- The use of the matrix's tree serves the labels of its kind. -/
theorem serves : Serves J use matrix.key 0 1 [] layout where
  declared := by decide +kernel
  shaped := (Option.some_get _).symm
  coded := rfl
  readsBack := SuppliedType.formats_readsBack [] 0

theorem holds : vocabulary.holds (space matrix.key 1 []) = true := by decide +kernel

theorem scope (label : Served [use] use) : Scoped layout label.val.naturals := by
  have count := label.facts.2.2
  constructor <;> rw [count] <;> decide +kernel

def setups : SetupsOf J [use] := ((), ())

theorem apart : ([use].map (·.kind.key)).Nodup := List.nodup_singleton _

theorem inside : (use, Val.tuple []) ∈ withSetups J setups := List.mem_singleton.mpr rfl

theorem leafFound : vocabulary.operationInScope? (leafHash matrix.key 1).key =
    some (leafHash matrix.key 1) := by decide +kernel

theorem nodeFound : vocabulary.operationInScope? (nodeHash matrix.key 1).key =
    some (nodeHash matrix.key 1) := by decide +kernel

theorem keysApart : (leafHash matrix.key 1).key ≠ (nodeHash matrix.key 1).key := by decide +kernel

theorem outside : ∀ key ∈ hashKeys matrix.key 1, Core.isInteraction key = false := by
  decide +kernel

/-- The fixed functions of answers of the hashes. -/
noncomputable def fixed (answers : QueryImpl (Family 1) Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  portAnswers J leafFound nodeFound (treeAnswers answers) operation

theorem same (answers : QueryImpl (Family 1) Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) (treeAnswers answers)) :=
  portAnswers_same J leafFound nodeFound (installed (types := []) holds) keysApart _

theorem quiet (answers : QueryImpl (Family 1) Id) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) : fixed answers operation = none :=
  portAnswers_quiet J leafFound nodeFound _ operation is outside

open scoped Classical in
example (answers : QueryImpl (Family 1) Id) :
    Tests J (groundsOf [use]) (testOf J setups) (fixed answers)
      (serves.valid (alone_single use) answers) :=
  serves.tests (alone_single use) setups apart inside holds scope answers
    (same answers) (quiet answers)

-- The bound of the commitment's game, at every count of openings and of hashes.
example (counted : Key) (count work : Nat) :=
  serves.bounded (alone_single use) counted count work

example : Opening.Opens (sentRules J (groundsOf_only J [use]) (serves.rules (alone_single use)))
    (serves.prover (alone_single use)) :=
  serves.opens (alone_single use)

example (answers : QueryImpl (Family 1) Id) :
    Commits J (groundsOf [use]) (programsOf J setups) (serves.prover (alone_single use))
      (serves.keptAs (alone_single use)) (fixed answers) answers :=
  serves.commits (alone_single use) holds setups apart inside scope answers
    (same answers) (quiet answers)

/-! The depth of the tree is that of the label's naturals: at two columns the tariff of an opening
is two hashes, at eight it is four. -/

/-- The label of the matrix at an exponent and a count of rows. -/
def at_ (exponent rows : Nat) : Served [use] use := ⟨⟨matrix.key, [exponent, rows], []⟩, rfl⟩

example : serves.tariff (alone_single use) (at_ 1 1).val = 2 :=
  serves.tariff_served (alone_single use) (at_ 1 1)

example : serves.tariff (alone_single use) (at_ 3 5).val = 4 :=
  serves.tariff_served (alone_single use) (at_ 3 5)

/-! Controls. Beside the flat hash of a layer the tree's use is not alone, so the laws of this use
alone say nothing of the folding's two uses together. The use of the flat hash has the tree's code
at no parameters, so the tree serves it at none. At the interpretation of a test whose formats read
nothing, no use is served. Fixed functions that answer nothing are not the theory's answers. -/

example : ¬ Alone uses use := fun alone =>
  absurd (congrArg (·.kind.key) (alone ⟨layer.key, [1], []⟩ uses[0] rfl)) (by decide +kernel)

example (key : Key) (profile width : Nat) (types : List TypeDecl) (layout : HashTree.Layout) :
    ¬ Serves J uses[0] key profile width types layout := fun served =>
  nomatch congrArg (·.evidence) served.coded

example (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (layout : HashTree.Layout) :
    ¬ Serves QuodLibraryTests.VectorStage.library.interpretation use key profile width types
      layout := fun served =>
  nomatch (served.readsBack key% "word" () .empty :
    (none : Option (Unit × ByteArray)) = some ((), .empty))

example (answers : QueryImpl (TreeHash (List UInt8) (Digest 1)) Id) :
    ¬ TreeAnswers J matrix.key 1 (digestType 1) (fun _ => none) answers := by
  intro same
  have asked := same.leaf .empty
  unfold askAt at asked
  rw [ofValues_leaf (installed (types := []) holds)] at asked
  dsimp only at asked
  rw [simulateQ_map, simulateQ_perform] at asked
  cases asked

end

end QuodLibraryTests.HashTree.Matrix
