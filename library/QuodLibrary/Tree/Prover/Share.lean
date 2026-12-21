module

public import QuodLibrary.Tree.Prover.Opening

/-!
# The binary hash tree's share of the law of the provider's prover

The law of the provider's prover (`QuodLibrary.Provider.providerProverLaw`) reads a commitment's
prover through its share (`QuodLibrary.Provider.ProverShare`). This module gives the binary hash
tree's (`treeProverShare`), at the tree's programs (`treeProverPrograms`) and the tree's
verifier's side and opener in the theory at chunks, beside the tree's share of the verifier's
side (`treeShare`) and at its premises.

**The installation of the prover's function** (`TreeProverInstallation`). The three programs
are written in the unit's declarations with the place of a sibling (`unitVocabulary`), which the
check of a path and the tree as a commitment do not read, so the installation of the unit that
the verifier's side takes (`TreeInstallation`) does not give them: at a vocabulary that holds
those declarations without the place of a sibling, the interpreter refuses the programs. The
installation of the prover's function asks the interpretation's vocabulary to hold the unit's
declarations and the place of a sibling to have its meaning. A valid library that supplies the
unit is one (`TreeProverInstallation.ofLibrary`): its validity holds the unit's declarations in
the vocabulary, and the unit's record gives the function its meaning.

**The fields.** What is kept, its reading as a tree, the payload of a vector, the chunk of a
commitment, the root and the openings said, with the laws of the chunk, of the read of an item,
of `root` and of the openings said, are `QuodLibrary.Tree.Prover.Kept`'s; the law of
`openAsked` is `QuodLibrary.Tree.Prover.Opening`'s; the law of `keep` is here
(`treeKeep_law`).

SKELETON: the law of `keep` is a hole (`tree.keep`); every other field of the share is proved.
The tests evaluate `keep` at one vector against the theory's tree of its leaves, digest by
digest.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport QuodLibrary.Provider

public section

/-! ## The installation of the prover's function -/

/-- **What the prover's programs need of an interpretation beyond `TreeInstallation`**: its
vocabulary holds the unit's declarations with the place of a sibling (`unitVocabulary`), in which
the three programs are written, and that function has its meaning. -/
structure TreeProverInstallation {v : Vocabulary} (I : Interpretation v) (width : Nat) : Prop where
  holds : v.holds (unitVocabulary width) = true
  sibling : ∀ position level : Nat,
    I.apply siblingPlace.key ⟨[], []⟩ [.nat position, .nat level] =
      .ok (.nat ((position >>> level) ^^^ 1))

/-- **The installation of the prover's function at a library that supplies the unit**, with
whatever readers of deployments the library ships it with: a valid library holds the unit's
declarations in its vocabulary, and the unit's record gives the place of a sibling its
meaning. -/
theorem TreeProverInstallation.ofLibrary {v : Vocabulary} {width : Nat} (library : Library v)
    {readers : List DeploymentReader}
    (valid : Ownership.valid v library.declarations = true)
    (supplied : { entry library.carrier width with deploymentReaders := readers } ∈
      library.units) :
    TreeProverInstallation library.interpretation width where
  holds := by
    have owned := valid
    simp only [Ownership.valid, Bool.and_eq_true, List.all_eq_true] at owned
    have fits := owned.1.1.1.1.2
      ({ entry library.carrier width with deploymentReaders := readers }).declarations
      (List.mem_map_of_mem supplied)
    simp only [Ownership.fits, Bool.and_eq_true] at fits
    simpa [entry, declarations] using fits.1.1.1.1.2
  sibling position level :=
    (library.apply_of_valid valid supplied (key := siblingPlace.key)
      (found := ⟨siblingPlace, (entry library.carrier width).functions.2.2.2.1⟩)
      rfl (by decide) _ _).trans rfl

/-! ## The law of `keep` -/

section Keep

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

set_option warn.sorry false in
/-- **The law of `keep` at the tree**, at the premises of the tree's share and the installation
of the prover's function: under a handler that answers each query of the tree's hash, asked as
the unit's operation of a leaf or of a node, as a function of the hash answers it, `keep` at a
vector gives a value kept whose commitment (`treeRooted`) and reading as a tree (`treeKept`) are
the root and the tree that the theory's opener commits to at the vector's leaves at that
function.

HOLE(tree.keep): the run of `keepCode` under the handler, by the rules of the run: the loop over
the leaves gives at each position of the tree the digest that the function gives the bytes of
the item there, the item at the last position past the length, asked as the operation of a leaf;
for each level up to the root, the loop over its nodes (`levelsCode`) gives at each place the
digest that the function gives the two children kept at twice the place and the place after it,
asked as the operation of a node; and the levels so built, read by position (`fromLevels`), are
the tree that the theory's opener builds of the vector's leaves under the function
(`Demonstrandum.buildTree`), its root the digest at the place zero of the last level. -/
theorem treeKeep_law (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (profile : Nat) (kind : KindDecl) (item : Ty) (length openings : Nat)
    (shaped : vectorKind? kind = some (item, length))
    (declared : v.kind? kind.key = some kind)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, []))
    (prover : TreeProverInstallation a.library.interpretation width)
    (answers : QueryImpl (Asked width →ₒ Digest width) Id)
    (handler : QueryImpl (signature a.library.interpretation) Option)
    (answered : ∀ asked, simulateQ handler
        (cast (a.hashPort.project ⟨(treeShare a installed leafFound nodeFound served profile kind
            item length shaped declared readsItems).asks asked,
          (treeShare a installed leafFound nodeFound served profile kind item length shaped
            declared readsItems).asks_within asked⟩).property.symm <$>
          perform ((treeShare a installed leafFound nodeFound served profile kind item length
            shaped declared readsItems).asks asked)) = some (answers asked))
    (vector : El a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] [])) :
    ∃ kept : El a.library.interpretation.carrier (keptGround width length),
      simulateQ handler
          (meaning a.library.interpretation
            (treeProverPrograms profile width item length openings).keep
            [] [encode a.library.interpretation.carrier _ vector]) =
        some (encode a.library.interpretation.carrier (keptGround width length) kept) ∧
      (digestOfValue a.library.interpretation width
          (treeRooted a.library.interpretation width length kept),
        treeKept a.library.interpretation width length (vectorDepth v ⟨kind.key, [], []⟩) kept) =
        (simulateQ answers ((chunkOpener a.library.interpretation profile width).commit
          ⟨kind.key, [], []⟩ (vectorLeaves a.library.interpretation profile length
            ⟨kind.key, [], []⟩ (encode a.library.interpretation.carrier _ vector)))).run := sorry

end Keep

/-! ## The share -/

section TreeProverShare

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

/-- **The binary hash tree's share of the law of the provider's prover**, at the premises of
the tree's share (`treeShare`) and the installation of the prover's function
(`TreeProverInstallation`): what is kept is the levels of the tree's digests, read as a tree by
position; the payload of a vector is its leaves; the chunk of a commitment is the format of its
digest; and the openings said are those of `openAsked`. -/
@[expose] noncomputable def treeProverShare
    (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (profile : Nat) (kind : KindDecl) (item : Ty) (length openings : Nat)
    (shaped : vectorKind? kind = some (item, length))
    (declared : v.kind? kind.key = some kind)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, []))
    (prover : TreeProverInstallation a.library.interpretation width) :
    ProverShare a (treeProverPrograms profile width item length openings)
      (chunkChecking a.library.interpretation profile width)
      (chunkOpener a.library.interpretation profile width) ⟨kind.key, [], []⟩
      profile length openings (treeShare a installed leafFound nodeFound served profile kind item
        length shaped declared readsItems) where
  keptG := keptGround width length
  kept_eval := keptType_eval width length
  sizes := []
  sized := fun _ _ => rfl
  readKept := treeKept a.library.interpretation width length _
  payloadOf := vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩
  chunkOf := digestChunk a.library.interpretation profile width
  chunk_law := treeChunk_law a profile
  read_law := treeRead_law a profile kind item length shaped declared readsItems
  rooted := treeRooted a.library.interpretation width length
  keep_law := fun answers handler answered vector =>
    treeKeep_law a installed leafFound nodeFound served profile kind item length openings shaped
      declared readsItems prover answers handler answered vector
  root_law := treeRoot_law a.library.interpretation width prover.holds length
  said := fun vector kept positions =>
    treeSaid a.library.interpretation width length openings (vectorKind_length_pos shaped)
      (item.eval [] [] []) vector kept
      (positions.map ((chunkChecking a.library.interpretation profile width).index
        ⟨kind.key, [], []⟩))
  open_law := fun vector kept positions _ =>
    treeOpen_law a profile kind item length openings shaped declared prover.holds prover.sibling
      vector kept positions
  said_read := fun vector kept positions _ =>
    treeSaid_read a profile kind item length openings shaped declared vector kept positions

end TreeProverShare

end

end QuodLibrary.Tree
