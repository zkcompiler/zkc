module

public import QuodLibrary.Tree.Prover.Opening

/-!
# The binary hash tree's share of the law of the provider's prover

The law of the provider's prover (`QuodLibrary.Provider.providerProverLaw`) reads a commitment's
prover through its share (`QuodLibrary.Provider.ProverShare`). This module gives the binary hash
tree's (`treeProverShare`), at the tree's programs (`treeProverPrograms`) and the tree's
verifier's side and opener in the theory at chunks, beside the tree's share of the verifier's
side (`treeShare`) and at its premises.

The three programs are written in the unit's declarations (`vocabulary`), which the
installation of the unit that the verifier's side takes (`TreeInstallation`) holds in the
interpretation's vocabulary; they call the core's functions and ask the unit's two hashes, so
the share asks nothing of an interpretation that the verifier's side does not.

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

/-! ## The law of `keep` -/

section Keep

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

set_option warn.sorry false in
/-- **The law of `keep` at the tree**, at the premises of the tree's share: under a handler that
answers each query of the tree's hash, asked as the unit's operation of a leaf or of a node, as
a function of the hash answers it, `keep` at a vector gives a value kept whose commitment
(`treeRooted`) and reading as a tree (`treeKept`) are the root and the tree that the theory's
opener commits to at the vector's leaves at that function.

HOLE(tree.keep): the run of `keepCode` under the handler, by the rules of the run: the loop over
the vector gives at each position below the length the digest that the function gives the bytes
of the item there, asked as the operation of a leaf; the loop over the leaves past the length
gives the last of those digests again, the digest that the function gives the bytes of the item
at the last position, so the two as one sequence (`Core.sequenceAppend`) are the digests of the
vector's leaves; for each level up to the root, the loop over the pairs of the level below
(`Core.sequenceChunks`, `levelsCode`) gives at each place the digest that the function gives the
two digests of the pair, those kept at twice the place and the place after it, asked as the
operation of a node; and the levels so built, read by position (`fromLevels`), are the tree that
the theory's opener builds of the vector's leaves under the function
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
the tree's share (`treeShare`): what is kept is the levels of the tree's digests, read as a tree by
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
        some (value, [])) :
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
      declared readsItems answers handler answered vector
  root_law := treeRoot_law a.library.interpretation width installed.holds length
  said := fun vector kept positions =>
    treeSaid a.library.interpretation width length openings (vectorKind_length_pos shaped)
      (item.eval [] [] []) vector kept
      (positions.map ((chunkChecking a.library.interpretation profile width).index
        ⟨kind.key, [], []⟩))
  open_law := fun vector kept positions _ =>
    treeOpen_law a profile kind item length openings shaped declared installed.holds vector kept
      positions
  said_read := fun vector kept positions _ =>
    treeSaid_read a profile kind item length openings shaped declared vector kept positions

end TreeProverShare

end

end QuodLibrary.Tree
