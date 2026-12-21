module

public import QuodLibrary.Tree.Prover.Datum
public import QuodLibrary.Tree.Share
public import Demonstrandum.Bridge.Line.Speaker
import Demonstrandum.Semantics.Types.Instantiate
import Mathlib.Data.Nat.Bitwise

/-!
# What the tree's prover keeps, read as the theory's tree

The prover's share of a commitment (`QuodLibrary.Provider.ProverShare`) ties the tree's three
programs (`treeProverPrograms`) to the tree's opener in the theory. This module holds its data
and the laws of all its fields but `keep_law` and `open_law`, which
`QuodLibrary.Tree.Prover.Share` and `QuodLibrary.Tree.Prover.Opening` hold.

**What the tree gives the law.** The payload of a vector is the leaves that the commitment
hashes (`vectorLeaves`: the item's bytes at each position, the last item past the length). The
chunk of a commitment is the format of its digest (`digestChunk`). The verifier's side and the
opener are the theory's, at chunks (`chunkChecking`, `chunkOpener`).

**What is kept** (`keptGround`): the ground type of the levels of digests, the leaves first and
the root last, which the type of what is kept evaluates to at any naturals (`keptType_eval`).
It is read as a tree of digests by position alone (`treeKept`, `fromLevels`): the node at a
level and a place is the digest kept there, and its children are the digests at twice the place
and the place after it, one level down; a place that holds no digest reads as the zero digest.
No hash is computed, so the reading is total on every value of the type. The commitment of what
is kept (`treeRooted`) is the digest at the place zero of the last level.

**The openings said** (`treeSaid`): at each slot of the bound of the openings, the position
asked there (zero past them), the item of the vector there (the last item past the length, as
the leaves are), and the digests kept at the places of the siblings of its path, from the leaf
up: at a level, the place of the position shifted down by the level, its last bit flipped
(`siblingPlace`). Read by the share's reader of an opening, they are what the theory's opener
says of the vector's leaves and of what is kept read as a tree, at every value kept, one that
no run of `keep` gives included (`treeSaid_opened`): the siblings of a position in the tree read
by position are the digests at those places (`fromLevels_siblings`).

**The laws.** The chunk of a digest is its format (`treeChunk_law`); the item of a vector at a
position is the reply of the tree's leaf there (`treeRead_law`); `root` gives the digest at the
place zero of the last level and performs nothing (`treeRoot_law`), where the interpretation's
vocabulary holds the unit's declarations with the place of a sibling, in which the programs are
written: at one that does not, the interpreter refuses them; and the openings said read as the
opener's at the share's index of the positions asked (`treeSaid_read`).

SKELETON: real.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport QuodLibrary.Provider

@[expose] public section

/-! ## What the tree gives the law -/

section Speaker

variable {v : Vocabulary} (I : Interpretation v)

/-- The payload of a label at the tree provider at chunks: the leaves of its tree. -/
abbrev TreePayload (profile : Nat) : OracleLabel → Type :=
  fun label => Fin (2 ^ (treeLayout I profile).depth label) → ByteArray

/-- The item of a vector at a position, in its universal form. -/
def itemOf (vector : Val I.carrier) (position : Nat) : Val I.carrier :=
  match vector with
  | .sequence items => items.getD position (.tuple [])
  | _ => .tuple []

/-- **The leaves of a vector**, as the commitment hashes them: at each position of the tree, the
bytes of the item at that position, the item at the last position past the length. -/
def vectorLeaves (profile length : Nat) (label : OracleLabel) (vector : Val I.carrier) :
    TreePayload I profile label :=
  fun position =>
    ⟨(writeUniversal I.formats profile (itemOf I vector (min position.val (length - 1)))).toArray⟩

/-- **The chunk of a commitment of the tree**: the format of its digest at the profile. -/
def digestChunk (profile width : Nat) (digest : Digest width) : List UInt8 :=
  writeValue I.formats profile (digestType width) (digestValue I width digest)

/-- The verifier's side of the tree in the theory, at chunks. -/
noncomputable abbrev chunkChecking (profile width : Nat) :=
  treeChecking (chunkOpenings width) (treeLayout I profile)

/-- The opener of the tree in the theory, at chunks. -/
noncomputable abbrev chunkOpener (profile width : Nat) :=
  treeOpener (chunkOpenings width) (treeLayout I profile)

end Speaker

/-! ## The ground type of what is kept -/

/-- The ground type of what the tree's prover keeps, at its normal form: the levels of digests,
the leaves first, the level of the root last. -/
def keptGround (width length : Nat) : GroundTy :=
  .tuple ((List.range (depthOf length + 1)).map fun level =>
    .sequence (levelCount (depthOf length) level) fun _ => digestType width)

/-- **The type of what is kept evaluates to its normal form** at any naturals. -/
theorem keptType_eval (width length : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (keptType width length).eval naturals families indices = keptGround width length := by
  simp only [keptType, keptGround, Ty.eval, Ty.evalAll_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun level _ => ?_
  simp only [Function.comp_apply, levelType, Ty.eval]
  exact groundSequence_congr (Size.eval_literal _ _ _) fun _ _ => digest_eval _ _ _ _

/-! ## Digests -/

section Digests

variable {v : Vocabulary} (I : Interpretation v) (width : Nat)

/-- The digest that the value of a digest reads as is that digest. -/
theorem digestOfValue_digestValue (digest : Digest width) :
    digestOfValue I width (digestValue I width digest) = digest := by
  simp [digestOfValue, digestValue]

/-- The digest of no bytes but zeros, where nothing is kept. -/
def zeroDigest : Digest width := fun _ => 0

/-- **The digest kept at a level and a place**, read off the universal form of what is kept;
the zero digest where none is there. -/
def keptDigest (kept : Val I.carrier) (level place : Nat) : Digest width :=
  match kept with
  | .tuple levels =>
    match levels[level]? with
    | some (.sequence digests) =>
      match digests[place]? with
      | some digest =>
        ((decode I.carrier (digestType width) digest).map (digestOfValue I width)).getD
          (zeroDigest width)
      | none => zeroDigest width
    | _ => zeroDigest width
  | _ => zeroDigest width

end Digests

/-! ## The tree of digests at levels, by position -/

section Levels

variable {D : Type}

/-- **The tree of digests at a height and a place**, read by position from a lookup of the
digest at a level and a place: the node is the digest there, its children the subtrees at twice
the place and the place after it, one level down. -/
def fromLevels (lookup : Nat → Nat → D) : (height : Nat) → Nat → DigestTree D height
  | 0, place => .leaf (lookup 0 place)
  | height + 1, place =>
    .node (lookup (height + 1) place) (fromLevels lookup height (2 * place))
      (fromLevels lookup height (2 * place + 1))

/-- The digest of the tree at levels is the digest at its height and place. -/
theorem fromLevels_digest (lookup : Nat → Nat → D) :
    ∀ height place, (fromLevels lookup height place).digest = lookup height place
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem even_xor_one (q : Nat) : (2 * q) ^^^ 1 = 2 * q + 1 :=
  Nat.xor_one_of_even (even_two_mul q)

private theorem odd_xor_one (q : Nat) : (2 * q + 1) ^^^ 1 = 2 * q := by
  rw [Nat.xor_one_of_odd (odd_two_mul_add_one q)]
  omega

/-- **The siblings of a position in the tree at levels**, from the leaf up: at each level, the
digest there at the place of the sibling of the position's node, its place shifted down by the
level with its last bit flipped. -/
theorem fromLevels_siblings (lookup : Nat → Nat → D) :
    ∀ (height place position : Nat), position < 2 ^ height →
      ((fromLevels lookup height place).siblings position).reverse =
        List.ofFn fun level : Fin height =>
          lookup level.val (((place * 2 ^ height + position) >>> level.val) ^^^ 1)
  | 0, _, _, _ => rfl
  | height + 1, place, position, inside => by
    have power : 2 ^ (height + 1) = 2 ^ height * 2 := Nat.pow_succ 2 height
    have positive : 0 < 2 ^ height := Nat.two_pow_pos height
    rw [List.ofFn_succ_last]
    simp only [fromLevels, DigestTree.siblings]
    by_cases low : position < 2 ^ height
    · simp only [low, ↓reduceIte, List.reverse_cons, fromLevels_digest]
      rw [fromLevels_siblings lookup height (2 * place) position low]
      congr 1
      · congr 1
        funext level
        congr 3
        rw [power]
        ring
      · have shifted : (place * 2 ^ (height + 1) + position) >>> height = 2 * place := by
          rw [Nat.shiftRight_eq_div_pow, power,
            show place * (2 ^ height * 2) + position = position + 2 * place * 2 ^ height by ring,
            Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt low, Nat.zero_add]
        simp only [Fin.val_last, shifted, even_xor_one]
    · simp only [low, ↓reduceIte, List.reverse_cons, fromLevels_digest]
      have upper : position - 2 ^ height < 2 ^ height := by omega
      rw [fromLevels_siblings lookup height (2 * place + 1) (position - 2 ^ height) upper]
      congr 1
      · congr 1
        funext level
        congr 3
        have split : position = 2 ^ height + (position - 2 ^ height) := by omega
        conv => rhs; rw [split]
        rw [power]
        ring
      · have shifted : (place * 2 ^ (height + 1) + position) >>> height = 2 * place + 1 := by
          have split : position = 2 ^ height + (position - 2 ^ height) := by omega
          rw [Nat.shiftRight_eq_div_pow, power, split,
            show place * (2 ^ height * 2) + (2 ^ height + (position - 2 ^ height)) =
              (position - 2 ^ height) + (2 * place + 1) * 2 ^ height by ring,
            Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt upper, Nat.zero_add]
        simp only [Fin.val_last, shifted, odd_xor_one]

end Levels

/-! ## Typed values and their universal forms -/

section Universal

variable {c : Carriers}

/-- An item of a tuple written in the universal form is the universal form of a typed value of
the item's type. -/
theorem encodeAll_getElem? : ∀ (types : List GroundTy) (values : ElAll c types) (index : Nat)
    (type : GroundTy), types[index]? = some type →
      ∃ value : El c type, (encodeAll c types values)[index]? = some (encode c type value)
  | [], _, _, _, found => by simp at found
  | first :: rest, (value, others), 0, type, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact ⟨value, rfl⟩
  | first :: rest, (value, others), index + 1, type, found => by
    simp only [List.getElem?_cons_succ] at found
    exact encodeAll_getElem? rest others index type found

/-- A value of a bounded type is a natural below the bound in the universal form. -/
theorem encode_bounded (type : GroundTy) (bound : Nat) (bounded : type = .bounded bound)
    (value : El c type) : ∃ place : Fin bound, encode c type value = .nat place.val := by
  subst bounded
  exact ⟨value, rfl⟩

/-- A value cast along an equality of ground types has the same universal form. -/
theorem encode_cast (type other : GroundTy) (same : other = type) (value : El c other) :
    encode c type (cast (congrArg (El c) same) value) = encode c other value := by
  subst same
  rfl

end Universal

/-! ## What is kept, read as rows -/

section Rows

variable {v : Vocabulary} (I : Interpretation v) (width length : Nat)

/-- The row of a level of what is kept, in the universal form. -/
theorem keptRow (kept : El I.carrier (keptGround width length)) (level : Nat)
    (within : level ≤ depthOf length) :
    ∃ row : El I.carrier
        (.sequence (levelCount (depthOf length) level) fun _ => digestType width),
      (encodeAll I.carrier _ (itemsOf kept))[level]? = some (encode I.carrier _ row) :=
  encodeAll_getElem? _ (itemsOf kept) level _ (by
    simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le within),
      Option.map_some])

/-- The digest kept at a level and a place of its row is the digest of the row there. -/
theorem keptDigest_row (kept : El I.carrier (keptGround width length)) (level : Nat)
    (row : El I.carrier
      (.sequence (levelCount (depthOf length) level) fun _ => digestType width))
    (found : (encodeAll I.carrier _ (itemsOf kept))[level]? = some (encode I.carrier _ row))
    (place : Fin (levelCount (depthOf length) level)) :
    keptDigest I width (encode I.carrier _ kept) level place.val =
      digestOfValue I width (itemAt row place) := by
  unfold keptDigest
  rw [show encode I.carrier (keptGround width length) kept =
    .tuple (encodeAll I.carrier _ (itemsOf kept)) from rfl]
  simp only [found]
  show (match (Array.ofFn fun position => encode I.carrier (digestType width) (row position))[
      place.val]? with
    | some digest => ((decode I.carrier (digestType width) digest).map
        (digestOfValue I width)).getD (zeroDigest width)
    | none => zeroDigest width) = _
  simp only [Array.getElem?_ofFn, place.isLt, ↓reduceDIte, decode_encode, Option.map_some,
    Option.getD_some]
  rfl

end Rows

/-! ## What is kept read as a tree, its commitment, and the openings said -/

section Said

variable {v : Vocabulary} (I : Interpretation v) (width : Nat)

/-- The position at a slot of the positions asked: the position there, and zero past them. -/
def slotPosition (positions : List Nat) (slot : Nat) : Nat := (positions[slot]?).getD 0

/-- The positions that the theory's opener opens, at a bound, are the position at each slot. -/
theorem paddedPositions_ofFn (most : Nat) (positions : List Nat) :
    paddedPositions most positions =
      List.ofFn fun slot : Fin most => slotPosition positions slot.val := by
  apply List.ext_getElem
  · simp [paddedPositions]
  · intro index inside _
    simp only [paddedPositions, List.getElem_take, List.getElem_ofFn, slotPosition]
    by_cases asked : index < positions.length
    · simp [List.getElem_append_left asked, asked]
    · simp [List.getElem_append_right (Nat.le_of_not_lt asked), asked]

/-- **What is kept, read as a tree** at a height: the tree at levels of the digests kept. -/
def treeKept (length height : Nat) (kept : El I.carrier (keptGround width length)) :
    DigestTree (Digest width) height :=
  fromLevels (keptDigest I width (encode I.carrier _ kept)) height 0

/-- **The commitment of what is kept**: the digest at the place zero of the last level. -/
def treeRooted (length : Nat) (kept : El I.carrier (keptGround width length)) :
    El I.carrier (digestType width) :=
  digestValue I width (keptDigest I width (encode I.carrier _ kept) (depthOf length) 0)

/-- **The opening said at a position**: the position, the item of the vector there (the last
past the length, as the leaves are) and the digests kept at the places of the siblings of its
path, from the leaf up. -/
def openingAtPosition (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (position : Nat) :
    El I.carrier (.tuple [.nat, itemG, .sequence (depthOf length) fun _ => digestType width]) :=
  (position, vector ⟨min position (length - 1), by omega⟩,
    fun level => digestValue I width (keptDigest I width (encode I.carrier _ kept) level.val
      ((position >>> level.val) ^^^ 1)), ())

/-- **The openings said** at a vector, what is kept and the positions asked: at each slot, the
opening said at the position there, zero past the positions asked. -/
def treeSaid (length openings : Nat) (positive : 0 < length) (itemG : GroundTy)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (positions : List Nat) :
    El I.carrier (.sequence openings fun _ =>
      .tuple [.nat, itemG, .sequence (depthOf length) fun _ => digestType width]) :=
  fun slot =>
    openingAtPosition I width length positive itemG vector kept (slotPosition positions slot.val)

/-- The item of a vector in the universal form at a position below its length is the item. -/
theorem itemOf_encode {length : Nat} {itemG : GroundTy}
    (vector : El I.carrier (.sequence length fun _ => itemG)) (place : Fin length) :
    itemOf I (encode I.carrier _ vector) place.val = encode I.carrier itemG (vector place) := by
  show (Array.ofFn fun position => encode I.carrier itemG (vector position)).getD place.val
    (.tuple []) = _
  simp [Array.getD, place.isLt]

/-- **The openings said, at every value kept**, read as what the tree's opener says of the
vector's leaves and of what is kept read as a tree, at the bound and the positions asked. -/
theorem treeSaid_opened (profile length openings : Nat) (positive : 0 < length)
    (itemG : GroundTy) (label : OracleLabel) (deep : vectorDepth v label = depthOf length)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (positions : List Nat)
    (inside : ∀ position ∈ positions, position < 2 ^ vectorDepth v label) :
    (List.ofFn (treeSaid I width length openings positive itemG vector kept positions)).map
        (treeOpened I profile itemG (depthOf length)) =
      (chunkOpener I profile width).said label
        (vectorLeaves I profile length label (encode I.carrier _ vector))
        (treeKept I width length (vectorDepth v label) kept) openings positions := by
  have slotInside : ∀ slot, slotPosition positions slot < 2 ^ vectorDepth v label := by
    intro slot
    unfold slotPosition
    cases found : positions[slot]? with
    | none => exact Nat.two_pow_pos _
    | some position => exact inside position (List.mem_of_getElem? found)
  show _ = (paddedPositions openings positions).map _
  rw [show (List.ofFn (treeSaid I width length openings positive itemG vector kept
      positions)).map (treeOpened I profile itemG (depthOf length)) =
      List.ofFn fun slot : Fin openings =>
        treeOpened I profile itemG (depthOf length)
          (treeSaid I width length openings positive itemG vector kept positions slot) from
      List.map_ofFn, paddedPositions_ofFn, List.map_ofFn]
  congr 1
  funext slot
  simp only [Function.comp_apply, treeSaid, openingAtPosition, treeOpened]
  change openingChunk _ = openingChunk _
  congr 2
  · -- the leaf: the item's bytes are the leaf of the vector at the position
    show _ = Demonstrandum.leafAt
      (vectorLeaves I profile length label (encode I.carrier _ vector)) _
    rw [Demonstrandum.leafAt]
    simp only [show slotPosition positions slot.val < 2 ^ (treeLayout I profile).depth label from
      slotInside slot.val, ↓reduceDIte]
    show _ = (⟨(writeUniversal I.formats profile (itemOf I (encode I.carrier _ vector)
      (min (slotPosition positions slot.val) (length - 1)))).toArray⟩ : ByteArray)
    rw [itemOf_encode I vector ⟨_, by omega⟩, ← writeValue_universal]
    rfl
  · -- the siblings: those of the tree at levels, from the root down
    have key : ∀ (height : Nat) (same : height = depthOf length)
        (below : slotPosition positions slot.val < 2 ^ height),
        (fromLevels (keptDigest I width (encode I.carrier _ kept)) height 0).siblings
            (slotPosition positions slot.val) =
          (List.ofFn fun level : Fin (depthOf length) =>
            keptDigest I width (encode I.carrier _ kept) level.val
              ((slotPosition positions slot.val >>> level.val) ^^^ 1)).reverse := by
      intro height same below
      subst same
      have siblings := fromLevels_siblings (keptDigest I width (encode I.carrier _ kept))
        (depthOf length) 0 _ below
      simp only [Nat.zero_mul, Nat.zero_add] at siblings
      rw [← siblings, List.reverse_reverse]
    show _ = (fromLevels (keptDigest I width (encode I.carrier _ kept)) (vectorDepth v label)
      0).siblings _
    rw [key (vectorDepth v label) deep (slotInside slot.val)]
    simp only [digestOfValue_digestValue]

end Said

/-! ## Facts of the kind -/

section Kind

/-- A kind of fixed vectors that `vectorKind?` reads has a length above zero. -/
theorem vectorKind_length_pos {kind : KindDecl} {item : Ty} {length : Nat}
    (shaped : vectorKind? kind = some (item, length)) : 0 < length := by
  unfold vectorKind? at shaped
  split at shaped
  · split at shaped
    · split at shaped
      · rename_i holds
        cases shaped
        simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
        exact holds.1.1.1.1.1
      · cases shaped
    · cases shaped
  · cases shaped

/-- The index of the one label of a kind of fixed vectors that a vocabulary declares is a
natural below the length. -/
theorem vectorLabel_index {v : Vocabulary} {kind : KindDecl} {item : Ty} {length : Nat}
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind) :
    (⟨kind.key, [], []⟩ : OracleLabel).index v = .bounded length := by
  simp only [OracleLabel.index, declared, typeAt, Statics.ground, OracleLabel.statics,
    Statics.ofTypes, List.map_nil, (vectorShape shaped).index, Ty.eval, Size.eval_literal]

end Kind

/-! ## The root -/

section Root

open Quod.Datum.Binders

variable {v : Vocabulary} (I : Interpretation v) (width : Nat)

/-- **The law of `root`**: `root` gives the digest at the place zero of the last level kept,
and performs nothing, where the interpretation's vocabulary holds the unit's declarations with
the place of a sibling, in which the program is written. -/
theorem treeRoot_law (holds : v.holds (unitVocabulary width) = true) (length : Nat)
    (kept : El I.carrier (keptGround width length)) :
    meaning I (rootAt width length) [] [encode I.carrier (keptGround width length) kept] =
      pure (encode I.carrier (digestType width) (treeRooted I width length kept)) := by
  unfold rootAt
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have cond : (v.holds (rootDef width length).vocabulary &&
      ([] : List Nat).length == (rootDef width length).signature.naturals &&
      [encode I.carrier (keptGround width length) kept].length ==
        (rootDef width length).signature.parameters.length) = true := by
    simp [rootDef, holds]
  simp only [cond, ↓reduceIte, List.reverse_singleton]
  rw [show (rootDef width length).body = (rootCode width length (V := Nat) 0).body
    [encode I.carrier (keptGround width length) kept].length from rfl,
    Code.adequate_body I _ [] (right := rootCode width length (encode I.carrier _ kept))
      (by unfold rootCode; repeat (first | intro _ | exact rfl | constructor)) []]
  obtain ⟨top, found⟩ := keptRow I width length kept (depthOf length) (Nat.le_refl _)
  have one : levelCount (depthOf length) (depthOf length) = 1 := by simp [levelCount]
  have rootDigest : keptDigest I width (encode I.carrier _ kept) (depthOf length) 0 =
      digestOfValue I width (itemAt top ⟨0, by omega⟩) :=
    keptDigest_row I width length kept _ top found ⟨0, by omega⟩
  have get := apply_sequenceGet I (digestType width)
    (⟨0, by omega⟩ : Fin (levelCount (depthOf length) (depthOf length))) top
  rw [show levelCount (depthOf length) (depthOf length) - 1 - (0 : Nat) = 0 by omega] at get
  simp only at get
  have family : Ty.family [] [] [] (digest width) = fun _ => digestType width :=
    funext fun _ => digest_eval _ _ _ _
  unfold rootCode
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt,
    show encode I.carrier (keptGround width length) kept =
      .tuple (encodeAll I.carrier _ (itemsOf kept)) from rfl, found, inScope, orEnd, pure_bind,
    List.mapM_cons, List.mapM_nil, sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok,
    List.map_cons, List.map_nil, family, get]
  simp only [treeRooted, rootDigest, digestValue_digestOfValue]

end Root

/-! ## The read of an item, the chunk of a commitment, and the openings said at the share -/

section Share

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

/-- **The law of the read of an item**: the item of a vector at a position is the reply of the
tree's leaf there. -/
theorem treeRead_law (profile : Nat) (kind : KindDecl) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, []))
    (vector : El a.library.interpretation.carrier
      (.sequence length fun _ => item.eval [] [] []))
    (position : QueryPosition a.library.interpretation ⟨kind.key, [], []⟩) :
    a.library.interpretation.apply Core.sequenceItem.key
        (Statics.ofTypes [length] [item.eval [] [] []])
        [encode a.library.interpretation.carrier _ vector,
          encode a.library.interpretation.carrier ((⟨kind.key, [], []⟩ : OracleLabel).index v)
            position.val] =
      .ok (encode a.library.interpretation.carrier
        ((⟨kind.key, [], []⟩ : OracleLabel).answer v)
        ((chunkChecking a.library.interpretation profile width).read ⟨kind.key, [], []⟩
          (vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩
            (encode a.library.interpretation.carrier _ vector)) position)) := by
  obtain ⟨place, natural⟩ :=
    encode_bounded _ length (vectorLabel_index shaped declared) position.val
  have types := (vectorShape shaped).types declared
  have index : (vectorIndex a.library.interpretation ⟨kind.key, [], []⟩ position).val =
      place.val :=
    vectorIndex_of_nat position natural (by rw [types.2]; exact place.isLt)
  rw [natural]
  refine (apply_sequenceItem_typed a.library.interpretation _ length vector place).trans ?_
  have leaf : vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩
      (encode a.library.interpretation.carrier _ vector)
        (vectorIndex a.library.interpretation ⟨kind.key, [], []⟩ position) =
      itemBytes a.library.interpretation profile (item.eval [] [] []) (vector place) := by
    show (⟨(writeUniversal a.library.interpretation.formats profile
      (itemOf a.library.interpretation (encode a.library.interpretation.carrier _ vector)
        (min (vectorIndex a.library.interpretation ⟨kind.key, [], []⟩ position).val
          (length - 1)))).toArray⟩ : ByteArray) = _
    rw [index, Nat.min_eq_left (by omega), itemOf_encode _ vector place,
      ← writeValue_universal]
    rfl
  show _ = Except.ok (encode a.library.interpretation.carrier _
    ((treeLayout a.library.interpretation profile).reply ⟨kind.key, [], []⟩ position
      (vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩
        (encode a.library.interpretation.carrier _ vector)
          (vectorIndex a.library.interpretation ⟨kind.key, [], []⟩ position))))
  rw [leaf, treeReply a profile _ readsItems _ types.1 position (vector place),
    encode_cast ((⟨kind.key, [], []⟩ : OracleLabel).answer v) (item.eval [] [] []) types.1.symm
      (vector place)]
  rfl

/-- **The law of the chunk of a commitment**: the chunk of a digest read from code is the
format of the digest. -/
theorem treeChunk_law (profile : Nat)
    (com : El a.library.interpretation.carrier (digestType width)) :
    digestChunk a.library.interpretation profile width
        (digestOfValue a.library.interpretation width com) =
      writeValue a.library.interpretation.formats profile (digestType width) com := by
  show writeValue _ profile (digestType width)
    (digestValue _ width (digestOfValue _ width com)) = _
  rw [digestValue_digestOfValue]

/-- **The openings said, at the share**: at the positions asked, read by the tree's index, they
read as what the tree's opener says. -/
theorem treeSaid_read (profile : Nat) (kind : KindDecl) (item : Ty) (length openings : Nat)
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind)
    (vector : El a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] []))
    (kept : El a.library.interpretation.carrier (keptGround width length))
    (positions : List (QueryPosition a.library.interpretation ⟨kind.key, [], []⟩)) :
    (List.ofFn (treeSaid a.library.interpretation width length openings
        (vectorKind_length_pos shaped) (item.eval [] [] []) vector kept
        (positions.map ((chunkChecking a.library.interpretation profile width).index
          ⟨kind.key, [], []⟩)))).map
        (treeOpened a.library.interpretation profile (item.eval [] [] []) (depthOf length)) =
      (chunkOpener a.library.interpretation profile width).said ⟨kind.key, [], []⟩
        (vectorLeaves a.library.interpretation profile length ⟨kind.key, [], []⟩
          (encode a.library.interpretation.carrier _ vector))
        (treeKept a.library.interpretation width length (vectorDepth v ⟨kind.key, [], []⟩) kept)
        openings
        (positions.map ((chunkChecking a.library.interpretation profile width).index
          ⟨kind.key, [], []⟩)) :=
  treeSaid_opened a.library.interpretation width profile length openings
    (vectorKind_length_pos shaped) _ _ (vectorDepth_of_vectorKind shaped declared) vector kept _
    (by
      intro position member
      obtain ⟨asked, _, rfl⟩ := List.mem_map.mp member
      exact (vectorIndex a.library.interpretation _ asked).isLt)

end Share

end

end QuodLibrary.Tree
