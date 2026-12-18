module

public import QuodLibrary.Tree.Compiled
public import QuodLibrary.Provider.Share
public import Demonstrandum.Theory.Provider.TreeBound
public import QuodLibrary.Tree.Serving

/-!
# The binary hash tree's share, and the law of the provider's code at the tree

The law of the provider's code is stated once, for every commitment
(`QuodLibrary.Provider.providerCodeLaw`), and reads a commitment through its share
(`QuodLibrary.Provider.CommitmentShare`). This module proves the tree's share (`treeShare`): at
the tree's code (`treeCode`) and the tree's verifier's side in the theory at chunks
(`treeChecking` at `chunkOpenings` and `treeLayout`), at a kind of fixed vectors that the
vocabulary declares, where the tree's unit is installed and its hash is the table's second
service, and where the format of an item reads back what it writes.

What it proves: the ground types of a digest and of an opening at the depth of the kind's
length; that the code's value of an opening reads, one to one, as the chunk of the theory's
opening; that the equality of two digests decides the equality of what they read as; that each
query of the tree's hash is the unit's operation of a leaf or of a node, which the table's port
reads as that query; that the check of a path in code is the theory's check of the opening,
asked through those operations (from the law of the check of a path, `pathCheck_meaning`); and
that the leaf of an opening is the bytes of its item, answered as the item.

So the law of the provider's code at the tree (`treeCodeLaw`) is the one law at the tree's code
and share, and the tree adds no hole on the verifier's side.

SKELETON: real. `treeCodeLaw` rests on the one hole `provider.law`.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport QuodLibrary.Provider

public section

/-! ## Facts of the tree's values -/

section TreeFacts

/-- The depth of the one label of a kind of fixed vectors is the depth of its length. -/
theorem vectorDepth_of_vectorKind {v : Vocabulary} {kind : KindDecl} {item : Ty} {length : Nat}
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind) :
    vectorDepth v ⟨kind.key, [], []⟩ = depthOf length := by
  rw [vectorDepth, ((vectorShape shaped).types declared).2, depthOf_eq_clog]

variable {v : Vocabulary} (I : Interpretation v) {width : Nat}

/-- The value of the digest that a value of code reads as is that value. -/
theorem digestValue_digestOfValue (value : El I.carrier (digestType width)) :
    digestValue I width (digestOfValue I width value) = value := by
  simp [digestValue, digestOfValue]

/-- Two values of code that read as one digest are one value. -/
theorem digestOfValue_injective : Function.Injective (digestOfValue I width) := by
  intro first second equal
  simpa [digestOfValue] using equal

/-- Two digests have the same bytes exactly where they read as the same digest. -/
theorem bytesOf_iff (first second : El I.carrier (digestType width)) :
    bytesOf first = bytesOf second ↔
      digestOfValue I width first = digestOfValue I width second := by
  rw [(digestOfValue_injective I).eq_iff]
  constructor
  · intro equal
    unfold bytesOf digestBytes at equal
    funext position
    exact Fin.ext (congrFun (List.ofFn_inj.mp equal) position)
  · rintro rfl
    rfl

/-- A value cast to a type and back is itself. -/
theorem cast_back {α β : Type} (there : α = β) (back : β = α) (value : α) :
    cast back (cast there value) = value := by
  subst there
  rfl

/-- Digests read back from their universal forms. -/
theorem readDigests_map (values : List (El I.carrier (digestType width))) :
    readDigests I width (values.map (encode I.carrier _)) =
      some (values.map (digestOfValue I width)) := by
  induction values with
  | nil => rfl
  | cons value rest held =>
    simp only [readDigests, List.map_cons, List.mapM_cons] at held ⊢
    rw [held]
    simp [decode_encode]

/-- The digests of a sequence of digests, read back from its universal form. -/
theorem readDigests_ofFn (depth : Nat) (siblings : Fin depth → El I.carrier (digestType width)) :
    readDigests I width
        (Array.ofFn fun level => encode I.carrier (digestType width) (siblings level)).toList =
      some (List.ofFn fun level => digestOfValue I width (siblings level)) := by
  rw [Array.toList_ofFn,
    show (List.ofFn fun level => encode I.carrier (digestType width) (siblings level)) =
      (List.ofFn siblings).map (encode I.carrier _) by rw [List.map_ofFn]; rfl,
    readDigests_map, List.map_ofFn]
  rfl

/-- An opening of code, in its universal form, is the opening value that the law of the check
of a path reads. -/
theorem encode_opening (itemG : GroundTy) (depth position : Nat) (value : El I.carrier itemG)
    (siblings : Fin depth → El I.carrier (digestType width)) :
    encode I.carrier (.tuple [.nat, itemG, .sequence depth fun _ => digestType width])
        (position, value, siblings, ()) =
      openingValue position (encode I.carrier _ value) (List.ofFn siblings) := by
  simp only [encode, encodeAll, openingValue]
  rw [List.map_ofFn, List.toArray_ofFn]
  rfl

/-- **The theory's path at digests, under the unit's operations read as digests**, is the
theory's path at values under the unit's operations, read as digests. -/
theorem simulate_pathRoot (installed : TreeInstallation I width)
    (impl : QueryImpl (Asked width →ₒ Digest width) (Process I))
    (leafStep : ∀ bytes, impl (.inl bytes) = digestOfValue I width <$>
      perform (QuodLibrary.Tree.leafAt I installed.leafAdmitted bytes))
    (nodeStep : ∀ left right, impl (.inr (left, right)) = digestOfValue I width <$>
      perform (QuodLibrary.Tree.nodeAt I installed.nodeAdmitted (digestValue I width left)
        (digestValue I width right)))
    (leaf : ByteArray) (siblings : List (El I.carrier (digestType width))) (position : Nat) :
    simulateQ impl (pathRoot leaf (siblings.map (digestOfValue I width)) position) =
      digestOfValue I width <$>
        simulateQ (treeAnswer I installed.leafAdmitted installed.nodeAdmitted)
          (pathRoot leaf siblings position) := by
  induction siblings generalizing position with
  | nil =>
    simp only [List.map_nil, pathRoot, hashLeaf, simulateQ_spec_query, leafStep]
    rfl
  | cons sibling rest held =>
    simp only [List.map_cons, pathRoot, List.length_map]
    split <;>
    · simp only [simulateQ_bind, held, hashNode, simulateQ_spec_query, map_bind, bind_map_left,
        nodeStep]
      refine bind_congr fun below => ?_
      rw [digestValue_digestOfValue I below, digestValue_digestOfValue I sibling]
      rfl

/-- The run of a check that compares a digest computed with a root. -/
theorem run_compare {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} [DecidableEq α]
    (computed : m α) (root : α) :
    (OptionT.lift computed >>= fun digest =>
        if digest = root then pure PUnit.unit else failure : OptionT m PUnit).run =
      (fun digest => if digest = root then some PUnit.unit else none) <$> computed := by
  simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim, map_eq_bind_pure_comp]
  refine bind_congr fun digest => ?_
  split
  · rename_i equal
    simp [equal]
  · rename_i apart
    simp [apart]

end TreeFacts

/-! ## The binary hash tree as a commitment: its share, and the tree's law from the one law -/

section TreeShare

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

/-- The tree's reading of an opening of code. -/
noncomputable def treeOpened (profile : Nat) (itemG : GroundTy) (depth : Nat)
    (opening : El a.library.interpretation.carrier
      (.tuple [.nat, itemG, .sequence depth fun _ => digestType width])) : List UInt8 :=
  openingChunk ⟨(show Nat from opening.1),
    itemBytes a.library.interpretation profile itemG opening.2.1,
    (List.ofFn fun level : Fin depth =>
      digestOfValue a.library.interpretation width (opening.2.2.1 level)).reverse⟩

/-- The tree's hash asked as operations of the unit. -/
def treeAsks (installed : TreeInstallation a.library.interpretation width) :
    Asked width → Operation a.library.interpretation
  | .inl bytes => leafAt a.library.interpretation installed.leafAdmitted bytes
  | .inr (left, right) => nodeAt a.library.interpretation installed.nodeAdmitted
      (digestValue a.library.interpretation width left)
      (digestValue a.library.interpretation width right)

/-- The code's value of an opening reads as the opening that the tree reads it as. -/
theorem readOpening_encode (profile : Nat) (itemG : GroundTy) (depth : Nat)
    (opening : El a.library.interpretation.carrier
      (.tuple [.nat, itemG, .sequence depth fun _ => digestType width])) :
    (readOpening a.library.interpretation profile width itemG
        (encode a.library.interpretation.carrier _ opening)).map openingChunk =
      some (treeOpened a profile itemG depth opening) := by
  obtain ⟨position, value, siblings, ⟨⟩⟩ := opening
  simp only [encode, encodeAll, readOpening, decode_encode]
  rw [readDigests_ofFn a.library.interpretation depth siblings]
  rfl

/-- The tree's reading of an opening of code is one to one, where the format of an item reads
back what it writes. -/
theorem treeOpened_injective (profile : Nat) (itemG : GroundTy) (depth : Nat)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile itemG
      (writeValue a.library.interpretation.formats profile itemG value) = some (value, [])) :
    Function.Injective (treeOpened a profile itemG depth) := by
  intro first second equal
  obtain ⟨position, value, siblings, ⟨⟩⟩ := first
  obtain ⟨position', value', siblings', ⟨⟩⟩ := second
  have read := congrArg (chunkOpening width) equal
  simp only [treeOpened, chunkOpening_openingChunk, Option.some.injEq] at read
  obtain ⟨positions, bytes, digests⟩ := TreeOpening.mk.inj read
  have digests := List.ofFn_inj.mp (List.reverse_inj.mp digests)
  have values : value = value' := by
    have written := congrArg (fun bytes : ByteArray =>
      readValue a.library.interpretation.formats profile itemG bytes.data.toList) bytes
    simp only [itemBytes, readsItems] at written
    exact (Prod.mk.inj (Option.some.inj written)).1
  have sides : siblings = siblings' :=
    funext fun level => digestOfValue_injective _ (congrFun digests level)
  subst values sides
  cases positions
  rfl

/-- The tree's hash asked is an operation of the tree's two ports. -/
theorem treeAsks_within (installed : TreeInstallation a.library.interpretation width)
    (asked : Asked width) :
    within [(leafHash width).key, (nodeHash width).key] (treeAsks a installed asked) = true := by
  cases asked <;> simp [within, treeAsks, QuodLibrary.Tree.leafAt, QuodLibrary.Tree.nodeAt]

/-- The tree's port reads the tree's hash asked as what was asked. -/
theorem treePort_asks (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (asked : Asked width)
    (inside : within [(leafHash width).key, (nodeHash width).key]
      (treeAsks a installed asked) = true) :
    ((treePort a.library.interpretation leafFound nodeFound).project
      ⟨treeAsks a installed asked, inside⟩).val = asked := by
  cases asked with
  | inl bytes =>
    have first : within [(leafHash width).key] (treeAsks a installed (.inl bytes)) = true := by
      simp [within, treeAsks, QuodLibrary.Tree.leafAt]
    dsimp only [treePort, Ideal.Port.join]
    rw [dite_eq_left_of_eq_true (eq_true first)]
    rfl
  | inr children =>
    obtain ⟨left, right⟩ := children
    have second : ¬ within [(leafHash width).key]
        (treeAsks a installed (.inr (left, right))) = true := by
      simp [within, treeAsks, QuodLibrary.Tree.nodeAt, leafHash, nodeHash]
    dsimp only [treePort, Ideal.Port.join]
    rw [dite_eq_right_of_eq_false (eq_false second)]
    show Sum.inr (cast _ (digestValue a.library.interpretation width left),
      cast _ (digestValue a.library.interpretation width right)) = _
    exact congrArg Sum.inr (Prod.ext (cast_back _ _ _) (cast_back _ _ _))

/-- At the tree's service, the table's hash is the tree's two ports. -/
theorem treeService_ports
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge) :
    a.hashPorts = [leafPort width, nodePort width] ∧
      HEq a.hashPort (treePort a.library.interpretation leafFound nodeFound) := by
  unfold ProviderTable.hashService QuodLibrary.Tree.oracle at served
  injection served with _ _ ports _ _ _ _ port
  exact ⟨ports, port⟩

/-- At the tree's service, the table's port reads the tree's hash asked as what was asked. -/
theorem treeHash_asks (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (asked : Asked width)
    (inside : within (a.hashPorts.map (·.operation)) (treeAsks a installed asked) = true) :
    (a.hashPort.project ⟨treeAsks a installed asked, inside⟩).val = asked := by
  obtain ⟨ports, port⟩ := treeService_ports a leafFound nodeFound served
  have general : ∀ (keys : List OperationKey)
      (port' : Ideal.Port a.library.interpretation keys (Asked width) (Digest width))
      (sameKeys : keys = [(leafHash width).key, (nodeHash width).key])
      (samePort : HEq port' (treePort a.library.interpretation leafFound nodeFound))
      (inside' : within keys (treeAsks a installed asked) = true),
      (port'.project ⟨treeAsks a installed asked, inside'⟩).val = asked := by
    intro keys port' sameKeys samePort inside'
    subst sameKeys
    cases samePort
    exact treePort_asks a installed leafFound nodeFound asked inside'
  exact general _ a.hashPort (by rw [ports]; rfl) port inside

/-- The leaf that the tree's reading of an opening of code opens at a position: the item's
bytes, where the opening is at that position. -/
theorem treeClaimed (profile : Nat) (itemG : GroundTy) (depth : Nat)
    (opening : El a.library.interpretation.carrier
      (.tuple [.nat, itemG, .sequence depth fun _ => digestType width])) (position : Nat) :
    (treeChecking (chunkOpenings width) (treeLayout a.library.interpretation profile)).claimed
        (treeOpened a profile itemG depth opening) position =
      if (show Nat from opening.1) = position then
        some (itemBytes a.library.interpretation profile itemG opening.2.1)
      else none := by
  simp only [treeChecking, treeOpened, chunkOpenings, chunkOpening_openingChunk, Option.bind_some]

/-- The reply of the bytes of an item is the item, at a label whose answer type is the item's,
where the format of the item reads back what it writes. -/
theorem treeReply (profile : Nat) (itemG : GroundTy)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile itemG
      (writeValue a.library.interpretation.formats profile itemG value) = some (value, []))
    (label : OracleLabel) (answerIs : label.answer v = itemG)
    (position : QueryPosition a.library.interpretation label)
    (value : El a.library.interpretation.carrier itemG) :
    (treeLayout a.library.interpretation profile).reply label position
        (itemBytes a.library.interpretation profile itemG value) =
      cast (congrArg (El a.library.interpretation.carrier) answerIs.symm) value := by
  have general : ∀ (type : GroundTy) (equal : itemG = type)
      (otherwise : El a.library.interpretation.carrier type),
      (chunkReader a.library.interpretation profile type
          (writeValue a.library.interpretation.formats profile itemG value)).getD otherwise =
        cast (congrArg (El a.library.interpretation.carrier) equal) value := by
    intro type equal otherwise
    subst equal
    simp [chunkReader, readsItems]
  simp only [treeLayout, itemBytes]
  exact general _ answerIs.symm _

/-- **The law of the check of a path, at the tree's share**: the meaning of the check of code
at a root and an opening is the theory's check of what they read as, its queries asked as the
unit's operations. -/
theorem treeCheck_law (installed : TreeInstallation a.library.interpretation width)
    (profile : Nat) (item : Ty) (depth : Nat) (label : OracleLabel)
    (deep : vectorDepth v label = depth)
    (answer : ∀ asked,
      El a.library.interpretation.carrier (treeAsks a installed asked).reply = Digest width)
    (root : El a.library.interpretation.carrier (digestType width)) (position : Nat)
    (value : El a.library.interpretation.carrier (item.eval [] [] []))
    (siblings : Fin depth → El a.library.interpretation.carrier (digestType width)) :
    meaning a.library.interpretation (pathCheckAt profile width item) [depth]
        [encode a.library.interpretation.carrier _ root,
          openingValue position (encode a.library.interpretation.carrier _ value)
            (List.ofFn siblings)] =
      (fun outcome : Option PUnit => Val.bool outcome.isSome) <$>
        simulateQ (⟨fun asked => cast (answer asked) <$> perform (treeAsks a installed asked)⟩ :
          QueryImpl (Asked width →ₒ Digest width) (Process a.library.interpretation))
          ((treeChecking (chunkOpenings width) (treeLayout a.library.interpretation profile)).verify
            label (digestOfValue a.library.interpretation width root)
            (treeOpened a profile (item.eval [] [] []) depth
              (position, value, siblings, ()))).run := by
  have law := pathCheck_meaning installed profile item value position (List.ofFn siblings) root
  rw [List.length_ofFn] at law
  rw [law]
  unfold pathTheory
  simp only [treeLayout, deep, checkOpening, treeOpened, chunkOpenings,
    chunkOpening_openingChunk, List.length_reverse, List.length_ofFn, and_true, itemBytes]
  by_cases inside : position < 2 ^ depth
  · simp only [inside, ↓reduceIte]
    have sides : (List.ofFn fun level =>
        digestOfValue a.library.interpretation width (siblings level)).reverse =
        ((List.ofFn siblings).reverse).map (digestOfValue a.library.interpretation width) := by
      rw [List.map_reverse, List.map_ofFn]
      rfl
    rw [run_compare, simulateQ_map, sides,
      simulate_pathRoot a.library.interpretation installed _ (fun _ => rfl) (fun _ _ => rfl)]
    simp only [Functor.map_map]
    congr 1
    funext computed
    by_cases equal : digestOfValue a.library.interpretation width computed =
      digestOfValue a.library.interpretation width root
    · rw [ite_eq_left equal, decide_eq_true ((bytesOf_iff _ computed root).mpr equal)]
      rfl
    · rw [ite_eq_right equal, decide_eq_false (mt (bytesOf_iff _ computed root).mp equal)]
      rfl
  · simp [inside]

/-- **The share of the binary hash tree**, at an installation of its unit, at the tree's service
as the table's second, at a kind of fixed vectors that the vocabulary declares, and where the
format of an item reads back what it writes. -/
noncomputable def treeShare (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (profile : Nat) (kind : KindDecl) (item : Ty) (length : Nat)
    (shaped : vectorKind? kind = some (item, length))
    (declared : v.kind? kind.key = some kind)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, [])) :
    CommitmentShare a (treeCode profile width item length)
      (treeChecking (chunkOpenings width) (treeLayout a.library.interpretation profile))
      ⟨kind.key, [], []⟩ where
  holds := installed.holds
  comG := digestType width
  itemG := item.eval [] [] []
  more := [.sequence (depthOf length) fun _ => digestType width]
  com_eval := digest_eval width
  opening_eval := fun naturals families indices =>
    (openedType_eval width item (depthOf length) naturals families indices).trans (by
      rw [(vectorShape shaped).closed])
  sizes := [depthOf length]
  sized := fun naturals indices => sized_literals naturals indices [depthOf length]
  readCom := digestOfValue a.library.interpretation width
  readOpened := treeOpened a profile (item.eval [] [] []) (depthOf length)
  comBack := fun value =>
    (decode a.library.interpretation.carrier (digestType width) value).map
      (digestOfValue a.library.interpretation width)
  openedBack := fun value =>
    (readOpening a.library.interpretation profile width (item.eval [] [] []) value).map
      openingChunk
  comBack_encode := fun com => by rw [decode_encode]; rfl
  openedBack_encode := readOpening_encode a profile _ _
  opened_injective := treeOpened_injective a profile _ _ readsItems
  same_law := fun left right => by
    rw [show (treeCode profile width item length).same = (same width).key from rfl,
      installed.same]
    simp only [bytesOf_iff]
  asks := treeAsks a installed
  asks_within := fun asked => by
    rw [(treeService_ports a leafFound nodeFound served).1]
    exact treeAsks_within a installed asked
  asks_port := fun asked => treeHash_asks a installed leafFound nodeFound served asked _
  check_law := fun root opening => by
    obtain ⟨position, value, siblings, ⟨⟩⟩ := opening
    exact (congrArg (fun opening => meaning a.library.interpretation
        (pathCheckAt profile width item) [depthOf length]
        [encode a.library.interpretation.carrier _ root, opening])
      (encode_opening a.library.interpretation _ _ position value siblings)).trans
      (treeCheck_law a installed profile item (depthOf length) _
        (vectorDepth_of_vectorKind shaped declared) _ root position value siblings)
  leafOf := itemBytes a.library.interpretation profile (item.eval [] [] [])
  claimed_law := treeClaimed a profile _ _
  answerIs := ((vectorShape shaped).types declared).1
  reply_law := treeReply a profile _ readsItems _ ((vectorShape shaped).types declared).1
  index_law := fun _ => rfl

end TreeShare

/-! ## The law of the provider's code at the tree -/

section TreeLaw

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}

/-- **The law of the provider's code at the tree**, from the one law of the provider's code at
the tree's code and the tree's share. At a view of an assembly whose first service is the
line's hash at the deployment's sizes, supplied by the line's unit, and whose second is the
tree's hash, installed; at a kind of fixed vectors of an item and a length that the vocabulary
declares; with the premises of the one law at the verifier that the tree's reader gives; and
where the format of an item at the profile reads back what it writes, so that a leaf answers
the item it holds: the hearing under the receipt, the verdict after it and the verifier obey the
law of the provider's code, over the tree provider at chunks, the tree's read-back, the kind's
label and the openings of each handle. -/
noncomputable def treeCodeLaw
    (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))
    [∀ type, SampleableType (CoinOf a.library.interpretation type)]
    (valid : a.assembly.valid = true)
    (lineFound : v.operationInScope? (hash lineWidth lineCapacity).key =
      some (hash lineWidth lineCapacity))
    (lineServed : a.lineService = Ideal.Recipe.oracle a.lineName a.lineCharge
      [port lineWidth lineCapacity] (linePort a.library.interpretation lineFound))
    (lineSupplied : QuodLibrary.Transport.entry a.library.carrier lineWidth lineCapacity ∈
      a.library.units)
    (installed : TreeInstallation a.library.interpretation width)
    (leafFound : v.operationInScope? (leafHash width).key = some (leafHash width))
    (nodeFound : v.operationInScope? (nodeHash width).key = some (nodeHash width))
    (served : a.hashService =
      oracle a.library.interpretation leafFound nodeFound a.hashName a.hashCharge)
    (purpose : List UInt8) (profile handles openings : Nat)
    (signature : DescriptionSignature) (hearer decision : Resolved) (kind : KindDecl)
    (item : Ty) (length : Nat) (shaped : vectorKind? kind = some (item, length))
    (declared : v.kind? kind.key = some kind)
    (verify : Resolved)
    (inHand : providerInHand (treeCode profile width item length) purpose profile lineWidth
      lineCapacity handles openings signature hearer decision kind item length = some verify)
    (checked : verify.checked v = true)
    (naturals : List Nat) (counted : naturals.length = signature.naturals) (claim : GroundTy)
    (typed : signature.claim.eval naturals [] [] = claim)
    (claimData : claim.isData = true) (hearerChecked : hearer.checked v = true)
    (hearerPlain : hearer.makesNoHandle = true)
    (line : Line (List UInt8 × El a.library.interpretation.carrier claim) (List UInt8) ByteArray)
    (writes : line.write = taggedLine a.library.interpretation
      (providerRoot (treeCode profile width item length) purpose profile lineWidth lineCapacity
        handles openings signature hearer decision kind item length) profile naturals claim)
    (kindAt : El a.library.interpretation.carrier claim →
      List (Heard (List UInt8) OracleLabel (Name OracleLabel)) → Option (Option OracleLabel))
    (kinds : (namesOf a.library.interpretation profile hearer decision naturals
      claim).KindsByPlace kindAt)
    (bounded : ∀ stated, ((namesOf a.library.interpretation profile hearer decision naturals
      claim).hearing stated).HandlesAtMost handles)
    (canonical : a.library.interpretation.formats.canonical profile)
    (readsItems : ∀ value, readValue a.library.interpretation.formats profile (item.eval [] [] [])
      (writeValue a.library.interpretation.formats profile (item.eval [] [] []) value) =
        some (value, [])) :
    ProviderCodeLaw a (treeProvider a.library.interpretation profile width)
      (heardBack a.library.interpretation profile (item.eval [] [] []) ⟨kind.key, [], []⟩ width)
      (openingsAt ⟨kind.key, [], []⟩ openings) profile hearer decision
      (hearingUnder (treeCode profile width item length) (Deployment.codeVocabulary decision)
        signature hearer
        (receiptOf (treeCode profile width item length) (Deployment.codeVocabulary decision)
          handles openings kind) handles openings)
      (verdictUnder (treeCode profile width item length) (Deployment.codeVocabulary decision)
        signature
        (decidingUnder (treeCode profile width item length) (Deployment.codeVocabulary decision)
          signature decision
          (answersOf (treeCode profile width item length) (Deployment.codeVocabulary decision)
            handles openings kind item length) handles openings)
        handles openings)
      verify naturals claim line :=
  providerCodeLaw a valid lineFound lineServed lineSupplied (treeCode profile width item length)
    (treeChecking (chunkOpenings width) (treeLayout a.library.interpretation profile))
    (treeProver (chunkOpenings width) (treeLayout a.library.interpretation profile))
    purpose profile handles openings signature hearer decision kind item length shaped
    (treeShare a installed leafFound nodeFound served profile kind item length shaped declared
      readsItems)
    rfl verify inHand checked naturals counted claim typed claimData hearerChecked hearerPlain
    line writes kindAt kinds bounded canonical

end TreeLaw

end

end QuodLibrary.Tree
