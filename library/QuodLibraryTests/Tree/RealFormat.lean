module

import QuodLibraryTests.Tree.Provider

/-! The law of the provider's code at the tree, at a format that reads real bytes.

The format of the test is a byte format: every primitive type is a byte, written as itself and
read as the first byte of what follows. It is canonical (it accepts no bytes but what it writes)
and it reads back what it writes, both proved from its definition; so the two premises of the
law on the formats are met by a format that reads values, and not only by one that reads
nothing.

The law of the provider's code at the binary hash tree (`treeCodeLaw`) is instantiated at a kind
of vectors of two bytes, at digests of 32 bytes and a line of width 32 and capacity 4, with a
hearer that hears the commitment of the vector and draws a position, a decision that asks the
byte at that position, at most two handles and four openings of each. At the same library, the
law is instantiated again at a kind of vectors of 2^20 bytes, whose tree has depth twenty.

The control is a format that reads the low seven bits of a byte: it reads back what it writes at
values below 128, but it is not canonical, since it reads the byte 128 as the value 0, which it
writes as the byte 0; so two chunks read as one value of the item, and reading back is not
enough for the premise that the formats are canonical. -/

namespace QuodLibraryTests.Tree.RealFormat

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider

/-! ## A format of real bytes, and its control -/

/-- A primitive type of bytes. -/
def byteDecl : TypeDecl := ⟨key% "byte", false⟩

/-- The item type: a byte. -/
def item : Ty := .primitive byteDecl.key

/-- The carriers: every primitive type is a byte. -/
abbrev carrier : Carriers := fun _ => Fin 256

/-- **A format that reads a real value**: a byte is written as itself, and read as the first
byte, leaving what follows. -/
def byteFormats : Formats carrier where
  write _ _ value := ⟨#[UInt8.ofNat value.val]⟩
  read _ _ bytes := match bytes.data.toList with
    | first :: rest => some (⟨first.toNat, first.toNat_lt⟩, ⟨rest.toArray⟩)
    | [] => none

/-- The byte format accepts no bytes but what it writes. -/
theorem byte_canonical (profile : Nat) : byteFormats.canonical profile := by
  intro key bytes value rest found
  obtain ⟨data⟩ := bytes
  obtain ⟨list⟩ := data
  cases list with
  | nil => cases found
  | cons first others =>
    simp only [byteFormats] at found
    cases found
    apply ByteArray.ext
    simp [byteFormats]

/-- The byte format reads back what it writes. -/
theorem byte_readsBack (profile : Nat) : byteFormats.readsBack profile := by
  intro key value rest
  obtain ⟨data⟩ := rest
  simp only [byteFormats]
  have : (⟨#[UInt8.ofNat value.val]⟩ ++ ⟨data⟩ : ByteArray).data.toList =
      UInt8.ofNat value.val :: data.toList := by
    simp
  rw [this]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · ext; simp
  · trivial

/-- **The control**: a format that reads the low seven bits of a byte. -/
def lowFormats : Formats (fun _ => Fin 128) where
  write _ _ value := ⟨#[UInt8.ofNat value.val]⟩
  read _ _ bytes := match bytes.data.toList with
    | first :: rest => some (⟨first.toNat % 128, Nat.mod_lt _ (by decide)⟩, ⟨rest.toArray⟩)
    | [] => none

/-- The control reads back what it writes. -/
theorem low_readsBack (profile : Nat) : lowFormats.readsBack profile := by
  intro key value rest
  obtain ⟨data⟩ := rest
  simp only [lowFormats]
  have : (⟨#[UInt8.ofNat value.val]⟩ ++ ⟨data⟩ : ByteArray).data.toList =
      UInt8.ofNat value.val :: data.toList := by
    simp
  rw [this]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · ext
    simp [Nat.mod_eq_of_lt (Nat.lt_trans value.isLt (by decide : 128 < 256)),
      Nat.mod_eq_of_lt value.isLt]
  · trivial

/-- The control is not canonical: it reads the byte 128 as the value 0, which it writes as the
byte 0. -/
theorem low_not_canonical : ¬ lowFormats.canonical 0 := by
  intro canonical
  have := canonical (key% "byte") ⟨#[128]⟩ ⟨0, by decide⟩ ⟨#[]⟩ rfl
  exact absurd (congrArg ByteArray.data this) (by decide)

-- Under the control, two chunks read as one value of the item.
example : readValue lowFormats 0 (.primitive (key% "byte")) [0] =
    readValue lowFormats 0 (.primitive (key% "byte")) [128] := rfl

/-! ## The law of the provider's code at vectors of real bytes -/

/-- The kind of vectors of two bytes. -/
def bytes2 : KindDecl where
  key := key% "bytes2"
  statics := ⟨0, []⟩
  payload := .sequence item (.literal 2)
  index := .bounded (.literal 2)
  answer := item
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 2], [item]⟩

example : vectorKind? bytes2 = some (item, 2) := by decide

/-- The kind of vectors of 2^20 bytes, whose tree has depth twenty. -/
def bytesLong : KindDecl where
  key := key% "bytesLong"
  statics := ⟨0, []⟩
  payload := .sequence item (.literal 1048576)
  index := .bounded (.literal 1048576)
  answer := item
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 1048576], [item]⟩

example : vectorKind? bytesLong = some (item, 1048576) := by decide
example : depthOf 2 = 1 ∧ depthOf 1048576 = 20 := by decide

/-- The label of the kind of two bytes. -/
def label : OracleLabel := ⟨bytes2.key, [], []⟩

/-- The declarations of the line's unit and of the tree's unit at 32 bytes, the byte and the
two kinds. -/
def joint : Vocabulary :=
  ⟨[byteDecl], [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash 32 4, leafHash 32, nodeHash 32], [bytes2, bytesLong]⟩

/-- A unit that owns the byte and the two kinds. -/
def kindUnit : UnitSpec carrier where
  declarations :=
    ⟨⟨key% "bytes", 1⟩, ⟨[byteDecl], [], [], [bytes2, bytesLong]⟩,
      ⟨[byteDecl], [], [], [bytes2, bytesLong]⟩⟩
  functions := ()

/-- The library of the line's unit, the tree's unit and the kinds', at the byte format. -/
def library : Library joint where
  checked := by decide +kernel
  carrier := carrier
  inhabited := fun _ => ⟨0⟩
  units := [QuodLibrary.Transport.entry _ 32 4, QuodLibrary.Tree.entry _ 32, kindUnit]
  formats := byteFormats
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

abbrev L := library.interpretation

theorem lineFound : joint.operationInScope? (QuodLibrary.Transport.hash 32 4).key =
    some (QuodLibrary.Transport.hash 32 4) := by decide +kernel
theorem leafFound : joint.operationInScope? (leafHash 32).key = some (leafHash 32) := by
  decide +kernel
theorem nodeFound : joint.operationInScope? (nodeHash 32).key = some (nodeHash 32) := by
  decide +kernel

/-- The model of the line's hash and the tree's hash, as a table of two services. -/
noncomputable def table :
    ProviderTable joint ByteArray (QuodLibrary.Transport.Seed 32 4) (Asked 32) (Digest 32) where
  library := library
  sampling := ⟨fun _ _ => inferInstanceAs (SampleableType (Fin 256))⟩
  lineName := key% "line"
  lineCharge := key% "line"
  linePorts := [QuodLibrary.Transport.port 32 4]
  linePort := QuodLibrary.Transport.linePort L lineFound
  hashName := key% "tree"
  hashCharge := key% "tree"
  hashPorts := [leafPort 32, nodePort 32]
  hashPort := treePort L leafFound nodeFound

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf joint) :
    SampleableType (CoinOf table.library.interpretation type) := table.sampling.uniform type
attribute [local instance] coins

theorem valid : table.assembly.valid = true := by decide +kernel

/-- The installation of the tree's unit at the library. -/
theorem installed : TreeInstallation L 32 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A handle of the kind. -/
def handleTy : Ty := .handle bytes2.key [] []

/-- The transcript of the stage: the handle and a position drawn. -/
def transcript : Ty := .tuple [handleTy, .bounded (.literal 2)]

/-- A hearer that hears the commitment of a vector of two bytes and draws a position. -/
def hearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcript,
          ⟨[Core.coin.key, .ofKind bytes2.key .receive], []⟩⟩
        body := .mk [
          .op handleTy (.ofKind bytes2.key .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .compute transcript (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the byte at the position drawn. -/
def decision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcript], Core.unit, ⟨[.ofKind bytes2.key .query], []⟩⟩
        body := .mk [
          .compute handleTy (.project 0 0),
          .compute (.bounded (.literal 2)) (.project 1 1),
          .op item (.ofKind bytes2.key .query) ⟨[], []⟩ [1, 0],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def stage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, transcript, ⟨[.ofKind bytes2.key .query], []⟩⟩

/-- The verifier in hand at the kind, as the reader gives it, at two handles of four openings. -/
def inHand : Resolved :=
  (providerInHand (treeCode 0 32 item 2) [] 0 32 4 2 4 stage hearer decision bytes2 item 2).get
    (by decide +kernel)

theorem inHand_some : providerInHand (treeCode 0 32 item 2) [] 0 32 4 2 4 stage hearer decision
    bytes2 item 2 = some inHand := (Option.some_get _).symm

/-- The claim of the stage. -/
abbrev stated : GroundTy := stage.claim.eval [] [] []

/-- What the hearer hears at a place: the commitment of the kind first, and then nothing more. -/
def kinds (_ : El L.carrier stated)
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some (some label)
  | _ => none

/-- The hearing of an operation performed. -/
theorem hearingOfBy_perform {Message β : Type} (read : Reader L Message)
    (operation : Operation L) (change : El L.carrier operation.reply → β) :
    hearingOfBy L read (change <$> perform operation) =
      hearingAtBy L read operation fun reply => .done (change reply) := rfl

/-- **The hearer's kinds are fixed by place**: it hears the commitment of the kind, then draws
its coin and ends. -/
theorem hearer_kinds : (namesOf L 0 hearer decision [] stated).KindsByPlace kinds := by
  intro claim
  simp only [namesOf]
  unfold hearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨some label, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
    · dsimp only
      split
      · rename_i value found
        exact absurd ((heardChunk_handle L 0 label message other).symm.trans found)
          (by simp)
      · rfl
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => rfl
        · trivial
      · trivial
  · trivial

/-- The hearer hears at most one commitment, within the two handles that the receipt keeps. -/
theorem hearer_handlesAtMost (claim : El L.carrier stated) :
    ((namesOf L 0 hearer decision [] _).hearing claim).HandlesAtMost 2 := by
  simp only [namesOf]
  unfold hearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => trivial
        · trivial
      · trivial
  · trivial

/-- Two claims of the stage are equal: the claim is the unit. -/
@[instance_reducible]
def statedEquality : DecidableEq (El table.library.interpretation.carrier stated) :=
  fun _ _ => isTrue rfl
attribute [local instance] statedEquality

/-- A claim of the stage is written one to one: it is the unit. -/
theorem stated_written : Function.Injective (writeValue L.formats 0 stated) := fun _ _ _ => rfl

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def line : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (providerRoot (treeCode 0 32 item 2) [] 0 32 4 2 4 stage hearer
      decision bytes2 item 2) 0 [] stated) (taggedLine_injective L _ 0 [] stated stated_written)

/-- The format of the item reads back what it writes, from the one law of the byte format. -/
theorem readsItems (value : El table.library.interpretation.carrier (item.eval [] [] [])) :
    readValue table.library.interpretation.formats 0 (item.eval [] [] [])
      (writeValue table.library.interpretation.formats 0 (item.eval [] [] []) value) =
        some (value, []) := by
  have read : ∀ byte : Fin 256, (byteFormats.read 0 byteDecl.key
      (byteFormats.write 0 byteDecl.key byte)).map (fun found => (found.1, found.2.data.toList)) =
        some (byte, []) := fun byte => by
    have whole := byte_readsBack 0 byteDecl.key byte ⟨#[]⟩
    rw [show ∀ bytes : ByteArray, bytes ++ ⟨#[]⟩ = bytes from
      fun bytes => ByteArray.append_empty] at whole
    rw [whole]
    rfl
  exact read value

/-- **The law of the provider's code at vectors of bytes of a real format**: the format is
canonical and reads back what it writes, both proved of it. -/
noncomputable def realLaw :=
  treeCodeLaw table valid lineFound rfl (List.Mem.head _) installed leafFound nodeFound
    rfl [] 0 2 4 stage hearer decision bytes2 item 2 (by decide) inHand inHand_some
    (by decide +kernel) [] rfl _ rfl
    (by decide +kernel) (by decide +kernel)
    line rfl kinds hearer_kinds hearer_handlesAtMost (byte_canonical 0) readsItems

-- The item's bytes in the leaf of the tree: the byte itself.
example : writeValue L.formats 0 (item.eval [] [] []) (7 : Fin 256) = [7] := rfl

/-! ## The law at a tree of depth twenty

The same law at the same library, at the kind of vectors of 2^20 bytes: the hearer hears the
commitment of such a vector and draws a position below 2^20, and the decision asks the byte
there, so the tree's read-back is at the depth twenty. -/

/-- The label of the kind of 2^20 bytes. -/
def longLabel : OracleLabel := ⟨bytesLong.key, [], []⟩

/-- A handle of the kind of 2^20 bytes. -/
def longHandle : Ty := .handle bytesLong.key [] []

/-- The position drawn: below 2^20. -/
def longPosition : Ty := .bounded (.literal 1048576)

/-- The transcript of the stage: the handle and a position drawn. -/
def longTranscript : Ty := .tuple [longHandle, longPosition]

/-- A hearer that hears the commitment of a vector of 2^20 bytes and draws a position. -/
def longHearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], longTranscript,
          ⟨[Core.coin.key, .ofKind bytesLong.key .receive], []⟩⟩
        body := .mk [
          .op longHandle (.ofKind bytesLong.key .receive) ⟨[], []⟩ [],
          .op longPosition Core.coin.key ⟨[], [longPosition]⟩ [],
          .compute longTranscript (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the byte at the position drawn. -/
def longDecision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, longTranscript], Core.unit,
          ⟨[.ofKind bytesLong.key .query], []⟩⟩
        body := .mk [
          .compute longHandle (.project 0 0),
          .compute longPosition (.project 1 1),
          .op item (.ofKind bytesLong.key .query) ⟨[], []⟩ [1, 0],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def longStage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, longTranscript, ⟨[.ofKind bytesLong.key .query], []⟩⟩

/-- The verifier in hand at the kind of 2^20 bytes, at two handles of four openings. -/
def longInHand : Resolved :=
  (providerInHand (treeCode 0 32 item 1048576) [] 0 32 4 2 4 longStage longHearer longDecision
    bytesLong item 1048576).get (by decide +kernel)

theorem longInHand_some : providerInHand (treeCode 0 32 item 1048576) [] 0 32 4 2 4 longStage
    longHearer longDecision bytesLong item 1048576 = some longInHand := (Option.some_get _).symm

/-- What the hearer hears at a place: the commitment of the kind first, and then nothing more. -/
def longKinds (_ : El L.carrier stated)
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some (some longLabel)
  | _ => none

/-- **The hearer's kinds are fixed by place**: it hears the commitment of the kind, then draws
its coin and ends. -/
theorem longHearer_kinds :
    (namesOf L 0 longHearer longDecision [] stated).KindsByPlace longKinds := by
  intro claim
  simp only [namesOf]
  unfold longHearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨some longLabel, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
    · dsimp only
      split
      · rename_i value found
        exact absurd ((heardChunk_handle L 0 longLabel message other).symm.trans found)
          (by simp)
      · rfl
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => rfl
        · trivial
      · trivial
  · trivial

/-- The hearer hears at most one commitment, within the two handles that the receipt keeps. -/
theorem longHearer_handlesAtMost (claim : El L.carrier stated) :
    ((namesOf L 0 longHearer longDecision [] _).hearing claim).HandlesAtMost 2 := by
  simp only [namesOf]
  unfold longHearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => trivial
        · trivial
      · trivial
  · trivial

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def longLine : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (providerRoot (treeCode 0 32 item 1048576) [] 0 32 4 2 4
      longStage longHearer longDecision bytesLong item 1048576) 0 [] stated)
    (taggedLine_injective L _ 0 [] stated stated_written)

/-- **The law of the provider's code at vectors of 2^20 bytes of a real format.** -/
noncomputable def longLaw :=
  treeCodeLaw table valid lineFound rfl (List.Mem.head _) installed leafFound nodeFound
    rfl [] 0 2 4 longStage longHearer longDecision bytesLong item 1048576 (by decide)
    longInHand longInHand_some (by decide +kernel) [] rfl _ rfl
    (by decide +kernel) (by decide +kernel)
    longLine rfl longKinds longHearer_kinds longHearer_handlesAtMost (byte_canonical 0)
    readsItems

end QuodLibraryTests.Tree.RealFormat
