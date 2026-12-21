module

public import QuodLibrary.Provider.Prover.Complete
public import QuodLibrary.Tree.Speaks
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Semantics.Signature
public import Demonstrandum.Semantics.Steps
public import DemonstrandumTests.Support.KernelRfl

/-! The format of an item inside the chunk of an opening.

The law of the prover's code (`treeProverLaw`) asks that the chunk of an opening, as the prover's
code writes it, reads back what it writes. This is the control of that condition: a format of a
primitive item that writes no byte and reads only where nothing follows. It accepts nothing but
what it writes, and an item alone reads back what it writes; in the chunk of an opening of a
vector of two items the digest of a sibling follows the item, and the read fails. At a stage that
says one vector and draws no coin, every other condition of the law holds and the compiled
interaction is complete with no error, yet the honest run of the prover and the verifier in hand
refuses, so the law does not hold there (`law_fails`). With the read changed to leave what
follows, the chunk reads back and the same run accepts. -/

namespace QuodLibraryTests.Tree.OpeningFormat

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider

@[expose] public section

/-- A primitive type of one element. -/
def atom : TypeDecl := ⟨key% "atom", false⟩

/-- The type of an item: the primitive. -/
def item : Ty := .primitive atom.key

/-- The kind of vectors of two items. -/
def pair : KindDecl where
  key := key% "pair"
  statics := ⟨0, []⟩
  payload := .sequence item (.literal 2)
  index := .bounded (.literal 2)
  answer := item
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 2], [item]⟩

/-- The label of the kind. -/
def label : OracleLabel := ⟨pair.key, [], []⟩

/-- The vocabulary: the line's and the tree's, with the primitive and the kind. -/
def joint : Vocabulary :=
  ⟨[atom], [QuodLibrary.Transport.same, bit, same 1, QuodLibrary.Transport.slot, inside,
    QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked, siblingPlace],
    [QuodLibrary.Transport.hash 1 1, leafHash 1, nodeHash 1], [pair]⟩

/-- The unit that declares the primitive and the kind. -/
def pairUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "pair", 1⟩, ⟨[atom], [], [], [pair]⟩, ⟨[atom], [], [], [pair]⟩⟩
  functions := ()

/-- The formats of the primitive: it writes no byte, and it reads its one element where nothing
follows, or everywhere, leaving what follows, where `leaves` is set. -/
def formatsAt (leaves : Bool) : Formats (fun _ => Unit) where
  write _ _ _ := ⟨#[]⟩
  read _ _ bytes := if leaves || bytes.isEmpty then some ((), bytes) else none

/-- The library at the formats. -/
def libraryAt (leaves : Bool) : Library joint where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, QuodLibrary.Tree.entry _ 1, pairUnit]
  formats := formatsAt leaves
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The interpretation at the formats. -/
abbrev interpretationAt (leaves : Bool) := (libraryAt leaves).interpretation

/-- The interpretation at the format that reads only where nothing follows. -/
abbrev L := interpretationAt false

theorem lineFound : joint.operationInScope? (QuodLibrary.Transport.hash 1 1).key =
    some (QuodLibrary.Transport.hash 1 1) := by decide +kernel

theorem leafFound : joint.operationInScope? (leafHash 1).key = some (leafHash 1) := by
  decide +kernel

theorem nodeFound : joint.operationInScope? (nodeHash 1).key = some (nodeHash 1) := by
  decide +kernel

/-- The seeds of the line's hash. -/
abbrev Seeds := QuodLibrary.Transport.Seed 1 1

/-- The tree's hash. -/
abbrev Hash := TreeHash ByteArray (Digest 1)

/-- The table of the two services at the formats. -/
noncomputable def tableAt (leaves : Bool) :
    ProviderTable joint ByteArray Seeds (Asked 1) (Digest 1) where
  library := libraryAt leaves
  sampling := ⟨fun _ _ => inferInstanceAs (SampleableType Unit)⟩
  lineName := key% "line"
  lineCharge := key% "line"
  linePorts := [QuodLibrary.Transport.port 1 1]
  linePort := QuodLibrary.Transport.linePort (interpretationAt leaves) lineFound
  hashName := key% "tree"
  hashCharge := key% "tree"
  hashPorts := [leafPort 1, nodePort 1]
  hashPort := treePort (interpretationAt leaves) leafFound nodeFound

/-- The table at the format that reads only where nothing follows. -/
noncomputable abbrev table := tableAt false

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf joint) :
    SampleableType (CoinOf table.library.interpretation type) := table.sampling.uniform type

attribute [local instance] coins

theorem valid : table.assembly.valid = true := by decide +kernel

/-- The tree's unit is installed with its functions at their meanings. -/
theorem installed : TreeInstallation L 1 :=
  TreeInstallation.ofLibrary (libraryAt false) (by decide +kernel)
    (List.Mem.tail _ (List.Mem.head _))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prover's function is installed: the library holds the tree's unit. -/
theorem proverInstalled : TreeProverInstallation L 1 :=
  TreeProverInstallation.ofLibrary (libraryAt false) (by decide +kernel)
    (List.Mem.tail _ (List.Mem.head _))

/-! ## The format alone -/

/-- Both formats accept nothing but what they write. -/
theorem canonical (leaves : Bool) : (interpretationAt leaves).formats.canonical 0 := by
  intro key bytes value rest found
  change (if leaves || bytes.isEmpty then some ((), bytes) else none) = some (value, rest)
    at found
  split at found
  · cases found
    change bytes = (⟨#[]⟩ : ByteArray) ++ bytes
    cases bytes with | mk data => cases data; rfl
  · contradiction

/-- Under both formats an item alone reads back what it writes. -/
theorem readsItems (leaves : Bool)
    (value : El (interpretationAt leaves).carrier (item.eval [] [] [])) :
    readValue (interpretationAt leaves).formats 0 (item.eval [] [] [])
      (writeValue (interpretationAt leaves).formats 0 (item.eval [] [] []) value) =
        some (value, []) := by
  cases leaves <;> rfl

/-- **The condition fails at the format that reads only where nothing follows**: the chunk of an
opening of a vector of two items does not read back, the digest of the sibling following the
item. -/
theorem opening_unread :
    ¬∀ opening, readValue L.formats 0 ((openedType 1 item (depthOf 2)).eval [] [] [])
      (writeValue L.formats 0 ((openedType 1 item (depthOf 2)).eval [] [] []) opening) =
        some (opening, []) := by
  rw [openedType_eval]
  intro reads
  have read := reads ((0 : Nat), (), (fun _ _ => (0 : Fin 256)), ())
  cases (show _ = none by kernel_rfl).symm.trans read

/-- **The condition holds at the format that leaves what follows**, at every width and depth:
the item reads back before any bytes. -/
theorem opening_read (width depth : Nat) :
    ∀ opening, readValue (interpretationAt true).formats 0
      ((openedType width item depth).eval [] [] [])
      (writeValue (interpretationAt true).formats 0
        ((openedType width item depth).eval [] [] []) opening) = some (opening, []) :=
  opened_readsBack _ 0 width item depth fun value rest => by
    cases value
    rfl

/-! ## The stage -/

/-- The hearer: it hears one commitment of the kind and gives its handle. -/
def hearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], pair.handle, ⟨[.ofKind pair.key .receive], []⟩⟩
        body := .mk [.op pair.handle (.ofKind pair.key .receive) ⟨[], []⟩ []] 0 } 0 [] [] [] []

/-- The decision: it asks nothing and accepts. -/
def decision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pair.handle], Core.unit, ⟨[], []⟩⟩
        body := .mk [] 1 } 0 [] [] [] []

/-- The stage: the claim is the unit, the transcript is the handle, and there is no coin. -/
def stage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, pair.handle, ⟨[], []⟩⟩

/-- What the speaking group gives: the transcript. -/
def spoken : Ty := .tuple [pair.handle]

/-- The speaking group's program: of the claim and a vector, it says the vector as the kind's
oracle message and gives the handle. -/
def speaker : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pair.payload], spoken, ⟨[.ofKind pair.key .send], []⟩⟩
        body := .mk [.op pair.handle (.ofKind pair.key .send) ⟨[], []⟩ [0],
          .compute spoken (.tuple [0])] 0 } 0 [] [] [] []

/-- The relation of the stage: every claim and witness are related. -/
def relation : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, pair.payload], .bool, ⟨[], []⟩⟩
        body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- The verifier in hand at the kind, with one handle and one opening, as the reader gives
it. -/
def inHand : Resolved :=
  (providerInHand (treeCode 0 1 item 2) [] 0 1 1 1 1 stage hearer decision pair item 2).get (by
      decide +kernel)

/-- The prover in hand at the kind, as the reader gives it. -/
def proveInHand : Resolved :=
  (proverInHand [] 0 1 1 1 1 1 stage hearer decision speaker pair item 2).get
    (by decide +kernel)

/-- The root of the verifier's line. -/
def root := providerRoot (treeCode 0 1 item 2) [] 0 1 1 1 1 stage hearer decision pair item 2

theorem inHand_checked : inHand.checked joint = true := by decide +kernel

theorem inHand_stopFree : inHand.stopFree = true := by decide +kernel

/-- The claim of the stage. -/
abbrev stated : GroundTy := .tuple []

/-- The witness's type at the stage. -/
abbrev witnessType : GroundTy := pair.payload.eval [] [] []

/-- A tag, the claim and a vector. -/
def input : ElAll L.carrier [.bytes, stated, witnessType] := (⟨#[]⟩, (), (fun _ => ()), ())

/-! ## The compiled interaction is complete -/

/-- A message of the wire at names. -/
abbrev Message := Heard (List UInt8) OracleLabel (Name OracleLabel)

/-- The view that the hearing gives: the handle of the first commitment. -/
def view : Val L.carrier := .handle pair.key [] [] 0

/-- What the hearer does with the one message that it hears. -/
def receive (message : Message) :
    Hearing Message (CoinTypeOf joint) (CoinOf L) (Val L.carrier) :=
  match heardChunk L 0 (pair.handle.eval [] [] []) message with
  | some heard => .done (encode L.carrier (pair.handle.eval [] [] []) heard)
  | none => .reject

theorem hearing_eq (claim : El L.carrier stated) :
    (namesOf L 0 hearer decision [] stated).hearing claim = .hear receive := by
  kernel_rfl

/-- The stage's interaction at names hears at most one commitment. -/
theorem handlesAtMost (claim : El L.carrier stated) :
    ((namesOf L 0 hearer decision [] stated).hearing claim).HandlesAtMost 1 := by
  rw [hearing_eq]
  refine ⟨fun _ => ?_, fun _ _ => ⟨(fun impossible => nomatch impossible), ?_⟩⟩ <;>
    unfold receive <;> split <;> exact True.intro

/-- A tagged claim. -/
abbrev Tagged := List UInt8 × El L.carrier stated

/-- The hearing at leaf payloads draws no coin, so the slots permit it. -/
theorem permitted (tagged : Tagged) :
    (payloadHearing table (chunkChecking L 0 1) 0 hearer decision [] stated tagged).permits
      (fun type => slotSupports 1 type = true) 1 := by
  change ((namesOf L 0 hearer decision [] stated).hearing tagged.2).positioned
    (Handle := Provider.Unsalted (TreePayload L 0)) [] |>.permits _ 1
  rw [hearing_eq]
  intro message
  change (Hearing.positioned _ (receive (message.named 0))).permitsWithin _ 1 1
  unfold receive
  split <;> exact True.intro

/-- The leaves of a vector, as the commitment hashes them. -/
def leaves (known : El L.carrier witnessType) : TreePayload L 0 label :=
  vectorLeaves L 0 2 label (encode L.carrier witnessType known)

/-- The speaking group at names: it says the leaves and gives the handle. -/
def wire (known : El L.carrier witnessType) : PayloadSpeaking L (TreePayload L 0) (Val L.carrier) :=
  Speaking.say (.oracle label ((), leaves known)) >>= fun _ => pure (.tuple [view])

theorem speaker_wire (tagged : Tagged) (known : El L.carrier witnessType) :
    namesSpeaking L 0 label (vectorLeaves L 0 2 label) (meaning L speaker ([] ++ List.range 0)
      [encode L.carrier stated tagged.2, encode L.carrier witnessType known]) = wire known := by
  kernel_rfl

/-- The transcript at payloads of the one vector said compiles: the ideal decision accepts it
and asks nothing. -/
theorem compiles (tagged : Tagged) (known : El L.carrier witnessType) :
    (treeProvider L 0 1).Compiles (openingsAt label 1)
      (taggedNames table 0 hearer decision [] stated) tagged
      (view, [⟨label, ((), leaves known)⟩]) view := by
  refine ⟨rfl, ⟨.tuple [], rfl⟩, ?_⟩
  intro other
  exact Nat.zero_le _

/-- **The compiled interaction is complete with no error**: the program says one vector and
gives the view at which the hearing ends. -/
theorem complete (tagged : Tagged) (known : El L.carrier witnessType) :
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      (payloadHearing table (chunkChecking L 0 1) 0 hearer decision [] stated tagged)
      (namesSpeaking L 0 label (vectorLeaves L 0 2 label) (meaning L speaker ([] ++ List.range 0)
        [encode L.carrier stated tagged.2, encode L.carrier witnessType known]))
      (HashedCompiles table (chunkChecking L 0 1) (chunkOpener L 0 1) 0
        (openingsAt label 1) hearer decision [] stated tagged) 0 := by
  rw [speaker_wire]
  exact FailsAtMost.say (FailsAtMost.pure
    ⟨⟨[], rfl⟩, compiles tagged known⟩)

/-! ## The honest run -/

/-- The cache of the line's hash before the run: empty. -/
def lineCache : (ByteArray →ₒ Seeds).QueryCache := ∅

/-- The cache of the tree's hash before the run: every digest is zero. -/
def hashCache : Hash.QueryCache := ⟨fun _ => some (fun _ => 0)⟩

/-- The state of the two caches. -/
noncomputable def initial (leaves : Bool) := (tableAt leaves).state lineCache hashCache

/-- The honest run of the prover and the verifier in hand, from the two caches. -/
noncomputable def honest (leaves : Bool) :=
  ((tableAt leaves).model.honest inHand proveInHand [] .bytes
    [encode L.carrier .bytes input.1, encode L.carrier stated input.2.1]
    (encode L.carrier witnessType input.2.2.1)).run (initial leaves)

set_option maxHeartbeats 3000000 in
-- The run is evaluated by the kernel.
/-- **The honest run refuses** at the format that reads only where nothing follows. -/
theorem honest_refuses : honest false = pure (false, initial false) := by kernel_rfl

set_option maxHeartbeats 3000000 in
-- The run is evaluated by the kernel.
/-- **The same run accepts** at the format that leaves what follows. -/
theorem honest_accepts : honest true = pure (true, initial true) := by kernel_rfl

-- Every condition of `treeProverLaw` but the one on the chunk of an opening holds at the format
-- that reads only where nothing follows: with that condition alone as a hypothesis, the law is
-- stated there.
example
    (readsOpenings : ∀ opening, readValue L.formats 0
      ((openedType 1 item (depthOf 2)).eval [] [] [])
      (writeValue L.formats 0 ((openedType 1 item (depthOf 2)).eval [] [] []) opening) =
        some (opening, [])) :
    ProverAccepts table (chunkChecking L 0 1) (chunkOpener L 0 1) label
      (vectorLeaves L 0 2 label) (digestChunk L 0 1) root 0 (openingsAt label 1) 0 hearer decision
      speaker inHand proveInHand [] stated witnessType :=
  treeProverLaw table valid lineFound rfl (List.Mem.head _) installed proverInstalled leafFound
    nodeFound rfl [] 0 1 1 stage hearer decision speaker pair item 2 (by decide) inHand proveInHand
    (Option.some_get _).symm (Option.some_get _).symm inHand_checked inHand_stopFree [] rfl stated
    rfl rfl witnessType rfl handlesAtMost (canonical false) (readsItems false) readsOpenings
    (by decide +kernel)

/-- **The law of the prover's code does not hold** at the format that reads only where nothing
follows: the law gives that every outcome of the honest run accepts where the compiled
interaction accepts its end, and the run refuses. Every condition of `treeProverLaw` but the one
on the chunk of an opening holds here, as the example above checks. -/
theorem law_fails : ¬ProverAccepts table (chunkChecking L 0 1) (chunkOpener L 0 1) label
    (vectorLeaves L 0 2 label) (digestChunk L 0 1) root 0 (openingsAt label 1) 0 hearer decision
    speaker inHand proveInHand [] stated witnessType := by
  intro law
  have member : (false, initial false) ∈ support (honest false) := by
    rw [honest_refuses]
    simp
  obtain ⟨seeds, path, transcript, reached, accepts⟩ :=
    proverOutcome table (chunkChecking L 0 1) (chunkOpener L 0 1)
      (Hashed.Checking.provider_opens _ _ (treeOpener_opens _ _)) label (vectorLeaves L 0 2 label)
      (digestChunk L 0 1) root 0 (openingsAt label 1) 0 hearer decision speaker inHand proveInHand
      relation [] stated witnessType law (fun tagged known _ => complete tagged known) input rfl
      lineCache hashCache (false, initial false) member
  have drawn := hashedCompiled_drawn table (chunkChecking L 0 1) (chunkOpener L 0 1)
    0 (openingsAt label 1) hearer decision [] stated permitted
    (input.1.data.toList, input.2.1) path transcript reached
  exact Bool.false_ne_true (accepts fun before type value rest cut =>
    drawn before type value rest cut _)

end

end QuodLibraryTests.Tree.OpeningFormat
