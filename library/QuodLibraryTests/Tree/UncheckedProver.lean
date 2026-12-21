module

public import QuodLibrary.Tree.Speaks
public import QuodLibrary.Tree.Law
public import Demonstrandum.Bridge.World.Store
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Bridge.World.Coverage
public import Demonstrandum.Semantics.Signature
public import Demonstrandum.Semantics.Steps
public import DemonstrandumTests.Support.KernelRfl

/-! A prover in hand that is not checked code.

The law of the prover's code (`treeProverLaw`) asks that the prover in hand, the wrapper around
the speaking group's program, is checked code. This is the case that the condition names. The
vocabulary holds the kind of vectors that the tree provider serves and a second kind. The
speaking group says nothing of the first kind and sends one payload of the second, an operation
that the wrapper answers with no package. The speaking group alone is checked code, the verifier
in hand is checked and cannot stop, and every other condition of the law holds; the prover in
hand is not checked code. Its honest run with the verifier in hand accepts and leaves the payload
among the stored messages, a state that no pair of caches gives (`honest_run`, `ending_ne`).
The law of acceptance says nothing of the state that a run leaves, and it holds there
(`law_holds`): the program returns at no chooser at the wire at names, where the `send` of the
second kind is the speaker's own operation, so the law's condition on the compiled prover holds
at no input. So this case does not separate the condition, and the condition has no control. No
goal of completeness that a model covers has that prover (`uncovered`). -/

namespace QuodLibraryTests.Tree.UncheckedProver

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibrary.Provider

@[expose] public section

/-- The type of an item: a Boolean. -/
def item : Ty := .bool

/-- The kind of vectors of one item, which the tree provider serves. -/
def single : KindDecl where
  key := key% "single"
  statics := ⟨0, []⟩
  payload := .sequence item (.literal 1)
  index := .bounded (.literal 1)
  answer := item
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 1], [item]⟩

/-- The label of the kind of vectors. -/
def label : OracleLabel := ⟨single.key, [], []⟩

/-- A second kind, of byte payloads, which no provider of the stage serves. -/
def unserved : KindDecl where
  key := key% "unserved"
  statics := ⟨0, []⟩
  payload := .bytes
  index := .bytes
  answer := .bool
  read := QuodLibrary.Transport.same.key
  readArgs := ⟨[], []⟩

/-- The label of the second kind. -/
def unservedLabel : OracleLabel := ⟨unserved.key, [], []⟩

/-- The vocabulary: the line's and the tree's, with the two kinds. -/
def joint : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, bit, same 1, QuodLibrary.Transport.slot, inside,
    QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked, siblingPlace],
    [QuodLibrary.Transport.hash 1 1, leafHash 1, nodeHash 1], [single, unserved]⟩

/-- The unit that declares the kind of vectors. -/
def singleUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "single", 1⟩, ⟨[], [], [], [single]⟩, ⟨[], [], [], [single]⟩⟩
  functions := ()

/-- The unit that declares the second kind. -/
def unservedUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "unserved", 1⟩, ⟨[], [QuodLibrary.Transport.same], [], [unserved]⟩,
    ⟨[], [], [], [unserved]⟩⟩
  functions := ()

/-- The library of the four units. No primitive type is declared, so its formats are never
read. -/
def library : Library joint where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, QuodLibrary.Tree.entry _ 1, singleUnit, unservedUnit]
  formats := { write _ _ _ := ⟨#[]⟩, read _ _ bytes := some ((), bytes) }
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- The library's interpretation. -/
abbrev L := library.interpretation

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

/-- The table of the two services. -/
noncomputable def table : ProviderTable joint ByteArray Seeds (Asked 1) (Digest 1) where
  library := library
  sampling := ⟨fun _ _ => inferInstanceAs (SampleableType Unit)⟩
  lineName := key% "line"
  lineCharge := key% "line"
  linePorts := [QuodLibrary.Transport.port 1 1]
  linePort := QuodLibrary.Transport.linePort L lineFound
  hashName := key% "tree"
  hashCharge := key% "tree"
  hashPorts := [leafPort 1, nodePort 1]
  hashPort := treePort L leafFound nodeFound

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf joint) :
    SampleableType (CoinOf table.library.interpretation type) := table.sampling.uniform type

attribute [local instance] coins

theorem valid : table.assembly.valid = true := by decide +kernel

/-- The tree's unit is installed with its functions at their meanings. -/
theorem installed : TreeInstallation L 1 :=
  TreeInstallation.ofLibrary library (by decide +kernel)
    (List.Mem.tail _ (List.Mem.head _))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The prover's function is installed: the library holds the tree's unit. -/
theorem proverInstalled : TreeProverInstallation L 1 :=
  TreeProverInstallation.ofLibrary library (by decide +kernel)
    (List.Mem.tail _ (List.Mem.head _))

/-! ## The stage -/

/-- The hearer of the stage: it hears nothing. -/
def hearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], Core.unit, ⟨[], []⟩⟩
        body := .mk [] 0 } 0 [] [] [] []

/-- The decision of the stage: it accepts. -/
def decision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, Core.unit], Core.unit, ⟨[], []⟩⟩
        body := .mk [] 0 } 0 [] [] [] []

/-- The signature of the stage: no natural, no role, the empty claim. -/
def stage : DescriptionSignature := ⟨0, [], Core.unit, Core.unit, Core.unit, ⟨[], []⟩⟩

/-- What the speaking group gives: the transcript alone. -/
def given : Ty := .tuple [Core.unit]

/-- The speaking group: it sends its witness as a payload of the second kind and gives the empty
transcript. -/
def speaker : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, unserved.payload], given, ⟨[.ofKind unserved.key .send], []⟩⟩
        body := .mk [
          .op unserved.handle (.ofKind unserved.key .send) ⟨[], []⟩ [0],
          .compute given (.tuple [2])] 0 } 0 [] [] [] []

/-- The verifier in hand at the kind of vectors, as the reader gives it. -/
def inHand : Resolved :=
  (providerInHand (treeCode 0 1 item 1) [] 0 1 1 1 1 stage hearer decision single item 1).get (by
      decide +kernel)

/-- The prover in hand at the kind of vectors, as the reader gives it. -/
def proveInHand : Resolved :=
  (proverInHand [] 0 1 1 1 1 1 stage hearer decision speaker single item 1).get
    (by decide +kernel)

/-- The root of the verifier's line. -/
def root := providerRoot (treeCode 0 1 item 1) [] 0 1 1 1 1 stage hearer decision single item 1

theorem inHand_checked : inHand.checked joint = true := by decide +kernel

theorem inHand_stopFree : inHand.stopFree = true := by decide +kernel

/-- The speaking group alone is checked code: its interface holds the `send` of the second
kind. -/
theorem speaker_checked : speaker.checked joint = true := by decide +kernel

/-- **The prover in hand is not checked code**: the wrapper's interface does not hold the `send`
that the speaking group performs. -/
theorem proveInHand_unchecked : proveInHand.checked joint = false := by decide +kernel

/-- The claim of the stage. -/
abbrev stated : GroundTy := .tuple []

/-- The witness's type at the stage: a payload of the second kind. -/
abbrev witnessType : GroundTy := unserved.payload.eval [] [] []

/-- A tag, the claim and one byte as the witness. -/
def input : ElAll L.carrier [.bytes, stated, witnessType] := (⟨#[]⟩, (), ⟨#[123]⟩, ())

/-! ## The honest run -/

/-- The cache of the line's hash before the run: empty. -/
def lineCache : (ByteArray →ₒ Seeds).QueryCache := ∅

/-- The cache of the tree's hash before the run: empty. -/
def hashCache : Hash.QueryCache := ∅

/-- The message that the run stores: the witness under the label of the second kind. -/
def stored : Sent L := ⟨unservedLabel, ⟨#[123]⟩⟩

/-- The state that the run leaves: the two caches as they were, and the stored message. -/
noncomputable def ending := table.model.state [] [stored] (lineCache, hashCache, ())

/-- The honest run of the prover and the verifier in hand, from the two caches. -/
noncomputable def honest :=
  (table.model.honest inHand proveInHand [] .bytes
    [encode L.carrier .bytes input.1, encode L.carrier stated input.2.1]
    (encode L.carrier witnessType input.2.2.1)).run (table.state lineCache hashCache)

set_option maxHeartbeats 3000000 in
-- The run is evaluated by the kernel.
/-- **The honest run accepts and leaves the stored message.** -/
theorem honest_run : honest = pure (true, ending) := by kernel_rfl

/-- The state that the run leaves is the state of no pair of caches: a state of two caches holds
no stored message. -/
theorem ending_ne (line : (ByteArray →ₒ Seeds).QueryCache) (hash : Hash.QueryCache) :
    ending ≠ table.state line hash := by
  intro same
  have sent := congrArg (Execution.State.sent (services := table.model.services)) same
  exact List.cons_ne_nil _ _ sent

/-- The speaking group's program at the wire at names, against a chooser of coins: the `send` of
the second kind is the speaker's own operation there, so the program never returns. -/
def said (choose : PayloadPath L (TreePayload L 0) → (type : CoinTypeOf joint) → CoinOf L type) :=
  Speaking.said (m := Option) ⟨fun _ => none⟩ (fun before type => some (choose before type))
    (namesSpeaking L 0 label (vectorLeaves L 0 1 label) (meaning L speaker ([] ++ List.range 0)
      [encode L.carrier stated input.2.1, encode L.carrier witnessType input.2.2.1])) []

theorem said_none (choose) : said choose = none := by kernel_rfl

/-- At every claim and witness, the program with its view given returns at no draw of coins. -/
theorem viewed_none (claimValue : El L.carrier stated) (known : El L.carrier witnessType)
    (draw : PayloadPath L (TreePayload L 0) → (type : CoinTypeOf joint) → Option (CoinOf L type)) :
    Speaking.said (m := Option) ⟨fun _ => none⟩ draw
      (givenView L <$> namesSpeaking L 0 label (vectorLeaves L 0 1 label)
        (meaning L speaker ([] ++ List.range 0)
          [encode L.carrier stated claimValue, encode L.carrier witnessType known])) [] = none := by
  kernel_rfl

/-- The program returns at no chooser of coins. -/
theorem never_returns (choose) (result : Val L.carrier) (path : PayloadPath L (TreePayload L 0))
    (returned : said choose = some (result, path)) : False := by
  rw [said_none] at returned
  cases returned

/-! ## Every other condition of the law -/

theorem handlesAtMost (claim : El L.carrier stated) :
    ((namesOf L 0 hearer decision [] stated).hearing claim).HandlesAtMost 1 := by
  have heard : (namesOf L 0 hearer decision [] stated).hearing claim = .done (.tuple []) := by
    kernel_rfl
  rw [heard]
  trivial

/-- The formats accept nothing but what they write. -/
theorem canonical : L.formats.canonical 0 := by
  intro key bytes value rest found
  change some ((), bytes) = some (value, rest) at found
  cases found
  change bytes = (⟨#[]⟩ : ByteArray) ++ bytes
  cases bytes with
  | mk data =>
    cases data
    rfl

/-- An item reads back before any bytes. -/
theorem readsBefore (value : El L.carrier (item.eval [] [] [])) (rest : List UInt8) :
    readValue L.formats 0 (item.eval [] [] [])
      (writeValue L.formats 0 (item.eval [] [] []) value ++ rest) = some (value, rest) := by
  change Bool at value
  cases value <;> rfl

/-- An item reads back what it writes. -/
theorem readsItems (value : El L.carrier (item.eval [] [] [])) :
    readValue L.formats 0 (item.eval [] [] [])
      (writeValue L.formats 0 (item.eval [] [] []) value) = some (value, []) := by
  change Bool at value
  cases value <;> rfl

-- Every condition of `treeProverLaw` but the check of the prover in hand holds: with that
-- condition alone as a hypothesis, the law is stated there.
example (checkedProver : proveInHand.checked joint = true) :
    ProverAccepts table (chunkChecking L 0 1) (chunkOpener L 0 1) label
      (vectorLeaves L 0 1 label) (digestChunk L 0 1) root 0 (openingsAt label 1) 0 hearer decision
      speaker inHand proveInHand [] stated witnessType :=
  treeProverLaw table valid lineFound rfl (List.Mem.head _) installed proverInstalled leafFound
    nodeFound rfl [] 0 1 1 stage hearer decision speaker single item 1 (by decide) inHand
    proveInHand (Option.some_get _).symm (Option.some_get _).symm inHand_checked inHand_stopFree []
    rfl stated rfl rfl witnessType rfl handlesAtMost canonical readsItems
    (opened_readsBack L.formats 0 1 item (depthOf 1) readsBefore) checkedProver

/-- **The law of acceptance holds** at the prover in hand that is not checked code, with no
check of it: the law's condition, that the program at names against the line's chooser ends the
interaction at payloads, holds at no input, since the program returns at no chooser. -/
theorem law_holds : ProverAccepts table (chunkChecking L 0 1) (chunkOpener L 0 1) label
    (vectorLeaves L 0 1 label) (digestChunk L 0 1) root 0 (openingsAt label 1) 0 hearer decision
    speaker inHand proveInHand [] stated witnessType := by
  refine ⟨fun submitted _ lineCache hashCache ended _ =>
    ⟨fun _ => Classical.ofNonempty, ⟨fun _ => fun _ => 0⟩, fun _ _ => Classical.ofNonempty,
      fun viewed => absurd viewed ?_⟩⟩
  rintro ⟨result, path, transcript, same, -⟩
  cases (viewed_none submitted.2.1 submitted.2.2.1 _).symm.trans same

/-- **No goal of completeness that a model covers has that prover**: the generated prover of a
covered goal of completeness is checked code. -/
theorem uncovered {model : Model joint} {deployments : Deployments} {scheme : CheckedScheme}
    {position : Fin scheme.goals.length}
    (complete : scheme.goals[position].property = Property.completeness)
    (generated : scheme.prover joint deployments = some proveInHand) :
    ¬model.covers deployments scheme position = true := fun covered =>
  Bool.false_ne_true (proveInHand_unchecked.symm.trans
    (model.prover_checked_of_covered covered complete generated))

end

end QuodLibraryTests.Tree.UncheckedProver
