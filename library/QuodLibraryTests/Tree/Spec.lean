module

public import QuodLibrary.Tree.Spec
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Assembly
public import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Statement.Games
import Demonstrandum.Bridge.Deployed
import Demonstrandum.Bridge.ProviderEntry
import Demonstrandum.Bridge.Transport
import DemonstrandumTests.Support.KernelRfl

/-! The meanings of the tree's unit: the bit of a position, whether a position is below two to a
depth and the equality of digests, through an interpretation; the two hashes as one random
function, a leaf at its bytes and a node at its children; and the service of the tree's hash
beside the line's in one model, each with its class of queries, which covers the error of the
tree provider written with the two charges.

The library of the unit alone, at digests of one byte, is shared with the run of the check of
a path. -/

namespace QuodLibraryTests.Tree.Spec

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp

@[expose] public section

/-! ## The library of the unit alone -/

/-- The library of the tree's unit alone, at digests of one byte. -/
def narrow : Library (vocabulary 1) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [entry _ 1]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

theorem leafFound : (vocabulary 1).operationInScope? (leafHash 1).key = some (leafHash 1) := by
  decide +kernel

theorem nodeFound : (vocabulary 1).operationInScope? (nodeHash 1).key = some (nodeHash 1) := by
  decide +kernel

end

@[expose] public section

abbrev N := narrow.interpretation

/-- A digest of one byte in the universal form. -/
def oneByte {carrier : Carriers} (byte : Nat) : Val carrier := .sequence #[.nat byte]

/-- A digest of one byte. -/
def digestOf (byte : Fin 256) : Digest 1 := fun _ => byte

end

/-! ## The functions through the interpretation -/

-- The bit of five at the level of the leaves, at the next level and at the level above.
example : N.apply bit.key ⟨[], []⟩ [.nat 5, .nat 0] = .ok (.bool true) := by kernel_rfl
example : N.apply bit.key ⟨[], []⟩ [.nat 5, .nat 1] = .ok (.bool false) := by kernel_rfl
example : N.apply bit.key ⟨[], []⟩ [.nat 5, .nat 2] = .ok (.bool true) := by kernel_rfl
-- Three is below two to the depth two, four is not.
example : N.apply inside.key ⟨[], []⟩ [.nat 3, .nat 2] = .ok (.bool true) := by kernel_rfl
example : N.apply inside.key ⟨[], []⟩ [.nat 4, .nat 2] = .ok (.bool false) := by kernel_rfl
example : N.apply (same 1).key ⟨[], []⟩ [oneByte 7, oneByte 7] = .ok (.bool true) := by
  kernel_rfl
example : N.apply (same 1).key ⟨[], []⟩ [oneByte 7, oneByte 8] = .ok (.bool false) := by
  kernel_rfl
-- Refused: a digest of two bytes where the unit's digests have one does not read, a fault.
example : N.apply (same 1).key ⟨[], []⟩ [.sequence #[.nat 7, .nat 0], oneByte 7] =
    .error .fault := by kernel_rfl

/-! ## The two hashes as one random function -/

def leafAsks (bytes : ByteArray) : Operation N :=
  ⟨leafHash 1, [], [], by decide +kernel, (bytes, ())⟩

def nodeAsks (left right : Digest 1) : Operation N :=
  ⟨nodeHash 1, [], [], by decide +kernel, (left, right, ())⟩

-- A leaf is asked at its bytes, and a node at its two children, the left first.
example (bytes : ByteArray) :
    ((treePort N leafFound nodeFound).project ⟨leafAsks bytes, rfl⟩).val = .inl bytes := by
  kernel_rfl
example :
    ((treePort N leafFound nodeFound).project ⟨nodeAsks (digestOf 3) (digestOf 5), rfl⟩).val =
      .inr (digestOf 3, digestOf 5) := by
  kernel_rfl
-- Swapping the children asks the other input.
example :
    ((treePort N leafFound nodeFound).project ⟨nodeAsks (digestOf 5) (digestOf 3), rfl⟩).val =
      .inr (digestOf 5, digestOf 3) := by
  kernel_rfl

/-- The sampling at a library whose vocabulary has no type of coin: nothing is drawn. -/
noncomputable def sampling {v : Vocabulary} (library : Library v)
    (plain : ∀ key, v.coinType key = false) :
    Sampling library.interpretation :=
  ⟨fun key declared => absurd declared (by simp [plain])⟩

theorem narrowPlain (key : Key) : (vocabulary 1).coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, vocabulary]

noncomputable def alone : Assembly (vocabulary 1) :=
  ⟨narrow, sampling narrow narrowPlain,
    [oracle N leafFound nodeFound (key% "tree") (key% "tree")]⟩

example : alone.valid = true := by decide +kernel

-- Refused: a second random function on the same ports.
example : (⟨narrow, sampling narrow narrowPlain,
    [oracle N leafFound nodeFound (key% "tree") (key% "tree"),
     oracle N leafFound nodeFound (key% "other") (key% "other")]⟩ :
      Assembly (vocabulary 1)).valid = false := by
  decide +kernel

/-! ## The tree's hash beside the line's -/

/-- The declarations of the transport unit and of the tree's unit, at one byte a slot, one slot
and digests of one byte, in increasing order of keys. -/
def joint : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, bit, same 1, QuodLibrary.Transport.slot, inside, opened,
      QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash 1 1, leafHash 1, nodeHash 1], []⟩

example : joint.check = .ok () := by decide +kernel

/-- The library of the two units. -/
def both : Library joint where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, entry _ 1]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

abbrev B := both.interpretation

theorem jointPlain (key : Key) : joint.coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, joint]

theorem hashFound : joint.operationInScope? (QuodLibrary.Transport.hash 1 1).key =
    some (QuodLibrary.Transport.hash 1 1) := by
  decide +kernel

theorem jointLeaf : joint.operationInScope? (leafHash 1).key = some (leafHash 1) := by
  decide +kernel

theorem jointNode : joint.operationInScope? (nodeHash 1).key = some (nodeHash 1) := by
  decide +kernel

/-- The charge of the line's hash. -/
def lineCharge : Key := key% "line"

/-- The charge of the tree's hash. -/
def treeCharge : Key := key% "tree"

/-- The model of the line's hash and the tree's hash, each a random function of its own. -/
noncomputable def model : Assembly joint :=
  ⟨both, sampling both jointPlain,
    [QuodLibrary.Transport.oracle B hashFound (key% "line") lineCharge,
     oracle B jointLeaf jointNode (key% "tree") treeCharge]⟩

example : model.valid = true := by decide +kernel

-- One class for each service: the line's charge counts the cells, the tree's the hashes of
-- leaves and nodes.
example : model.model.classes.map (·.1) = [lineCharge, treeCharge] := by kernel_rfl
example : model.model.serviceKeys = [Core.send.key, Core.coin.key, Core.sample.key,
    (QuodLibrary.Transport.hash 1 1).key, (leafHash 1).key, (nodeHash 1).key] := by
  kernel_rfl

-- The check of a path runs in the model: what it asks are among the model's services.
example : Execution.covers joint model.model.serviceKeys (pathCheckAt 0 1 .bool) = true := by
  decide +kernel
-- And not in the model of the line's hash alone.
example : Execution.covers joint [Core.send.key, Core.coin.key, Core.sample.key,
    (QuodLibrary.Transport.hash 1 1).key] (pathCheckAt 0 1 .bool) = false := by
  decide +kernel

/-- The loss of the tree provider at nine messages, two openings of trees of height two and
digests of size sixteen, written with the model's charges: the queries of the hash are the
tree's class, and at most nine roots are declared for each cell of the line. -/
def treeError : Error :=
  treeLossError (.count treeCharge) (.mul (.count lineCharge) (.ratio (.literal 9) (.literal 1)))
    9 2 2 16

example : Model.coversError [] (model.model.classes.map (·.1)) 0 treeError = true := by
  kernel_rfl
-- The model of the tree's hash alone does not cover it: no class counts the cells.
example : Model.coversError [] (alone.model.classes.map (·.1)) 0 treeError = false := by
  kernel_rfl

/-! ## The entry at the two services

The model of the line's hash and the tree's hash, viewed as a table of two services: the line's
cells and the tree's hash, a random function from the bytes of a leaf or two digests to a
digest, which is the theory's hash of a tree over leaves of bytes. The entry at that view is
stated at every verifier, provider of the tree's hash, interaction, hearing of wire messages and
line of wire messages whose comparison holds, at the drawing of the line's slots. The step of
the tree's hash at that view, which is open, applies to a leaf asked, which the line's service
does not provide and the tree's does; the line's hash asked is no operation of the tree's
service. The control is a view whose two services have one name, which is no installation. -/

/-- The model of the line's hash and the tree's hash as a table of two services. -/
noncomputable def table :
    ProviderTable joint ByteArray (QuodLibrary.Transport.Seed 1 1) (Asked 1) (Digest 1) where
  library := both
  sampling := sampling both jointPlain
  lineName := key% "line"
  lineCharge := lineCharge
  linePorts := [QuodLibrary.Transport.port 1 1]
  linePort := QuodLibrary.Transport.linePort B hashFound
  hashName := key% "tree"
  hashCharge := treeCharge
  hashPorts := [leafPort 1, nodePort 1]
  hashPort := treePort B jointLeaf jointNode

-- The view's assembly is the model.
example : table.assembly = model := rfl

theorem tableValid : table.assembly.valid = true := by decide +kernel

-- Refused: a view whose two services have one name is no installation, so the entry does not
-- apply to it.
example : ({ table with hashName := key% "line" }).assembly.valid = false := by decide +kernel

-- The tree's hash is the theory's hash of a tree over leaves of bytes.
example : (Asked 1 →ₒ Digest 1) = TreeHash ByteArray (Digest 1) := rfl

/-- A leaf asked of the tree's hash, at the model of the two services. -/
def leafAsked (bytes : ByteArray) : Operation B :=
  ⟨leafHash 1, [], [], by decide +kernel, (bytes, ())⟩

/-- The line's hash asked, at the model of the two services. -/
def lineAsked (input : ByteArray) : Operation B :=
  ⟨QuodLibrary.Transport.hash 1 1, [], [], by decide +kernel, (input, ())⟩

theorem leafAsked_asked : within table.model.asked (leafAsked .empty) = true := by
  decide +kernel

theorem leafAsked_unpaid :
    ¬ within (table.linePorts.map (·.operation)) (leafAsked .empty) = true := by
  decide +kernel

theorem leafAsked_hashed : within (table.hashPorts.map (·.operation)) (leafAsked .empty) = true :=
  by decide +kernel

-- The step of the tree's hash at a leaf asked: the model asks it, the line's service does not
-- provide it and the tree's does.
example (noted : ByteArray → (Asked 1 →ₒ Digest 1).QueryCache →
      (Asked 1 →ₒ Digest 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache)
    (lineCache : (Table ByteArray (QuodLibrary.Transport.Seed 1 1)).QueryCache) :=
  table.hash_step tableValid noted (leafAsked .empty) leafAsked_asked leafAsked_unpaid
    leafAsked_hashed hashCache lineCache

-- Refused: the line's hash asked is an operation of the line's service and none of the tree's.
example :
    within (table.linePorts.map (·.operation)) (lineAsked .empty) = true ∧
      within (table.hashPorts.map (·.operation)) (lineAsked .empty) = false := by
  decide +kernel

-- The entry at the view: the built player keeps to the line's cells at the line's charge and
-- the tree's queries at the tree's charge, and wins the non-interactive game over the hearing of
-- wire messages at least as often.
example [∀ type, SampleableType (CoinOf B type)] (ratio : ENNReal) (one : 1 ≤ ratio)
    (each : SlotWithin (Fin 1 → Fin 256) (slotCoin B 1) ratio)
    (verify relation : Resolved) (claim proof witness : GroundTy)
    {Plain Label View Output Wire : Type} {Position Reply Com Payload : Label → Type}
    [DecidableEq Plain] [DecidableEq Label] [∀ label, DecidableEq (Com label)]
    [∀ label, DecidableEq (Payload label)] [DecidableEq (El B.carrier claim)]
    (P : Provider (TreeHash ByteArray (Digest 1)) Plain Label (CoinTypeOf joint) (CoinOf B)
      Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label (CoinTypeOf joint) (CoinOf B) Position Reply
      (El B.carrier claim) View Output)
    (wire : El B.carrier claim →
      Hearing Wire (CoinTypeOf joint) (CoinOf B) ((View × Handles Label Com) × P.Opened))
    (line : Line (El B.carrier claim) Wire ByteArray)
    (valid : El B.carrier claim → Prop)
    (read : ElAll B.carrier [.bytes, claim, proof] → El B.carrier claim × Option (List Wire))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El B.carrier witness,
        relates B relation []
          [encode B.carrier claim submitted.2.1, encode B.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((notRejected <$> table.model.runs verify []
          (encodeAll B.carrier _ submitted)).run' (table.state lineCache hashCache))}[
            accepted = true] ≤
        Pr{let accepted ← (P.wireAccepts most names wire line
          (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
          (Asked 1 →ₒ Digest 1).randomOracle (read submitted) lineCache hashCache)}[
            accepted = true]) :
    ∀ budget player,
      (table.model.sound verify relation [] claim proof witness).within budget player →
      (P.nonInteractiveOver most names wire line
          (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
          (Asked 1 →ₒ Digest 1).randomOracle ∅ [(treeHashed, fun _ => true)] valid).within
        (table.counts treeHashed budget) (table.toProvider read player) :=
  (table.provider_entry_le (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
    treeHashed (by decide) tableValid verify relation [] claim proof witness P most names wire
    line valid read related reads).1

/-- **Why the primitive's class is apart from the line's cells**: under the name of the cells,
the budget of the built player gives the primitive's queries the number of the line's cells and
not the number of the primitive's charge; under a name of its own, the number of its charge. -/
example (budget : Budget) :
    table.counts cells budget cells = budget table.lineCharge ∧
      table.counts treeHashed budget treeHashed = budget table.hashCharge := by
  refine ⟨by simp [ProviderTable.counts], ?_⟩
  have apart : treeHashed ≠ cells := by decide
  simp [ProviderTable.counts, apart]

end QuodLibraryTests.Tree.Spec
