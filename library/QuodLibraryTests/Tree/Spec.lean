module

public import QuodLibrary.Tree.Spec
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Assembly
public import DemonstrandumTests.Support.Unwritten
import Demonstrandum.Statement.Games
import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Bridge.Goal.Deployed
import Demonstrandum.Bridge.Provider.Entry
import Demonstrandum.Bridge.Line.Transport
import DemonstrandumTests.Support.KernelRfl

/-! The meanings of the tree's unit: the core's functions that the check of a path calls,
through the unit's interpretation; the two hashes as one random
function, a leaf at its bytes and a node at its children; and the service of the tree's hash
beside the line's in one model, each with its class of queries, which covers the error of the
tree provider written with the two charges.

The library of the unit alone, at digests of one byte, is shared with the run of the check of
a path. -/

namespace QuodLibraryTests.Tree.Spec

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodLibrary.Provider

@[expose] public section

/-! ## The library of the unit alone -/

/-- The library of the tree's unit alone, at digests of one byte. -/
def narrow : Library (QuodLibrary.Tree.vocabulary 1) where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [entry _ 1]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

theorem leafFound : (QuodLibrary.Tree.vocabulary 1).operationInScope? (leafHash 1).key =
    some (leafHash 1) := by
  decide +kernel

theorem nodeFound : (QuodLibrary.Tree.vocabulary 1).operationInScope? (nodeHash 1).key =
    some (nodeHash 1) := by
  decide +kernel

end

@[expose] public section

abbrev N := narrow.interpretation

/-- A digest of one byte in the universal form. -/
def oneByte {carrier : Carriers} (byte : Nat) : Val carrier := .sequence #[.nat byte]

/-- The ground type of a digest of one byte. -/
def oneByteType : GroundTy := .sequence 1 fun _ => .bounded 256

/-- A digest of one byte. -/
def digestOf (byte : Fin 256) : Digest 1 := fun _ => byte

end

/-! ## The core's functions that the check calls, through the interpretation -/

-- Three is a position below two to the depth two, four is not.
example : N.apply Core.boundedOf.key ⟨[4], []⟩ [.nat 3] = .ok (.inject 1 (.nat 3)) := by
  kernel_rfl
example : N.apply Core.boundedOf.key ⟨[4], []⟩ [.nat 4] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl
-- The bits of five below two to the depth three, from the level of the leaves up.
example : N.apply Core.boundedBits.key ⟨[3], []⟩ [.nat 5] =
    .ok (.sequence #[.bool true, .bool false, .bool true]) := by kernel_rfl
-- Two digests are equal where their bytes are.
example : N.apply Core.dataEq.key ⟨[], [fun _ => oneByteType]⟩ [oneByte 7, oneByte 7] =
    .ok (.bool true) := by kernel_rfl
example : N.apply Core.dataEq.key ⟨[], [fun _ => oneByteType]⟩ [oneByte 7, oneByte 8] =
    .ok (.bool false) := by kernel_rfl
-- Refused: a digest of two bytes where the unit's digests have one does not read, a fault.
example : N.apply Core.dataEq.key ⟨[], [fun _ => oneByteType]⟩
    [.sequence #[.nat 7, .nat 0], oneByte 7] = .error .fault := by kernel_rfl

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

theorem narrowPlain (key : Key) : (QuodLibrary.Tree.vocabulary 1).coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, QuodLibrary.Tree.vocabulary]

noncomputable def alone : Assembly (QuodLibrary.Tree.vocabulary 1) :=
  ⟨narrow, sampling narrow narrowPlain,
    [oracle N leafFound nodeFound (key% "tree") (key% "tree")]⟩

example : alone.valid = true := by decide +kernel

-- Refused: a second random function on the same ports.
example : (⟨narrow, sampling narrow narrowPlain,
    [oracle N leafFound nodeFound (key% "tree") (key% "tree"),
     oracle N leafFound nodeFound (key% "other") (key% "other")]⟩ :
      Assembly (QuodLibrary.Tree.vocabulary 1)).valid = false := by
  decide +kernel

/-! ## The tree's hash beside the line's -/

/-- The declarations of the transport unit and of the tree's unit, at one byte a slot, one slot
and digests of one byte, in increasing order of keys. -/
def joint : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked],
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
      Pr{let accepted ← ((accepts <$> table.model.runs verify []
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

/-! ## The cost of the built player

At the valid table, with a verifier, a relation, a provider of the tree's hash and its line and
hearing of wire messages left open, three players that ask the model and then give the empty tag,
claim and proof: one leaf; the same leaf twice; the line's hash and the same leaf twice. Each is
within its budget in the game of soundness, and the budget half of the entry
(`ProviderTable.toProvider_within`) carries it to the budget of the built player: the line's cells
at the line's charge and the tree's queries at the tree's charge. The bounds are tight: the
built player of the same leaf asked twice asks the tree twice, since a query that the random
function has answered before is still a query, and the built player of the third asks three
over the two classes, which are apart and so add. -/

/-- What each player gives: the empty tag, claim and proof. -/
def given : ElAll B.carrier [.bytes, .bytes, .bytes] := (.empty, .empty, .empty, ())

/-- The leaf of the empty bytes, as an operation of the table's model. -/
def leafOperation : Operation table.model.interpretation := leafAsked .empty

/-- The line's hash of the empty bytes, as an operation of the table's model. -/
def lineOperation : Operation table.model.interpretation := lineAsked .empty

theorem leafOperation_asked : within table.model.asked leafOperation = true := leafAsked_asked

theorem leafOperation_unpaid :
    ¬ within (table.linePorts.map (·.operation)) leafOperation = true := leafAsked_unpaid

theorem leafOperation_hashed :
    within (table.hashPorts.map (·.operation)) leafOperation = true := leafAsked_hashed

theorem lineOperation_asked : within table.model.asked lineOperation = true := by
  decide +kernel

theorem lineOperation_paid :
    within (table.linePorts.map (·.operation)) lineOperation = true := by
  decide +kernel

/-- The leaf of the empty bytes asked of the model. -/
def leafQuery :
    OracleComp table.PlayerSpec (table.PlayerSpec.Range ⟨leafOperation, leafOperation_asked⟩) :=
  liftM (table.PlayerSpec.query ⟨leafOperation, leafOperation_asked⟩)

/-- The line's hash of the empty bytes asked of the model. -/
def lineQuery :
    OracleComp table.PlayerSpec (table.PlayerSpec.Range ⟨lineOperation, lineOperation_asked⟩) :=
  liftM (table.PlayerSpec.query ⟨lineOperation, lineOperation_asked⟩)

/-- A player that asks one leaf. -/
def oneLeaf : Unit → OracleComp table.PlayerSpec (ElAll B.carrier [.bytes, .bytes, .bytes]) :=
  fun _ => do
    let _ ← leafQuery
    pure given

/-- A player that asks the same leaf twice. -/
def sameLeafTwice :
    Unit → OracleComp table.PlayerSpec (ElAll B.carrier [.bytes, .bytes, .bytes]) :=
  fun _ => do
    let _ ← leafQuery
    let _ ← leafQuery
    pure given

/-- A player that asks the line's hash and then the same leaf twice. -/
def lineAndLeafTwice :
    Unit → OracleComp table.PlayerSpec (ElAll B.carrier [.bytes, .bytes, .bytes]) :=
  fun _ => do
    let _ ← lineQuery
    let _ ← leafQuery
    let _ ← leafQuery
    pure given

/-- The leaf is counted in the class of the tree's charge and in no other class of the model. -/
theorem leafCounted : ∀ entry ∈ table.model.classes,
    entry.2 ⟨leafOperation, leafOperation_asked⟩ = (entry.1 == treeCharge) := by
  decide +kernel

/-- The line's hash is counted in the class of the line's charge and in no other. -/
theorem lineCounted : ∀ entry ∈ table.model.classes,
    entry.2 ⟨lineOperation, lineOperation_asked⟩ = (entry.1 == lineCharge) := by
  decide +kernel

/-- The budget of a number of the line's hashes at the line's charge and a number of the tree's
at the tree's charge. -/
def charges (line tree : Nat) : Budget :=
  fun key => if key = lineCharge then line else if key = treeCharge then tree else 0

theorem charges_apart : treeCharge ≠ lineCharge := by decide

theorem oneLeaf_within (verify relation : Resolved) (witness : GroundTy) :
    (table.model.sound verify relation [] .bytes .bytes witness).within (charges 0 1) oneLeaf := by
  intro _ entry member
  simp only [oneLeaf, leafQuery]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ?_
  simp only [leafCounted entry member]
  by_cases tree : entry.1 = treeCharge
  · simp [tree, charges, charges_apart]
    exact fun _ => trivial
  · simp [tree]
    exact fun _ => trivial

theorem sameLeafTwice_within (verify relation : Resolved) (witness : GroundTy) :
    (table.model.sound verify relation [] .bytes .bytes witness).within (charges 0 2)
      sameLeafTwice := by
  intro _ entry member
  simp only [sameLeafTwice, leafQuery]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => ?_⟩ <;>
    try refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => trivial⟩
  all_goals
    simp only [leafCounted entry member]
    by_cases tree : entry.1 = treeCharge <;> simp [tree, charges, charges_apart]

theorem lineAndLeafTwice_within (verify relation : Resolved) (witness : GroundTy) :
    (table.model.sound verify relation [] .bytes .bytes witness).within (charges 1 2)
      lineAndLeafTwice := by
  intro _ entry member
  simp only [lineAndLeafTwice, lineQuery, leafQuery]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => ?_⟩
  · simp only [lineCounted entry member]
    by_cases paid : entry.1 = lineCharge <;> simp [paid, charges]
  refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => ?_⟩ <;>
    try refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun _ => trivial⟩
  all_goals
    simp only [leafCounted entry member, lineCounted entry member]
    by_cases tree : entry.1 = treeCharge
    · simp [tree, charges, charges_apart]
    · by_cases paid : entry.1 = lineCharge <;> simp [tree, paid, charges, Ne.symm charges_apart]

/-- The budget of the built player gives the line's cells the number of the line's hashes. -/
theorem counts_cells (line tree : Nat) :
    table.counts treeHashed (charges line tree) cells = line := by
  change (if cells = cells then charges line tree lineCharge else _) = line
  simp [charges]

/-- The budget of the built player gives the tree's queries the number of the tree's hashes:
the primitive's class is apart from the line's cells. -/
theorem counts_tree (line tree : Nat) :
    table.counts treeHashed (charges line tree) treeHashed = tree := by
  have apart : treeHashed ≠ cells := by decide
  change (if treeHashed = cells then charges line tree lineCharge
    else if treeHashed = treeHashed then charges line tree treeCharge else 0) = tree
  simp [apart, charges, charges_apart]

/-- The class of the tree's queries in the game of the built player: a query of the primitive,
and no draw and no cell. -/
def treeQueries : (ℕ ⊕ Asked 1) ⊕ ByteArray → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => false)

/-- The class of the line's cells in the game of the built player. -/
def cellQueries : (ℕ ⊕ Asked 1) ⊕ ByteArray → Bool := Sum.isRight

/-- The two classes of the game of the built player together: a query of the primitive or a
cell, and no draw. -/
def bothClasses : (ℕ ⊕ Asked 1) ⊕ ByteArray → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => true)

/-- The built player of the player that asks the same leaf twice asks the tree twice: a second
query at an input that the random function has answered is still a query. -/
theorem sameLeafTwice_asks_twice {Message : Type}
    (read : ElAll B.carrier [.bytes, .bytes, .bytes] →
      El B.carrier .bytes × Option (List Message)) :
    ¬ (table.toProvider read sameLeafTwice ()).IsQueryBoundP
      (fun index => treeQueries index = true) 1 := by
  obtain ⟨input, answer, run⟩ := table.handler_hashed_asks leafOperation leafOperation_asked
    leafOperation_unpaid leafOperation_hashed
  simp [ProviderTable.toProvider, translated, sameLeafTwice, leafQuery, run,
    isQueryBoundP_query_bind_iff, treeQueries]

/-- The built player of the player that asks the line's hash and the same leaf twice asks three
queries over the two classes. -/
theorem lineAndLeafTwice_asks_three {Message : Type}
    (read : ElAll B.carrier [.bytes, .bytes, .bytes] →
      El B.carrier .bytes × Option (List Message)) :
    ¬ (table.toProvider read lineAndLeafTwice ()).IsQueryBoundP
      (fun index => bothClasses index = true) 2 := by
  obtain ⟨input, answer, run⟩ := table.handler_hashed_asks leafOperation leafOperation_asked
    leafOperation_unpaid leafOperation_hashed
  obtain ⟨cell, seed, paid⟩ := table.handler_paid_asks lineOperation lineOperation_asked
    lineOperation_paid
  simp [ProviderTable.toProvider, translated, lineAndLeafTwice, lineQuery, leafQuery, run, paid,
    isQueryBoundP_query_bind_iff, bothClasses]

section Cost

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf joint) : SampleableType (CoinOf B type) :=
  table.sampling.uniform type

attribute [local instance] coins

variable (ratio : ENNReal) (one : 1 ≤ ratio)
  (each : SlotWithin (Fin 1 → Fin 256) (slotCoin B 1) ratio)
  {Plain Label View Output Wire : Type} {Position Reply Com Payload : Label → Type}
  [DecidableEq Label]
  (P : Provider (TreeHash ByteArray (Digest 1)) Plain Label (CoinTypeOf joint) (CoinOf B)
    Position Reply Com Payload)
  (most : Label → Nat)
  (names : NamedInteraction Plain Label (CoinTypeOf joint) (CoinOf B) Position Reply
    (El B.carrier .bytes) View Output)
  (wire : El B.carrier .bytes →
    Hearing Wire (CoinTypeOf joint) (CoinOf B) ((View × Handles Label Com) × P.Opened))
  (line : Line (El B.carrier .bytes) Wire ByteArray) (valid : El B.carrier .bytes → Prop)
  (read : ElAll B.carrier [.bytes, .bytes, .bytes] → El B.carrier .bytes × Option (List Wire))

/-- The game of the built player: the non-interactive game of the compiled interaction over the
hearing of wire messages, with the line's slots and the tree's queries in a class of their own.
-/
noncomputable abbrev builtGame : Game :=
  P.nonInteractiveOver most names wire line
    (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
    (Asked 1 →ₒ Digest 1).randomOracle ∅ [(treeHashed, fun _ => true)] valid

theorem treeQueries_counted :
    (treeHashed, treeQueries) ∈ (builtGame ratio one each P most names wire line valid).classes :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem cellQueries_counted :
    (cells, cellQueries) ∈ (builtGame ratio one each P most names wire line valid).classes :=
  List.mem_cons_self

-- At a budget of no line's hash and one tree's hash, the player that asks one leaf: the built
-- player keeps to no cell and one query of the tree.
example (verify relation : Resolved) (witness : GroundTy) :
    (builtGame ratio one each P most names wire line valid).within
      (table.counts treeHashed (charges 0 1)) (table.toProvider read oneLeaf) :=
  table.toProvider_within (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
    treeHashed (by decide) verify relation [] .bytes .bytes witness P
    most names wire line valid read _ _ (oneLeaf_within verify relation witness)

example : table.counts treeHashed (charges 0 1) cells = 0 ∧
    table.counts treeHashed (charges 0 1) treeHashed = 1 :=
  ⟨counts_cells 0 1, counts_tree 0 1⟩

-- The same leaf asked twice costs two queries of the tree: the built player keeps to the budget
-- at two, and does not at one.
example (verify relation : Resolved) (witness : GroundTy) :
    (builtGame ratio one each P most names wire line valid).within
      (table.counts treeHashed (charges 0 2)) (table.toProvider read sameLeafTwice) :=
  table.toProvider_within (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
    treeHashed (by decide) verify relation [] .bytes .bytes witness P
    most names wire line valid read _ _ (sameLeafTwice_within verify relation witness)

example : ¬ (builtGame ratio one each P most names wire line valid).within
    (table.counts treeHashed (charges 0 1)) (table.toProvider read sameLeafTwice) := by
  intro within
  have bound := within () _ (treeQueries_counted ratio one each P most names wire line valid)
  rw [counts_tree] at bound
  exact sameLeafTwice_asks_twice read bound

-- At one cell and two queries of the tree, every player within that budget is carried to a
-- built player that asks at most three over the two classes together; a bound of two is refuted
-- by the player that asks the line's hash and the same leaf twice, which is within the budget.
example (verify relation : Resolved) (witness : GroundTy)
    (player : (table.model.sound verify relation [] .bytes .bytes witness).Player)
    (held : (table.model.sound verify relation [] .bytes .bytes witness).within (charges 1 2)
      player) :
    (table.toProvider read player ()).IsQueryBoundP (fun index => bothClasses index = true) 3 := by
  have built := table.toProvider_within
    (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each) treeHashed (by decide)
    verify relation [] .bytes .bytes witness P most names wire line valid read _ _ held
  have cellsCounted := (built () _ (cellQueries_counted ratio one each P most names wire line
    valid)).mono (counts_cells 1 2).le
  have treeCounted := (built () _ (treeQueries_counted ratio one each P most names wire line
    valid)).mono (counts_tree 1 2).le
  refine ((cellsCounted.or treeCounted).mono (by decide)).of_imp fun index counted => ?_
  rcases index with (_ | _) | _ <;> simp_all [bothClasses, treeQueries, cellQueries]

example (verify relation : Resolved) (witness : GroundTy) :
    (builtGame ratio one each P most names wire line valid).within
      (table.counts treeHashed (charges 1 2)) (table.toProvider read lineAndLeafTwice) ∧
    ¬ (table.toProvider read lineAndLeafTwice ()).IsQueryBoundP
      (fun index => bothClasses index = true) 2 :=
  ⟨table.toProvider_within (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin B 1) ratio one each)
    treeHashed (by decide) verify relation [] .bytes .bytes witness P
    most names wire line valid read _ _ (lineAndLeafTwice_within verify relation witness),
    lineAndLeafTwice_asks_three read⟩

end Cost

end QuodLibraryTests.Tree.Spec
