module

public import QuodSchemes.OpenedEntry.Datum
public import QuodLibrary.Transport.Opening.Spec
public import QuodLibrary.HashTree.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Supplied
public import Quod.Datum.Deployment

/-!
# What the goals of the opened entry assert

The scheme is the opening of an entry deployed over the line with a tree of hashes as the
commitment of its kind: the prover's oracle message, a vector of four naturals, is committed as the
root of the tree, and the entry that the decision asks is opened against it when it is asked. The
relation is that the claim is true and every entry of the vector is zero, and the goals are
soundness and completeness. Its verifier is generated: the registry of deployments of the assembly
reads the deployment with the reader of the line with commitments that the line's unit supplies
(`QuodLibrary.Transport.commitmentReader`), into the verifier in hand around the programs that
projection gives. Its prover is generated alike, the sender in hand around the program of the
speaking group that projection gives.

The error of soundness is written with the counts of the model's two classes, the queries of the
line's hash (`lineCharge`) and of the tree's hash (`hashCharge`). Its first term is the author's
evidence at the ideal game: a false claim is accepted only where the natural drawn is the entry at
the position computed from the two positions drawn, one in the size, times the bias of a block of
three slots of one byte, `(17 / 16) ^ 3` (`guessError`). The sizes of the three coins divide 256,
so the slots draw them uniformly and the factor is slack: the line's drawing has one ratio for
every coin type (`Demonstrandum.slotRatio`), and the evidence is stated at that drawing. Its second
term bounds the loss of the tree over digests of one byte (`lossError`). The deployed route pays
less: the decision asks one entry of a tree of depth two, so the opening costs three hashes, and
two values are heard, the root and the opening. The counts of the goal allow twice the hashes of
the opening and as many more roots.

The error of completeness is zero: a slot of one byte reduces to every coin of the block, two
positions below four and a natural below 256, at every byte, so the honest prover's proof of a
related claim is always accepted.

The assembly is the library of the line's unit at one slot of one byte and three coins, with the
reader of commitments that serves the tree at digests of one byte, of the unit of the tree at the
key of the kind, and of the unit of the kind, with the line's hash and the tree's hash as its two
random functions. The vocabulary declares no primitive type, so no format of one is ever read: a
Boolean claim, the chunks of a proof and the entries are written by the core.

What an author chooses of the deployment is data too (`choices`): the line at the purpose, the tree
as the commitment to the kind of the entries, and the unit that declares the kind. The tree is used
under the key of the kind that it serves, so its hash and the class of its queries have that key.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- The entry of the witness at a position, read at the position known statically: the witness is
at `witness` in scope. -/
def entryAt (position witness : Nat) : Expression :=
  .function Core.sequenceGet.key ⟨[.literal position, .literal (length - 1 - position)], [.nat]⟩
    [witness]

/-- Whether the natural just computed is zero, beside the natural zero at `nought` in scope, by
the core's equality of data at the naturals. -/
def isZero (nought : Nat) : Expression :=
  .function Core.dataEq.key ⟨[], [.nat]⟩ [0, nought]

/-- **The relation**: the claim is true and every entry of the prover's witness, the vector
committed, is zero. The entries are tested in order, each read where every one before it is
zero. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, vector], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute .nat (entryAt 0 1),
    .compute .bool (isZero 1),
    .branch .bool .boolean 0 [
      .mk [] 0,
      .mk [
        .compute .nat (entryAt 1 3),
        .compute .bool (isZero 3),
        .branch .bool .boolean 0 [
          .mk [] 0,
          .mk [
            .compute .nat (entryAt 2 5),
            .compute .bool (isZero 5),
            .branch .bool .boolean 0 [
              .mk [] 0,
              .mk [.compute .nat (entryAt 3 7), .compute .bool (isZero 7)] 0]] 0]] 0],
    .branch .bool .boolean 5 [.mk [.compute .bool (.boolean false)] 0, .mk [] 0]] 0

/-- The relation in hand. -/
def relationR : Resolved := .mk relation 0 [] [] [] []

/-- The purpose of the scheme, the root of its line. -/
def purpose : List UInt8 := [3]

/-- The class of the queries of the line's hash. -/
def lineCharge : Key := key% "line.queries"

/-- The class of the queries of the tree's hash, which is used under the key of the kind. -/
def hashCharge : Key := key% "entries.queries"

/-- The evidence's term: the lines asked, the three values that the extracting player hears and
the one block, each at one in the size times the bias of a block of three slots of one byte,
`(17 / 16) ^ 3`: `(lines + 4) * (4913 / 4096) / 256`. -/
def guessError : Error :=
  .mul (.add (.count lineCharge) (.ratio (.literal 4) (.literal 1)))
    (.mul (.ratio (.literal 4913) (.literal 4096)) (.ratio (.literal 1) (.literal size)))

/-- The queries of the tree's hash, and six more, twice the hashes of the one opening at
depth two, a leaf and two nodes: `hashes + 6`. -/
def hashAsked : Error := .add (.count hashCharge) (.ratio (.literal 6) (.literal 1))

/-- The roots noted: the lines asked at each of two messages, and the two messages:
`2 * lines + 2`. -/
def rootsNoted : Error :=
  .add (.mul (.count lineCharge) (.ratio (.literal 2) (.literal 1)))
    (.ratio (.literal 2) (.literal 1))

/-- The bound of the tree's loss over digests of one byte: `asked * (3 * asked + noted) / 256`. -/
def lossError : Error :=
  .mul (.mul hashAsked (.add (.mul (.ratio (.literal 3) (.literal 1)) hashAsked) rootsNoted))
    (.ratio (.literal 1) (.literal 256))

/-- Soundness, with an error that bounds that of the deployed route. -/
def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .add guessError lossError

/-- Completeness, with the error zero: the honest prover's proof of a related claim is always
accepted. -/
def complete : Goal Resolved where
  property := Property.completeness
  construction := none
  reductions := []
  error := .ratio (.literal 0) (.literal 1)

/-- The units of commitments that the reader serves: the tree at digests of one byte. -/
def served : List QuodLibrary.Transport.ServedUnit :=
  [⟨QuodLibrary.HashTree.commitmentUnit, QuodLibrary.HashTree.hashKey, [1]⟩]

/-- The provider of the kind: the tree. -/
def providers : List ProviderChoice :=
  [⟨entries.key, QuodLibrary.HashTree.commitmentUnit.name, QuodLibrary.HashTree.hashKey⟩]

/-- **The scheme**: the opening of an entry deployed over the line, at one slot of one byte and
three coins, with the tree as the commitment of its kind, with its two goals. -/
def scheme : CheckedScheme :=
  ⟨[openingLinked], relationR,
    QuodLibrary.Transport.commitmentDeployment purpose 0 1 3 providers, [], [goal, complete]⟩

/-- The formats of the library: those where no unit supplies a primitive type. The vocabulary
declares none, so none of these is ever read. -/
def formats : Formats (fun _ => Unit) := SuppliedType.formats []

/-- The unit of the kind, which declares it and gives no function. -/
def kindUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "entries", 1⟩, ⟨[], [], [], [entries]⟩, ⟨[], [], [], [entries]⟩⟩
  functions := ()

/-- The kind is the one kind of the vocabulary. -/
theorem kind_entries {key : Key} {kind : KindDecl} (found : vocabulary.kind? key = some kind) :
    kind = entries := by
  simp only [Vocabulary.kind?, vocabulary, List.find?] at found
  split at found <;> simp_all

/-- The reader of the kind is the core's item of a sequence. -/
theorem read_item {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? entries.read = some declaration) :
    declaration = Core.sequenceItem := by
  have item : vocabulary.functionInScope? entries.read = some Core.sequenceItem := by
    decide +kernel
  rw [item] at found
  exact (Option.some.inj found).symm

/-- **The reader of the kind is aligned**: the core's item of a sequence, at the vector's length
and its item, takes a vector and a position below its length and answers a natural. -/
theorem readersAligned : ReadersAligned vocabulary := by
  intro key kind declaration here found
  obtain rfl := kind_entries here
  obtain rfl := read_item found
  refine ⟨rfl, fun _ => rfl, fun context => ?_, fun _ => rfl⟩
  have four : ∀ naturals : List Nat, (Size.literal 4).eval naturals [] = 4 := fun naturals => by
    simp [Size.literal, Term.insert, Term.coefficient, Size.eval, Term.evalAll, Term.eval,
      Atom.evalAll, Size.zero]
  simp only [Statics.reader, Statics.declared, DeclaredStatics.values, Statics.ground, entries,
    Core.sequenceItem, Ty.evalAll, Ty.eval, length, four]
  rfl

/-- The library: the line's unit at one slot of one byte and three coins with the reader of
commitments that serves the tree, the unit of the tree at the key of the kind and digests of one
byte, and the unit of the kind. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entryCommitted _ 1 3 served,
    QuodLibrary.HashTree.entry _ entries.key 1, kindUnit]
  formats := formats
  readers := readersAligned
  supplied := by decide +kernel

/-- The line's hash is in scope of the vocabulary. -/
theorem lineFound : vocabulary.operationInScope? (QuodLibrary.Transport.hash 1 3).key =
    some (QuodLibrary.Transport.hash 1 3) := by
  decide +kernel

/-- The hash of a leaf is in scope of the vocabulary. -/
theorem leafFound : vocabulary.operationInScope? (QuodLibrary.HashTree.leafHash entries.key 1).key =
    some (QuodLibrary.HashTree.leafHash entries.key 1) := by
  decide +kernel

/-- The hash of a node is in scope of the vocabulary. -/
theorem nodeFound : vocabulary.operationInScope? (QuodLibrary.HashTree.nodeHash entries.key 1).key =
    some (QuodLibrary.HashTree.nodeHash entries.key 1) := by
  decide +kernel

/-- The vocabulary declares no primitive type, so no primitive coin type. -/
theorem plain (key : Key) : vocabulary.coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, vocabulary]

/-- The draws of the library: there is no primitive coin type to draw. -/
def sampling : Sampling library.interpretation :=
  ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The name of the service of the line's hash. -/
def lineService : Key := key% "line"

/-- The name of the service of the tree's hash: the key of the kind that the tree serves. -/
def hashService : Key := key% "entries"

/-- What computes the two hashes of the deployment, by name. -/
def sha : Implementation := .named key% "sha2-256.mgf1"

/-- The use of the line whose readers read a deployment with commitments: slots of one byte. -/
def lineUse : UnitUse := ⟨lineService, ⟨key% "transport.commitments", 1⟩, [1], [sha]⟩

/-- The use of the tree, under the key of the kind that it serves: digests of one byte. -/
def treeUse : UnitUse :=
  ⟨entries.key, ⟨QuodLibrary.HashTree.commitmentUnit.name, 1⟩, [1], [sha]⟩

/-- The use of the unit that declares the kind, the kind of the vector that the prover sends. -/
def kindUse : UnitUse := ⟨key% "entry_kind", kindUnit.declarations.name, [], []⟩

/-- **What an author chooses of the deployment**: the line at the purpose of the scheme, with the
tree as the commitment to the kind of the entries. -/
def choices : DeploymentChoices := ⟨0, .line purpose lineUse, [treeUse], [kindUse]⟩

/-- The names that the scheme is stated at: the three units, the line's hash on its one port,
charged to `lineCharge`, and the tree's hash on its two ports, charged to `hashCharge`. -/
def request : ModelRequest where
  units := [(QuodLibrary.Transport.declarations 1 3).name,
    (QuodLibrary.HashTree.declarations entries.key 1).name, kindUnit.declarations.name]
  services := [⟨lineService, Ideal.oracleKey, lineCharge, [QuodLibrary.Transport.port 1 3]⟩,
    ⟨hashService, Ideal.oracleKey, hashCharge,
      [QuodLibrary.HashTree.leafPort (QuodLibrary.HashTree.declarations entries.key 1).name
          entries.key 1,
        QuodLibrary.HashTree.nodePort (QuodLibrary.HashTree.declarations entries.key 1).name
          entries.key 1]⟩]
  problems := []

/-- The line's hash, a random function, its queries charged to `lineCharge`. -/
def lineRecipe : Ideal.Recipe library.interpretation :=
  QuodLibrary.Transport.oracle library.interpretation lineFound lineService lineCharge

/-- The tree's hash, a random function, its queries charged to `hashCharge`. -/
def hashRecipe : Ideal.Recipe library.interpretation :=
  QuodLibrary.HashTree.oracle library.interpretation leafFound nodeFound hashService hashCharge

def assembly : Assembly vocabulary where
  library := library
  sampling := sampling
  services := [lineRecipe, hashRecipe]

def model := assembly.model

/-- The statement of the goal of the scheme at a request of names and a position: the statement
over the registry of the assembly's one model, whose registry of deployments holds the reader of
commitments that the line's unit supplies. -/
def statement (names : ModelRequest) (position : Fin scheme.goals.length) : Prop :=
  assembly.statement names scheme position

end

end QuodSchemes.OpenedEntry
