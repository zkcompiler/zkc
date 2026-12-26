module

public import QuodSchemes.OpenedEntry.Datum
public import QuodSchemes.OpenedEntry.Spec.Units
public import QuodLibrary.Transport.Opening.Spec
public import QuodLibrary.HashTree.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Supplied
public import Quod.Datum.Deployment

/-!
# What the goals of the opened entry assert

`opened_entry.quod` says the scheme, and `Datum` is written from it: the protocol, the check, the
relation, the goals and what is chosen of the deployment. The scheme is the opening of an entry
deployed over the line with a tree of hashes as the commitment of its kind: the prover's oracle
message, a vector of four naturals, is committed as the root of the tree, and the entry that the
decision asks is opened against it when it is asked. The relation is that the claim is true and
every entry of the vector is zero, and the goals are soundness and completeness. Its verifier is
generated: the registry of deployments of the assembly reads the deployment with the reader of the
line with commitments that the line's unit supplies (`QuodLibrary.Transport.commitmentReader`), into
the verifier in hand around the programs that projection gives. Its prover is generated alike, the
sender in hand around the program of the speaking group that projection gives.

The error of soundness is written with the counts of the model's two classes, the queries of the
line's hash (`lineCharge`) and of the tree's hash (`hashCharge`). Its first term is the author's
evidence at the ideal game: a false claim is accepted only where the natural drawn is the entry at
the position computed from the two positions drawn, one in the size, times the bias of a block of
three slots of 32 bytes, `((2 ^ 128 + 1) / 2 ^ 128) ^ 3`. The sizes of the three coins divide
`2 ^ 256`, the number of values of a slot, so the slots draw them uniformly and the factor is slack:
the line's drawing has one ratio for every coin type (`Demonstrandum.slotRatio`), and the evidence
is stated at that drawing. Its second term bounds the loss of the tree over digests of 32 bytes. The
deployed route pays less: the decision asks one entry of a tree of depth two, so the opening costs
three hashes, and two values are heard, the root and the opening. The counts of the goal allow twice
the hashes of the opening and as many more roots.

The error of completeness is zero: a slot of 32 bytes reduces to every coin of the block, two
positions below four and a natural below `2 ^ 128`, whatever its bytes are, so the honest prover's
proof of a related claim is always accepted.

The assembly is the library of the line's unit at one slot of 32 bytes and three coins, with the
reader of commitments that serves the tree at digests of 32 bytes, of the unit of the tree at the
key of the kind, and of the unit of the kind, with the line's hash and the tree's hash as its two
random functions. The vocabulary declares no primitive type, so no format of one is ever read: a
Boolean claim, the chunks of a proof and the entries are written by the core.

What the text chooses of the deployment is `choices`: the line at a purpose, in a format and at a
slot, the tree at the size of a digest as the commitment to the kind of the entries, and the unit
that declares the kind. The deployment of the scheme is written here, and it is the one that these
choices ask for, at blocks of three coins (`chosen`). The tree is used under the key of the kind
that it serves, so its hash and the class of its queries have that key.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- The bytes of a slot of the line. -/
abbrev slot : Nat := 32

/-- The bytes of a digest of the tree. -/
abbrev digest : Nat := 32

/-- **The vocabulary of the scheme**: what its text uses, the kind, and what the units of its
deployment declare: the line at one slot of 32 bytes and three coins, so that one block of three
coins fits a line, and the tree's hashes under the key of the kind at digests of 32 bytes. -/
def vocabulary : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash slot 3, QuodLibrary.HashTree.leafHash entries.key digest,
      QuodLibrary.HashTree.nodeHash entries.key digest],
    [entries]⟩

/-- The purpose of the scheme, the root of its line. It is the one that the text chooses
(`chosen`). -/
def purpose : List UInt8 := [3]

/-- The class of the queries of the line's hash. -/
def lineCharge : Key := key% "line.queries"

/-- The class of the queries of the tree's hash, which is used under the key of the kind. -/
def hashCharge : Key := key% "entries.queries"

/-- Soundness, with an error that bounds that of the deployed route. Its first term is the
evidence's: the lines asked, the three values that the extracting player hears and the one block,
each at one in the size times the bias of a block of three slots of 32 bytes,
`((2 ^ 128 + 1) / 2 ^ 128) ^ 3`. Its second is the tree's loss over digests of 32 bytes,
`asked * (3 * asked + noted) / 2 ^ 256`, at the queries of the tree's hash and six more (`asked`),
twice the hashes of the one opening at depth two, and at the roots noted, the lines asked at each of
two messages, and the two messages. -/
def goal : Goal Resolved := Entry.goals[0]

/-- Completeness, with the error zero: the honest prover's proof of a related claim is always
accepted. -/
def complete : Goal Resolved := Entry.goals[1]

/-- The units of commitments that the reader serves: the tree at digests of 32 bytes. -/
def served : List QuodLibrary.Transport.ServedUnit :=
  [⟨QuodLibrary.HashTree.commitmentUnit, QuodLibrary.HashTree.hashKey, [digest]⟩]

/-- The provider of the kind: the tree. -/
def providers : List ProviderChoice :=
  [⟨entries.key, QuodLibrary.HashTree.commitmentUnit.name, QuodLibrary.HashTree.hashKey⟩]

/-- **The scheme**: the opening of an entry deployed over the line, at one slot of 32 bytes and
three coins, with the tree as the commitment of its kind, with its two goals. -/
def scheme : CheckedScheme :=
  ⟨Entry.stages, Entry.relation,
    QuodLibrary.Transport.commitmentDeployment purpose 0 slot 3 providers, [], Entry.goals⟩

/-- What the text chooses of the deployment. -/
abbrev choices : DeploymentChoices := Entry.choices

/-- The use of the line that the text chooses: slots of 32 bytes, and the hash of the line by the
name of the function that computes it. -/
def lineUse : UnitUse := choices.carrier.transport?.get rfl

/-- The use of the tree that the text chooses, under the key of the kind that it serves: digests of
32 bytes, and its hash by the name of the function that computes it. -/
def treeUse : UnitUse := choices.commitments[0]

/-- The use of the unit that declares the kind. -/
def kindUse : UnitUse := choices.uses[0]

/-- **The deployment of the scheme is the one that the text chooses**, at blocks of three coins and
at the units that the scheme serves: the line at its purpose, in its format and at its slot, with
the tree at its digests as the provider of the kind. The units that the text uses are the line with
commitments, the tree and the unit of the kind, and no other. The names of the functions that
compute the two hashes are no part of it: the statement takes each hash as a random function, and
an instance has the names. -/
theorem chosen :
    QuodLibrary.Transport.commitmentDeployment? served choices 3 = some scheme.deployment ∧
      choices.all = [lineUse, treeUse, kindUse] ∧
      choices.all.map (·.unit) = [lineRecord.name, treeRecord.name, kindRecord.name] :=
  ⟨rfl, rfl, rfl⟩

/-- The formats of the library: those where no unit supplies a primitive type. The vocabulary
declares none, so none of these is ever read. -/
def formats : Formats (fun _ => Unit) := SuppliedType.formats []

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

/-- The library: the line's unit at one slot of 32 bytes and three coins with the reader of
commitments that serves the tree, the unit of the tree at the key of the kind and digests of 32
bytes, and the unit of the kind. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entryCommitted _ slot 3 served,
    QuodLibrary.HashTree.entry _ entries.key digest, kindUnit]
  formats := formats
  readers := readersAligned
  supplied := by decide +kernel

/-- The line's hash is in scope of the vocabulary. -/
theorem lineFound : vocabulary.operationInScope? (QuodLibrary.Transport.hash slot 3).key =
    some (QuodLibrary.Transport.hash slot 3) := by
  decide +kernel

/-- The hash of a leaf is in scope of the vocabulary. -/
theorem leafFound :
    vocabulary.operationInScope? (QuodLibrary.HashTree.leafHash entries.key digest).key =
      some (QuodLibrary.HashTree.leafHash entries.key digest) := by
  decide +kernel

/-- The hash of a node is in scope of the vocabulary. -/
theorem nodeFound :
    vocabulary.operationInScope? (QuodLibrary.HashTree.nodeHash entries.key digest).key =
      some (QuodLibrary.HashTree.nodeHash entries.key digest) := by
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

/-- The names that the scheme is stated at: the three units, the line's hash on its one port,
charged to `lineCharge`, and the tree's hash on its two ports, charged to `hashCharge`. -/
def request : ModelRequest where
  units := [(QuodLibrary.Transport.declarations slot 3).name,
    (QuodLibrary.HashTree.declarations entries.key digest).name, kindUnit.declarations.name]
  services := [⟨lineService, Ideal.oracleKey, lineCharge, [QuodLibrary.Transport.port slot 3]⟩,
    ⟨hashService, Ideal.oracleKey, hashCharge,
      [QuodLibrary.HashTree.leafPort (QuodLibrary.HashTree.declarations entries.key digest).name
          entries.key digest,
        QuodLibrary.HashTree.nodePort (QuodLibrary.HashTree.declarations entries.key digest).name
          entries.key digest]⟩]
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
