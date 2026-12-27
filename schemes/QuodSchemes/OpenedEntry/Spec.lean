module

public import QuodSchemes.OpenedEntry.Datum
public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibrary.Transport.Spec
public import QuodLibrary.HashTree.Prover.Datum
public import QuodLibrary.HashTree.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Supplied
public import Quod.Datum.Deployment
import Demonstrandum.Semantics.Function

/-!
# What the goals of the opened entry assert

`opened_entry.quod` says the scheme, and `Datum` is written from it: the kind of the oracle message,
the protocol, the check, the relation, the goals and what is chosen of the deployment. The scheme is
the opening of an entry deployed over the line with a tree of hashes as the commitment of its kind:
the prover's oracle message, a vector of four naturals, is committed as the root of the tree, and
the entry that the decision asks is opened against it when it is asked. The relation is that the
claim is true and every entry of the vector is zero, and the goals are soundness and completeness.
Its verifier and its prover are generated: the deployment over the line with commitments makes the
verifier in hand around the programs that projection gives of the verifier, and the sender in hand
around the program that it gives of the speaking group.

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

The assembly is the library of the line's unit at one slot of 32 bytes and three coins and of the
unit of the tree at the key of the kind and digests of 32 bytes, with the line's hash and the tree's
hash as its two random functions. The one primitive type of the vocabulary is that of a digest that
the tree says, whose format the tree's unit supplies: the root and the siblings of an entry are
written by it, and a Boolean claim and the entries by the core.

What the text chooses of the deployment is `choices`: the line at a purpose, in a format and at a
slot, and the tree at the size of a digest as the commitment to the kind of the entries (`chosen`).
The goals are stated at the deployment over the line at that purpose, in that format and at that
slot, with the tree at that size for the kind (`uses`, `runs`), and with blocks of three coins
(`overLine`): what the library's catalogue makes of the choices
(`QuodSchemes.OpenedEntry.overLine_chosen`, in `Instance`). The tree is used under the key of the
kind that it serves, so its hash, its digests and the class of its queries have that key.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Quod.Datum

@[expose] public section

/-- The length of the vector committed. -/
def length : Nat := 4

/-- **The kind of the oracle message**, as the text declares it: a fixed vector of naturals of this
length, asked at a position and answered by the natural there. -/
def entries : KindDecl := entries.kind

/-- The bytes of a slot of the line. -/
abbrev slot : Nat := 32

/-- The bytes of a digest of the tree. -/
abbrev digest : Nat := 32

/-- The names of the type of a digest that the tree says and of its two functions, under the key of
the kind. -/
abbrev digestNames : QuodLibrary.Digest.Names := QuodLibrary.HashTree.names entries.key

/-- **The vocabulary of the scheme**: the kind that its text declares, and what the units of its
deployment declare: the line at one slot of 32 bytes and three coins, so that one block of three
coins fits a line, and, under the key of the kind and at digests of 32 bytes, the tree's hashes and
the type of a digest that it says with its two functions. -/
def vocabulary : Vocabulary :=
  ⟨[digestNames.declared],
    [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked, digestNames.packing digest,
      digestNames.unpacking digest],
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

/-- **The scheme**: the opening of an entry, its relation and its two goals. -/
def scheme : CheckedScheme := ⟨Entry.stages, Entry.relation, [], Entry.goals⟩

/-- What the text chooses of the deployment. -/
abbrev choices : DeploymentChoices := Entry.choices

/-- The use of the line that the text chooses: slots of 32 bytes, and the hash of the line by the
name of the function that computes it. -/
def lineUse : UnitUse := choices.carrier.transport?.get rfl

/-- The use of the tree that the text chooses, under the key of the kind that it serves: digests of
32 bytes, and its hash by the name of the function that computes it. -/
def treeUse : CommitmentUse := choices.commitments[0]

/-- **What the text chooses of the deployment**: the line at the purpose in the first format, by the
library's transport at slots of 32 bytes, and the library's tree at digests of 32 bytes as the
commitment to the kind of the entries, and no other unit. The names of the functions that compute
the two hashes are chosen too: the statement takes each hash as a random function, and an instance
has the names. -/
theorem chosen : choices = ⟨0, .line purpose lineUse, [treeUse], []⟩ ∧
    lineUse.unit = QuodLibrary.Transport.record.name ∧ lineUse.arguments = [slot] ∧
    treeUse.kind = entries ∧ treeUse.unit = QuodLibrary.HashTree.record.name ∧
      treeUse.arguments = [digest] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The layout of the tree of the vector. -/
def layout : QuodLibrary.HashTree.Layout :=
  (QuodLibrary.HashTree.shape? entries).get (by decide +kernel)

/-- **The one use of the deployment**: the kind with the code of the tree at its key, in the first
format and at digests of 32 bytes. -/
def uses : List Use := [⟨entries, QuodLibrary.HashTree.code entries.key 0 digest [] entries layout⟩]

/-- What a prover runs of the use: the two programs of the tree. -/
def runs (_ : Use) : CommittingCode :=
  QuodLibrary.HashTree.committing entries.key 0 digest [] entries layout

/-- The types that the units supply: the digests of 32 bytes that the tree says. -/
def types : List SuppliedType := [QuodLibrary.Digest.supplied digestNames digest]

/-- The library: the line's unit at one slot of 32 bytes and three coins, and the unit of the tree
at the key of the kind and digests of 32 bytes, with the type that the tree supplies. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := SuppliedType.carriers types
  inhabited := SuppliedType.inhabited_carriers types
  units := [QuodLibrary.Transport.entry _ slot 3,
    QuodLibrary.HashTree.entry _ entries.key digest rfl]
  equal := SuppliedType.equals types
  formats := SuppliedType.formats types
  ranks := SuppliedType.ranks types
  readers := by exact ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

/-- **The deployment that the goals are stated at**: over the line at the purpose in the first
format, at one slot of 32 bytes and with blocks of three coins, with the tree as the commitment to
the kind of the entries. -/
def overLine : Deployment :=
  QuodLibrary.Transport.committedDeployment vocabulary (committingUses runs uses) purpose 0 slot 3
    library.interpretation.ranks.sizes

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

/-- The one primitive type of the vocabulary, that of a digest, is no coin type. -/
theorem plain (key : Key) : vocabulary.coinType key = false := by
  unfold Vocabulary.coinType
  split
  · next found =>
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    rfl
  · rfl

/-- The draws of the library: there is no primitive coin type to draw. -/
def sampling : Sampling library.interpretation :=
  ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The name of the service of the line's hash. -/
def lineService : Key := key% "line"

/-- The name of the service of the tree's hash: the key of the kind that the tree serves. -/
def hashService : Key := key% "entries"

/-- The names that the scheme is stated at: the two units, the line's hash on its one port,
charged to `lineCharge`, and the tree's hash on its two ports, charged to `hashCharge`. -/
def request : ModelRequest where
  units := [(QuodLibrary.Transport.declarations slot 3).name,
    (QuodLibrary.HashTree.declarations entries.key digest).name]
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

/-- The statement of a goal of the scheme at a request of names and a position: the statement at the
deployment over the line with the tree, over the registry of the assembly's one model. -/
def statement (names : ModelRequest) (position : Fin scheme.goals.length) : Prop :=
  assembly.statement overLine names scheme position

end

end QuodSchemes.OpenedEntry
