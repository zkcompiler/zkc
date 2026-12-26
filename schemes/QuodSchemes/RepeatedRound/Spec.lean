module

public import QuodSchemes.RepeatedRound.Datum
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Supplied
public import Quod.Datum.Deployment

/-!
# What the goals of the repeated round assert

The scheme is the loop of rounds deployed over the line, at two naturals: the count of its
rounds, and the top value of a challenge. The size of a challenge is one more than the top value
(`QuodSchemes.RepeatedRound.sizeAt`), so that it is positive by its form, as a bounded type must
be to be inhabited. The relation is that the claim is true, and there are two goals: soundness,
with the error of a guess of a challenge at each line asked and at each round, one in the size
times the bias of a slot; and completeness, with no error. Its verifier and its prover are
generated: the registry of deployments of the assembly reads the deployment over the line into
the wrapper of the line around the programs that projection gives of the loop, and into the
sender of the line around its speaking group. The relation's witness is the prover's: a value
below the size, which the prover says at each round and which the relation does not read, so the
calling convention of the prover holds and both goals are covered.

The assembly is the library of the transport unit alone at one slot of one byte, whose record
supplies the reader of the line, with the hash of the line as its one random function, its
queries charged to the class of the goals. A challenge is the residue of the slot's byte modulo
the size, and a slot gives one only where the size divides 256 or is at most 16
(`Demonstrandum.reduces`): a top value below 16, or one less than a power of two up to 255. That
is a condition of the admission of the scheme at its naturals, not a constant of the scheme; a
deployment over a wider slot would hold larger challenges. A residue is not uniform where the
size does not divide 256: a value has at most one sixteenth more than its share of the bytes,
which is the factor `17 / 16` of the error of soundness. A slot gives a challenge at every byte,
so completeness has no error.

What an author chooses of the deployment is data too (`choices`): the line at the purpose, drawn by
the transport at slots of one byte, with the function that computes its hash by name. The catalogue
of the library gives the assembly above at it, and an instance of the scheme is made from it.

The vocabulary declares no primitive type, so no format of one is ever read: a Boolean claim,
the chunks of a proof and the values compared are written by the core. The statement at a count
of rounds, a top value and a position is the statement over the registry of the assembly's one
model, with admission and coverage.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport

@[expose] public section

/-- The relation: the claim, of the prover's witness, at the count of rounds and the top value.
The witness of a relation is what the honest prover is given, and the prover's role takes a
value below the size, which it says at each round; the claim holds or not whatever that value
is, so the relation does not read it. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, challenge 1], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

/-- The relation in hand. -/
def relationR : Resolved := .mk relation 0 [] [] [] []

/-- The purpose of the scheme, the root of its line. -/
def purpose : List UInt8 := [2]

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- The size of a challenge, one more than the top value, as an expression of the naturals. -/
def sizeExpression : NatExpr := .add (.parameter 1) (.literal 1)

/-- Soundness, with the error of a guess of a challenge at each line asked and at each round,
one in the size times the bias of a slot of one byte: `(queries + count) * (17 / 16) / size`. -/
def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.parameter 0) (.literal 1)))
    (.mul (.ratio (.literal 17) (.literal 16)) (.ratio (.literal 1) sizeExpression))

/-- Completeness, with the error zero: a slot gives a challenge at every byte, so the honest
prover's proof of a true claim is always accepted. -/
def complete : Goal Resolved where
  property := Property.completeness
  construction := none
  reductions := []
  error := .ratio (.literal 0) (.literal 1)

/-- **The scheme**: the loop of rounds deployed over the line, at a count of rounds and the top
value of a challenge. -/
def scheme (count top : Nat) : CheckedScheme :=
  ⟨[repeatedLinked], relationR, lineDeployment purpose 0 1 1, [count, top], [goal, complete]⟩

/-- The use of the transport: slots of one byte, and the hash of the line by the name of the
function that computes it. -/
def lineUse : UnitUse :=
  ⟨key% "line", record.name, [1], [.named key% "sha2-256.mgf1"]⟩

/-- **What an author chooses of the deployment**: the line at the purpose of the scheme. -/
def choices : DeploymentChoices := ⟨0, .line purpose lineUse, [], []⟩

/-- The formats of the library: those where no unit supplies a primitive type. The vocabulary
declares none, so none of these is ever read. -/
def formats : Formats (fun _ => Unit) := SuppliedType.formats []

/-- The library: the transport unit alone, at one slot of one byte. -/
def library : Library vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [entry _ 1 1]
  formats := formats
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- The hash is in scope of the vocabulary. -/
theorem found : vocabulary.operationInScope? (hash 1 1).key = some (hash 1 1) := by
  decide +kernel

/-- The vocabulary declares no primitive type, so no primitive coin type. -/
theorem plain (key : Key) : vocabulary.coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, QuodLibrary.Transport.vocabulary]

/-- The draws of the library: there is no primitive coin type to draw. -/
def sampling : Sampling library.interpretation :=
  ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The name of the one service, the hash of the line. -/
def lineService : Key := key% "line"

/-- The names that the scheme is stated at: the transport unit, and the hash of the line on its
one port, charged to `queries`. -/
def request : ModelRequest where
  units := [(declarations 1 1).name]
  services := [⟨lineService, Ideal.oracleKey, queries, [port 1 1]⟩]
  problems := []

/-- The hash of the line, the one random function, its queries charged to `queries`. -/
def service : Ideal.Recipe library.interpretation :=
  oracle library.interpretation found lineService queries

def assembly : Assembly vocabulary where
  library := library
  sampling := sampling
  services := [service]

def model := assembly.model

/-- The statement of a goal of the scheme at a request of names, a count of rounds, a top value
and a position: the statement over the registry of the assembly's one model, whose registry of
deployments holds the reader of the line that the transport unit supplies. -/
def statement (names : ModelRequest) (count top : Nat)
    (position : Fin (scheme count top).goals.length) : Prop :=
  assembly.statement names (scheme count top) position

end

end QuodSchemes.RepeatedRound
