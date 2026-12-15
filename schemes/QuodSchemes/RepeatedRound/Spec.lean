module

public import QuodSchemes.RepeatedRound.Datum
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme

/-!
# What the goals of the repeated round assert

The scheme is the loop of rounds deployed over the line, at the one natural that counts its
rounds, with the relation that the claim is true and two goals: soundness, with the error of a
guess of a coin at each line asked and at each round, and completeness with no error. Its
verifier and its prover are generated: the registry of deployments of the assembly reads the
deployment over the line into the wrapper of the line around the programs that projection gives
of the loop, and into the sender of the line around its speaking group. The relation's witness
is the prover's: a bit, which the prover says at each round and which the relation does not
read, so the calling convention of the prover holds and both goals are covered.

The assembly is the library of the transport unit alone at one slot of one byte, whose record
supplies the reader of the line, with the hash of the line as its one random function, its
queries charged to the class of the soundness goal. The vocabulary declares no primitive type,
so no format of one is ever read: a Boolean claim and the chunks of a proof are written by the
core. The statement at a count of rounds and a position is the statement over the registry of
the assembly's one model, with admission and coverage.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport

@[expose] public section

/-- The relation: the claim, of the prover's witness, at the count of rounds. The witness of a
relation is what the honest prover is given, and the prover's role takes a bit, which it says
at each round; the claim holds or not whatever that bit is, so the relation does not read it. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

/-- The relation in hand. -/
def relationR : Resolved := .mk relation 0 [] [] [] []

/-- The purpose of the scheme, in the root of its line. -/
def purpose : List UInt8 := [2]

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- Soundness, with the error of a guess of a coin at each line asked and at each round. -/
def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.parameter 0) (.literal 1)))
    (.ratio (.literal 1) (.literal 2))

/-- Completeness, with no error: the honest run over the line accepts a true claim. -/
def complete : Goal Resolved where
  property := Property.completeness
  construction := none
  reductions := []
  error := .ratio (.literal 0) (.literal 1)

/-- **The scheme**: the loop of rounds deployed over the line, at a count of rounds. -/
def scheme (count : Nat) : CheckedScheme :=
  ⟨[repeatedLinked], relationR, lineDeployment purpose 0 1 1, [count], [goal, complete]⟩

/-- The formats of the library. The vocabulary declares no primitive type, so none of these is
ever read. -/
def formats : Formats (fun _ => Unit) :=
  ⟨fun _ _ _ => .empty, fun _ _ _ => none, fun _ _ => none⟩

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

/-- The statement of a goal of the scheme at a request of names, a count of rounds and a
position: the statement over the registry of the assembly's one model, whose registry of
deployments holds the reader of the line that the transport unit supplies. -/
def statement (names : ModelRequest) (count : Nat) (position : Fin (scheme count).goals.length) :
    Prop :=
  assembly.statement names (scheme count) position

end

end QuodSchemes.RepeatedRound
