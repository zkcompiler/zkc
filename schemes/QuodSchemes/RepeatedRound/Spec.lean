module

public import QuodSchemes.RepeatedRound.Datum
public import QuodLibrary.Transport.Spec
public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Demonstrandum.Statement.Supplied

/-!
# What the goals of the repeated round assert

The protocols, the relation, what is chosen of the deployment and the goals are those of the text
`repeated_round.quod`, whose data is in `QuodSchemes.RepeatedRound.Datum`. The scheme is its loop of
rounds, at two naturals: the count of its rounds, and the top value of a challenge. The size of a
challenge is one more than the top value: a type below a bound is the type of a coin and of a value
that is said only where the bound is positive by its form, as one with a constant term is. The
relation is that the claim is true, and there are two goals: soundness, with the error of a guess of
a challenge at each line asked and at each round, one in the size times the bias of a slot; and
completeness, with no error. Its verifier and its prover are generated: the deployment over the line
makes the wrapper of the line around the programs that projection gives of the loop, and the sender
of the line around its speaking group. The relation's witness is the prover's: a value below the
size, which the prover says at each round and which the relation does not read, so the calling
convention of the prover holds and both goals are covered.

The assembly is the library of the transport unit alone at one slot of one byte, with the hash of
the line as its one random function, its queries charged to the class of the goals. A challenge is
the residue of the slot's byte modulo the size, and a slot gives one only where the size divides 256
or is at most 16 (`Demonstrandum.reduces`): a top value below 16, or one less than a power of two up
to 255. That is a condition of the admission of the scheme at its naturals, not a constant of the
scheme; a deployment over a wider slot would hold larger challenges. A residue is not uniform where
the size does not divide 256: a value has at most one sixteenth more than its share of the bytes,
which is the factor `17 / 16` of the error of soundness. A slot gives a challenge at every byte, so
completeness has no error.

What the text chooses of the deployment is `Rounds.choices`: the line at a purpose, drawn by the
transport at slots of one byte, with the function that computes its hash by name (`chosen`). The
goals are stated at the deployment over the line at that purpose, in that format and at that slot,
with blocks of one coin (`overLine`). The catalogue of the library makes this deployment of the
choices and gives the assembly above at them, and an instance of the scheme is made from them.

The vocabulary declares no primitive type, so no format of one is ever read: a Boolean claim,
the chunks of a proof and the values compared are written by the core. The statement at a count
of rounds, a top value and a position is the statement over the registry of the assembly's one
model, with admission and coverage.
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Quod.Datum QuodLibrary.Transport

@[expose] public section

/-- The vocabulary of the scheme: the transport unit's, at one slot of one byte. -/
abbrev vocabulary : Vocabulary := QuodLibrary.Transport.vocabulary 1 1

/-- The purpose of the scheme, the root of its line: the one that the text chooses. -/
def purpose : List UInt8 :=
  match Rounds.choices.carrier with
  | .line purpose _ => purpose
  | _ => []

/-- The use of the transport that the text chooses: slots of one byte, and the hash of the line by
the name of the function that computes it. -/
def lineUse : UnitUse := Rounds.choices.carrier.transport?.get rfl

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- Soundness, with the error of a guess of a challenge at each line asked and at each round,
one in the size times the bias of a slot of one byte: `(queries + count) * (17 / 16) / size`. -/
def goal : Goal Resolved := Rounds.goals[0]

/-- Completeness, with the error zero: a slot gives a challenge at every byte, so the honest
prover's proof of a true claim is always accepted. -/
def complete : Goal Resolved := Rounds.goals[1]

/-- **The scheme**: the loop of rounds, at a count of rounds and the top value of a challenge. -/
def scheme (count top : Nat) : CheckedScheme :=
  ⟨Rounds.stages, Rounds.relation, [count, top], Rounds.goals⟩

/-- **What the text chooses of the deployment**: the line at the purpose in the first format, by the
library's transport at slots of one byte, and no other unit. -/
theorem chosen : Rounds.choices = ⟨0, .line purpose lineUse, [], []⟩ ∧
    lineUse.unit = record.name ∧ lineUse.arguments = [1] :=
  ⟨rfl, rfl, rfl⟩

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

/-- **The deployment that the goals are stated at**: over the line at the purpose in the first
format, at one slot of one byte. The library ranks no primitive type. -/
def overLine : Deployment := lineDeployment purpose 0 1 1 library.interpretation.ranks.sizes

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
and a position: the statement at the deployment over the line, over the registry of the assembly's
one model. -/
def statement (names : ModelRequest) (count top : Nat)
    (position : Fin (scheme count top).goals.length) : Prop :=
  assembly.statement overLine names (scheme count top) position

end

end QuodSchemes.RepeatedRound
