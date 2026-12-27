module

public import QuodSchemes.EqualRatioLine.Datum
public import QuodLibrary.Arithmetic.Spec.Presented
public import QuodLibrary.Transport.Spec
public import QuodLibrary.Transport.Wrapper
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme

/-!
# What the goals of equal ratio over the line assert

The protocol, its check, the relation, what is chosen of the deployment and the goals are those of
the text `equal_ratio_line.quod`, whose data is in `QuodSchemes.EqualRatioLine.Datum`. The claim is
four field elements `(g, h, u, v)`, and it holds where `u = x * g` and `v = x * h` for one `x`, the
witness. The protocol is one block of coins between two messages. The prover samples a nonce `r` and
says the commitment `(r * g, r * h)`; the verifier draws a coin `c` of the field; the prover says
the response `r + c * x`; and a told check asks the two equations of the response, of the claim, the
commitment and the coin. In `QuodSchemes.EqualRatio` the same challenge is an operation that the
prover asks. Here it is a coin that the verifier draws, so a deployment says where it comes from.

The scheme is deployed over the line: a proof is the chunks of the commitment and the response, and
the coin of the field is reduced from the one slot of a seed, the answer of the line's hash at what
was heard. Its verifier and its prover are generated: the deployment over the line makes the wrapper
of the line around the programs that projection gives of the verifier, and the line's sender around
the prover's.

There are two parameters. The width is the number of bytes of the slot, which the deployment names.
The field comes with its presentation (`QuodLibrary.Arithmetic.Presented`): the ranks of its
elements, from which a coin is reduced, and their format in a fixed number of bytes, in which a
claim is written on the line and a message in its chunk. The two numbers of bytes are not one: the
integers modulo a number of 255 bits are written in 32 bytes each and take a slot of 64.

**The text says the scheme at one choice of the numbers**: a slot of 64 bytes, and the integers
modulo `2 ^ 255 - 19`, each in 32 bytes. The goals are proved at others too, so the choices, the
error of soundness and the scheme are functions of the numbers here. At the numbers of the text they
are what the text says (`said`). The goals are stated at the deployment over the line at the purpose
of the choices, in their format and at their slot (`chosen`), with blocks of one coin (`overLine`).

The assembly is the library of the field's unit, so presented, and of the transport unit at the
width, with the hash of the line as its one random function and the uniform draws of the field, the
prover's nonce among them. A library holds that its vocabulary is checked, which is decided at each
width by computation, so the assembly and the statement take it as a premise (`checked`).

A slot gives a coin of the field only where its bytes reduce to the number of elements
(`Demonstrandum.reduces`). That is a condition of the admission of the scheme, and the scheme is
stated at the number of elements that the presentation gives. The least width that reduces to it
is a choice of a deployment and no part of the scheme.

There are two goals. The error of soundness is one more than the lines asked, times the ratio of
the bias of a slot, over the number of elements. The error of completeness is zero.

SKELETON: real. The two goals are proved in `QuodSchemes.EqualRatioLine.Soundness` and
`QuodSchemes.EqualRatioLine.Completeness`.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibrary.Arithmetic (Presented carrier)

@[expose] public section

/-- The vocabulary of the scheme at a width: that of the code, which is the field and its operations
and says nothing of the line, and the transport unit's declarations at one slot of that many
bytes. -/
def vocabulary (width : Nat) : Vocabulary where
  types := equal_ratio_line.vocabulary.types
  functions := equal_ratio_line.vocabulary.functions ++
    (QuodLibrary.Transport.vocabulary width 1).functions
  operations := (QuodLibrary.Transport.vocabulary width 1).operations
  kinds := []

/-- The purpose of the scheme, the root of its line: the one that the text chooses. -/
def purpose : List UInt8 :=
  match Line.choices.carrier with
  | .line purpose _ => purpose
  | _ => []

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- Soundness at a width and a number of elements: the goal of the text with the error
`(queries + 1) * (1 + 16 ^ -width) / size`, the share of one coin of the field, for each line asked
and for the verifier's own, times the most of its share that a slot gives a coin. -/
def goal (width size : Nat) : Goal Resolved :=
  { Line.goals[0] with
    error := .mul (.add (.count queries) (.ratio (.literal 1) (.literal 1)))
      (.mul (.ratio (.literal (16 ^ width + 1)) (.literal (16 ^ width)))
        (.ratio (.literal 1) (.literal size))) }

/-- Completeness, with the error zero: that the prover's proof of a related claim is always
accepted. -/
def complete : Goal Resolved := Line.goals[1]

/-- **The scheme**, at a width of the slot and a number of field elements. The width is in the error
of soundness alone. -/
def scheme (width size : Nat) : CheckedScheme :=
  ⟨Line.stages, Line.relation, [], [goal width size, complete]⟩

/-- The use of the transport that the text chooses, at a width: one slot of that many bytes, and the
hash of the line by the name of the function that computes it. -/
def lineUse (width : Nat) : UnitUse :=
  { Line.choices.carrier.transport?.get rfl with arguments := [width] }

/-- The use of the field that the text chooses, at a modulus and the bytes of an element. -/
def fieldUse (modulus bytes : Nat) : UnitUse :=
  { Line.choices.uses[0] with arguments := [modulus, bytes] }

/-- **What an author chooses of the deployment**, at a width of the slot, a modulus and the bytes of
an element: the line at the purpose of the scheme, and the field. -/
def choices (width modulus bytes : Nat) : DeploymentChoices :=
  { Line.choices with
    carrier := .line purpose (lineUse width)
    uses := [fieldUse modulus bytes] }

/-- **What these choices say of the deployment**, at every slot: the line at the purpose in the
first format, by the library's transport at a slot of that many bytes, and the library's field. The
scheme is of a number of field elements and not of a modulus: that an instance is over the field of
the modulus is for what is published. -/
theorem chosen (width modulus bytes : Nat) :
    choices width modulus bytes =
        ⟨0, .line purpose (lineUse width), [], [fieldUse modulus bytes]⟩ ∧
      (lineUse width).unit = record.name ∧ (lineUse width).arguments = [width] ∧
      (fieldUse modulus bytes).unit = QuodLibrary.Arithmetic.record.name :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The choices and the goals of the text are these at its numbers**: a slot of 64 bytes, and the
integers modulo `2 ^ 255 - 19`, each in 32 bytes. -/
theorem said : Line.choices = choices 64 (2 ^ 255 - 19) 32 ∧
    Line.goals = (scheme 64 (2 ^ 255 - 19)).goals :=
  ⟨rfl, rfl⟩

/-- The name of the one service, the hash of the line. -/
def lineService : Key := key% "line"

/-- The names that the scheme is stated at: the two units, and the hash of the line on its one
port, charged to `queries`. -/
def request (width : Nat) : ModelRequest where
  units := [QuodLibrary.Arithmetic.declarations.name, (declarations width 1).name]
  services := [⟨lineService, Ideal.oracleKey, queries, [port width 1]⟩]
  problems := []

/-- The hash is in scope of the vocabulary. -/
theorem found (width : Nat) :
    (vocabulary width).operationInScope? (hash width 1).key = some (hash width 1) := rfl

/-- **The deployment that the goals are stated at**: over the line at the purpose in the first
format, at one slot of the width, where the field has as many elements as it is presented with. -/
def overLine (width : Nat) (F : Type) [Field F] (presented : Presented F) : Deployment :=
  lineDeployment purpose 0 width 1 (QuodLibrary.Arithmetic.ranks F presented).sizes

variable (width : Nat) (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- The library: the field's unit, with the field ranked and written as it is presented, and the
transport unit at one slot of the width. -/
def library : Library (vocabulary width) where
  checked := checked
  carrier := carrier F
  inhabited := QuodLibrary.Arithmetic.inhabited F
  units := [QuodLibrary.Arithmetic.entry F, entry (carrier F) width 1]
  equal := QuodLibrary.Arithmetic.equal F
  formats := QuodLibrary.Arithmetic.formats F presented
  ranks := QuodLibrary.Arithmetic.ranks F presented
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- The interpretation of the library. -/
abbrev interpretation : Interpretation (vocabulary width) :=
  (library width checked F presented).interpretation

variable [SampleableType F]

/-- The uniform draws: of a field element, the one primitive coin type. -/
def sampling : Sampling (interpretation width checked F presented) where
  primitive key coin := by
    show SampleableType (carrier F key)
    unfold carrier
    split
    · infer_instance
    · next other =>
      simp [vocabulary, equal_ratio_line.vocabulary, Vocabulary.coinType,
        Vocabulary.type?, Ne.symm other] at coin

/-- The hash of the line, the one random function, its queries charged to `queries`. -/
def service : Ideal.Recipe (interpretation width checked F presented) :=
  oracle (interpretation width checked F presented) (found width) lineService queries

def assembly : Assembly (vocabulary width) where
  library := library width checked F presented
  sampling := sampling width checked F presented
  services := [service width checked F presented]

def model : Model (vocabulary width) := (assembly width checked F presented).model

/-- The statement of a goal of the scheme over a presented field, at a request of names and a
position: the statement at the deployment over the line, over the registry of the assembly's one
model. -/
def statement (names : ModelRequest)
    (position : Fin (scheme width presented.ranked.size).goals.length) : Prop :=
  (assembly width checked F presented).statement (overLine width F presented) names
    (scheme width presented.ranked.size) position

end

end QuodSchemes.EqualRatioLine
