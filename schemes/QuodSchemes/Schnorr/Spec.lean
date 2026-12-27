module

public import QuodSchemes.Schnorr.Datum
public import QuodLibrary.Group.Spec
public import QuodLibrary.MessageHash.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Mathlib.Data.Fintype.Card

/-!
# What the Schnorr goal asserts

The two protocols, the checks, the relation and the extraction are those of the text `schnorr.quod`,
whose data is in `QuodSchemes.Schnorr.Datum`. The scheme is the generation of a key and the signing
of a message, with the relation and the goal of unforgeability. Its keys, its verifier and its
prover are generated.

The goal is stated here and not in the text. A text does not say that one protocol is the setup of
another, and no goal of a text takes a reduction. The goal is stated at the deployment whose proof
is the transcript itself (`Demonstrandum.Deployment.transcript`), so a signature is the transcript.

The goal is existential unforgeability under chosen messages, with one reduction to the discrete
logarithm in the group by forking the adversary at the query of the challenge that its forgery
answers. Its error is a bound of that kind: the square root of the number of challenges times the
advantage of the solver, with the chance of guessing a challenge and of a collision of the
commitments that the signing oracle programs, each over the order of the group. The reduction names
a generic part that the theory's registry does not have: it would run the adversary twice from the
query of the challenge with the answers after it drawn again, and answer the signing oracle without
the secret by programming the challenge. So the goal is not covered, and its statement is false
until the registry has it.

The field, the group as a module over it and the generator are parameters. The code, the
group's functions, the uniform draws and the oracle on typed inputs are fixed here; the
problem of the discrete logarithm is the group unit's. The statement requires this exact
selection to succeed.

This scheme observes no serialization: its challenge has no byte tag or encoding of the
commitment, and the goal makes no claim about a deployed hash function.
-/

namespace QuodSchemes.Schnorr

open Demonstrandum Quod.Datum
open QuodLibrary.Group (carrier)

@[expose] public section

/-- The vocabulary of the scheme: what the units that the text uses declare. -/
abbrev vocabulary : Vocabulary := schnorr.vocabulary

/-! ## The goal -/

/-- The class charged for the challenge's queries. -/
def oracle : Key := key% "oracle"

/-- The key of the generic part that forks the adversary at a query of the challenge. The
theory's registry does not have it. -/
def forking : Key := key% "forking"

/-- The reduction to the discrete logarithm: the forking part, which runs the adversary twice
and calls the extraction once; the solver asks the problem nothing. -/
def reduction : Reduction Resolved :=
  ⟨⟨forking, extract.linked, .natural (.literal 2), .natural (.literal 1)⟩,
    QuodLibrary.Group.discreteLogarithm, []⟩

/-- The challenges that a play asks: the adversary's and the referee's one. -/
def challenges : Error := .add (.count oracle) (.ratio (.literal 1) (.literal 1))

/-- The goal of unforgeability, at the order of the group:
`sqrt (q * Adv) + q / p + s * (s + q) / p`, where `q` is the number of challenges that a play
asks, `s` the number of signatures that the adversary asks, `Adv` the advantage of the solver
of the discrete logarithm and `p` the order of the group. -/
def goal (order : Nat) : Goal Resolved where
  property := Property.unforgeability
  construction := none
  reductions := [reduction]
  error := .add (.squareRoot (.mul challenges (.advantage 0)))
    (.add (.mul challenges (.ratio (.literal 1) (.literal order)))
      (.mul (.count Property.signingClass)
        (.mul (.add (.count Property.signingClass) challenges)
          (.ratio (.literal 1) (.literal order)))))

/-! ## The scheme and its model -/

/-- The scheme, with its goal at the order of the group: the two protocols of the text and its
relation. -/
def scheme (order : Nat) : CheckedScheme :=
  ⟨[KeyGeneration.linked, Signing.linked], KeyPair.linked, [], [goal order]⟩

variable (F : Type) [Field F] [DecidableEq F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G]

/-- No byte representation is provided. -/
def typedOnly : Formats (carrier F G) :=
  ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩

variable [SampleableType F] (generator : G)

noncomputable def library : Library vocabulary where
  checked := rfl
  carrier := carrier F G
  inhabited := QuodLibrary.Group.inhabited F G
  units := [QuodLibrary.Group.arithmetic F G, QuodLibrary.Group.entry F G generator,
    QuodLibrary.MessageHash.entry (carrier F G)]
  equal := QuodLibrary.Group.equal F G
  formats := typedOnly F G
  readers := ReadersAligned.empty rfl
  supplied := rfl

noncomputable def interpretation := (library F G generator).interpretation

def cache : Key := key% "challenge.cache"

/-- Names accompanying the scheme and its goal position. -/
def request : ModelRequest where
  units := [QuodLibrary.Arithmetic.declarations.name, QuodLibrary.Group.declarations.name,
    QuodLibrary.MessageHash.declarations.name]
  services := [⟨cache, Ideal.oracleKey, oracle, [QuodLibrary.MessageHash.typed]⟩]
  problems := [QuodLibrary.Group.discreteLogarithm]

noncomputable def sampling : Sampling (interpretation F G generator) where
  primitive key coin := by
    show SampleableType (carrier F G key)
    unfold carrier QuodLibrary.Arithmetic.carrier
    by_cases grouped : key = key% "group"
    · subst grouped
      simp [schnorr.vocabulary, Vocabulary.coinType, Vocabulary.type?] at coin
    · by_cases scalar : key = key% "field"
      · subst scalar
        exact (inferInstance : SampleableType F)
      · exfalso
        simp only [schnorr.vocabulary, Vocabulary.coinType, Vocabulary.type?, List.find?] at coin
        simp [Ne.symm grouped, Ne.symm scalar] at coin

noncomputable def service : Ideal.Recipe (interpretation F G generator) :=
  @QuodLibrary.MessageHash.oracle vocabulary (interpretation F G generator) rfl cache oracle
    (inferInstance : DecidableEq G) (inferInstance : SampleableType F)

noncomputable def assembly : Assembly vocabulary where
  library := library F G generator
  sampling := sampling F G generator
  services := [service F G generator]

noncomputable def model := (assembly F G generator).model

/-- The scheme is instantiated at the order of the group, the number of scalars, and stated at
a generator whose multiples by the scalars are the elements of the group, each once: at the zero
generator every public key is zero and the pair of zeros is a signature of every message. The
statement is at the deployment whose proof is the transcript, over the registry of the assembly's
one model, with admission: the scheme is admitted and the model covers the goal. -/
def statement [Fintype F] (names : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) : Prop :=
  Function.Bijective (fun scalar : F => scalar • generator) →
    (assembly F G generator).statement .transcript names (scheme (Fintype.card F)) position

end

end QuodSchemes.Schnorr
