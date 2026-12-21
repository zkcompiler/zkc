module

public import QuodSchemes.Schnorr.Datum
public import QuodLibrary.Group.Spec
public import QuodLibrary.MessageHash.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Mathlib.Data.Fintype.Card

/-!
# What the Schnorr goal asserts

The scheme is the key generation and the signing, deployed directly (the signature is the
transcript), with the relation and the goal of unforgeability. Its keys, verifier and prover
are generated.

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

/-- The scheme, with its goal at the order of the group: the key generation and the signing,
deployed directly, and the relation. -/
def scheme (order : Nat) : CheckedScheme :=
  ⟨[keyStage, signingStage], linkedRelation, .direct, [], [goal order]⟩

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
      simp [vocabulary, Vocabulary.coinType, Vocabulary.type?] at coin
    · by_cases scalar : key = key% "field"
      · subst scalar
        exact (inferInstance : SampleableType F)
      · exfalso
        simp only [vocabulary, Vocabulary.coinType, Vocabulary.type?, List.find?] at coin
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
statement is the statement over the registry of the assembly's one model, with admission: the
scheme is admitted and the model covers the goal. -/
def statement [Fintype F] (names : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) : Prop :=
  Function.Bijective (fun scalar : F => scalar • generator) →
    (assembly F G generator).statement names (scheme (Fintype.card F)) position

end

end QuodSchemes.Schnorr
