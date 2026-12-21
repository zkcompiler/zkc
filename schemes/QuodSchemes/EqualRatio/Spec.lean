module

public import QuodSchemes.EqualRatio.Datum
public import QuodLibrary.Arithmetic.Spec
public import QuodLibrary.Hash.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Mathlib.Data.Fintype.Card

/-!
# What the equal-ratio goals assert

The scheme is the protocol's description, deployed directly (the proof is the transcript), with
the relation and the two goals. Its verifier and its prover are generated.

The field and its mathematical instances are parameters. The code, its
field operations, the uniform draws and the oracle on typed inputs are
fixed here. Each statement requires this exact selection to succeed.

This scheme observes no serialization. Its challenge has no byte tag or
encoding, and the goals make no claim about a deployed hash function.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (carrier)
open QuodLibrary.Hash (challenge)

@[expose] public section

/-- The scheme, with its two goals: the protocol, deployed directly, and the relation. -/
def scheme (size : Nat) : CheckedScheme :=
  ⟨[stage], linkedRelation, .direct, [], [goal size, complete]⟩

variable (F : Type) [Field F] [DecidableEq F]

/-- No byte representation is provided. The code equations hold for any
choice of formats, including this one. -/
def typedOnly : Formats (carrier F) :=
  ⟨fun _ _ _ => .empty, fun _ _ _ => none⟩

def library : Library vocabulary where
  checked := rfl
  carrier := carrier F
  inhabited := QuodLibrary.Arithmetic.inhabited F
  units := [QuodLibrary.Arithmetic.entry F, QuodLibrary.Hash.entry (carrier F)]
  equal := QuodLibrary.Arithmetic.equal F
  formats := typedOnly F
  readers := ReadersAligned.empty rfl
  supplied := rfl

def interpretation := (library F).interpretation

def cache : Key := key% "challenge.cache"

/-- Names accompanying the scheme and its goal position. -/
def request : ModelRequest where
  units := [QuodLibrary.Arithmetic.declarations.name, QuodLibrary.Hash.declarations.name]
  services := [⟨cache, Ideal.oracleKey, oracle, [QuodLibrary.Hash.typed]⟩]
  problems := []

variable [SampleableType F]

def sampling : Sampling (interpretation F) where
  primitive key coin := by
    show SampleableType (carrier F key)
    unfold carrier
    split
    · infer_instance
    · next other =>
      simp [vocabulary, QuodLibrary.Arithmetic.vocabulary, Vocabulary.coinType,
        Vocabulary.type?, Ne.symm other] at coin

def service : Ideal.Recipe (interpretation F) :=
  @QuodLibrary.Hash.oracle vocabulary (interpretation F) rfl cache oracle
    (inferInstance : DecidableEq F) (inferInstance : SampleableType F)

def assembly : Assembly vocabulary where
  library := library F
  sampling := sampling F
  services := [service F]

def model := (assembly F).model

/-- The scheme is instantiated at the actual cardinality of the field.
There is no argument for a model, equality implementation, port or resolver. The statement is
the statement over the registry of the assembly's one model, whose registry of deployments is
the statement layer's readers, with admission: the scheme is admitted and the model covers the
goal. -/
def statement [Fintype F] (names : ModelRequest)
    (position : Fin (scheme (Fintype.card F)).goals.length) : Prop :=
  (assembly F).statement names (scheme (Fintype.card F)) position

end

end QuodSchemes.EqualRatio
