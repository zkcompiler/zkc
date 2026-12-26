module

public import QuodSchemes.EqualRatio.Datum
public import QuodLibrary.Arithmetic.Spec
public import QuodLibrary.Hash.Spec
public import Demonstrandum.Statement.Registry
public import Demonstrandum.Statement.Scheme
public import Mathlib.Data.Fintype.Card

/-!
# What the equal-ratio goals assert

The protocol, its checks and the relation are those of the text `equal_ratio.quod`, whose data is in
`QuodSchemes.EqualRatio.Datum`. The scheme is the protocol deployed directly, where the proof is the
transcript, with the relation and two goals. Its verifier and its prover are generated.

The goals are stated here and not in the text. The bound of soundness has the number of elements of
the field, and a text has no name for it. No deployment is chosen in the text either: the scheme
runs over the transcript itself.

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

/-- The vocabulary of the scheme: what the units that the text uses declare. -/
abbrev vocabulary : Vocabulary := equal_ratio.vocabulary

/-- The class charged for challenge queries in the soundness bound. -/
def oracle : Key := key% "oracle"

/-- The goal of soundness, with an error over a number: one more than the challenges asked,
over the number. -/
def goal (size : Nat) : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count oracle) (.ratio (.literal 1) (.literal 1)))
    (.ratio (.literal 1) (.literal size))

/-- The goal of completeness, with the error zero: the honest prover's proof of a related
claim is always accepted. -/
def complete : Goal Resolved where
  property := Property.completeness
  construction := none
  reductions := []
  error := .ratio (.literal 0) (.literal 1)

/-- The scheme, with its two goals: the protocol of the text, deployed directly, and its
relation. -/
def scheme (size : Nat) : CheckedScheme :=
  ⟨[Proving.linked], SameRatio.linked, .direct, [], [goal size, complete]⟩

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
      simp [equal_ratio.vocabulary, Vocabulary.coinType,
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
