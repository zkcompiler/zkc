module

public import Quod.Datum.Binders
public import Quod.Datum.Check.Code
public import Quod.Datum.Least

/-!
# What a commitment gives as code, and the uses of a deployment

A commitment to a kind of oracle message gives three types and three programs, written over
the naturals of the kind, so that one text serves every size (`CommitmentCode`): the type of a
commitment, of the evidence of one occurrence and of what the prover keeps, and the programs
that check an occurrence, commit to a payload and present the evidence at an index. Each program
takes a setup value first, of a type that is closed data. `CommitmentCode.serves` says whether a
code is one for a kind in a vocabulary: the programs are checked code there and fill the slots
that the kind and the types fix (`checkSlot`, `commitSlot`, `presentSlot`).

A use of a deployment is a kind with the code that serves it (`Use`). A unit of the library that
implements kinds gives a function from a deployment's profile, the unit's arguments and the types
and functions that the kind mentions to the code at the kind (`CommitmentUnit`); a deployment
chooses a unit and its arguments for each kind (`Choice`), and `uses?` gives the uses, each checked
with `serves`. So the code of a commitment is the same in every vocabulary that declares the kind
alike.
-/

namespace Quod.Datum

@[expose] public section

/-- The naturals of a kind, passed on unchanged. -/
def KindDecl.sizes (kind : KindDecl) : List Size :=
  (List.range kind.statics.naturals).map Size.parameter

/-- A definition at a vocabulary with no family, interface, slot or package: its naturals, its
parameters, its result, what it asks and its body, at no instance. -/
def Resolved.closed (vocabulary : Vocabulary) (naturals : Nat) (parameters : List Ty)
    (result : Ty) (interface : Interface) (body : Body) : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := [],
        signature := ⟨naturals, parameters, result, interface⟩, body } 0 [] [] [] []

/-- **The code of a commitment to a kind.** The three types are written over the kind's naturals;
the three programs take them first. Before its other values each program takes one setup value: a
reference string that arrives with the claim, or the unit. It is no part of the kind and is one
for all messages, so its type is closed data.
* `check`: commitment, index, answer, evidence to whether this one occurrence holds;
* `commit`: payload to the commitment and what is kept;
* `present`: payload, what is kept, index to the evidence. -/
structure CommitmentCode where
  /-- The declarations that the three programs use. -/
  vocabulary : Vocabulary
  /-- The type of the setup value, closed data. -/
  setup : Ty
  /-- The type of a commitment. -/
  com : Ty
  /-- The type of the evidence of one occurrence. -/
  evidence : Ty
  /-- The type of what the prover keeps of a payload. -/
  kept : Ty
  /-- The check of one occurrence against a commitment. -/
  check : Resolved
  /-- The commitment to a payload, with what is kept. -/
  commit : Resolved
  /-- The evidence of a payload at an index. -/
  present : Resolved

/-- The slot that a check fills. -/
def CommitmentCode.checkSlot (code : CommitmentCode) (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, code.com, kind.index, kind.answer, code.evidence], .bool,
    code.check.signature.interface⟩

/-- The slot that a commit fills. -/
def CommitmentCode.commitSlot (code : CommitmentCode) (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, kind.payload], .tuple [code.com, code.kept],
    code.commit.signature.interface⟩

/-- The slot that a present fills. -/
def CommitmentCode.presentSlot (code : CommitmentCode) (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, kind.payload, code.kept, kind.index], code.evidence,
    code.present.signature.interface⟩

/-- Whether the code is one for the kind: the kind is the one that the vocabulary declares at its
key, its programs are checked code in the vocabulary and have the signatures that the kind and
the four types fix, the setup is closed data, and the kind has no type parameter (a slot has
naturals only). -/
def CommitmentCode.serves (code : CommitmentCode) (whole : Vocabulary) (kind : KindDecl) :
    Bool :=
  whole.kind? kind.key == some kind && kind.statics.types.isEmpty &&
    whole.holds code.vocabulary && whole.forms 0 [] 0 code.setup &&
    code.setup.isData (fun _ => false) &&
    [code.com, code.evidence, code.kept].all (whole.forms kind.statics.naturals [] 0) &&
    code.check.checked whole && code.commit.checked whole && code.present.checked whole &&
    code.check.signature.fills (code.checkSlot kind) &&
    code.commit.signature.fills (code.commitSlot kind) &&
    code.present.signature.fills (code.presentSlot kind)

/-- Where a code serves a kind in a vocabulary, every vocabulary that holds that one declares the
kind at its key. -/
theorem CommitmentCode.serves_declared {code : CommitmentCode} {whole larger : Vocabulary}
    {kind : KindDecl} (serves : code.serves whole kind = true) (holds : larger.holds whole = true) :
    larger.kind? kind.key = some kind := by
  unfold CommitmentCode.serves at serves
  simp only [Bool.and_eq_true, beq_iff_eq] at serves
  exact Vocabulary.kind?_of_holds holds (List.mem_of_find?_eq_some serves.1.1.1.1.1.1.1.1.1.1.1)

/-- A kind and the code of the commitment that serves it: a use of the deployment. -/
structure Use where
  /-- The kind used. -/
  kind : KindDecl
  /-- The code of the commitment to it. -/
  code : CommitmentCode

/-- The chunk of an occurrence: the answer, then its evidence, as one value. -/
def Use.occurrence (use : Use) : Ty := .tuple [use.kind.answer, use.code.evidence]

/-- What the prover holds of a handle: the payload and what the commitment keeps. -/
def Use.kept (use : Use) : Ty := .tuple [use.kind.payload, use.code.kept]

/-- **What a unit that implements a kind gives**: at the key of the use, the deployment's profile,
the use's arguments and the vocabulary that the kind's types need, the code of the commitment, or
none where the unit does not serve the kind (a length without a layout, a type parameter, a bad
number of arguments). The unit's declarations carry the key of the use (`Key.within`), so two
uses of one unit declare apart. -/
structure CommitmentUnit where
  /-- The name by which a deployment chooses the unit. -/
  name : Key
  /-- The code at a kind, or none where the unit does not serve it. -/
  code? : (use : Key) → (profile : Nat) → (arguments : List Nat) → (types : List TypeDecl) →
    (functions : List FunctionDecl) → KindDecl → Option CommitmentCode

/-- One line of the deployment: a kind, the unit that implements it, the unit's arguments. -/
structure Choice where
  /-- The key of the kind. -/
  kind : Key
  /-- The name of the unit. -/
  unit : Key
  /-- The unit's arguments. -/
  arguments : List Nat

/-- **The uses of a deployment**: for each kind of the vocabulary, in order, the code that the
deployment's choice gives under the kind's key, which is the key of its use; none where a kind
has no choice or its unit does not serve it. A unit is given the types and the functions that the
kind mentions, and no other of the vocabulary. The result is `serves`-checked, so no wrapper is
made of code that does not fit. -/
def uses? (units : List CommitmentUnit) (vocabulary : Vocabulary) (profile : Nat)
    (choices : List Choice) : Option (List Use) :=
  vocabulary.kinds.mapM fun kind => do
    let choice ← choices.find? (·.kind = kind.key)
    let unit ← units.find? (·.name = choice.unit)
    let needed := vocabulary.mentioned [.kind kind.key]
    let code ← unit.code? kind.key profile choice.arguments needed.types needed.functions kind
    if code.serves vocabulary kind then some ⟨kind, code⟩ else none

end

end Quod.Datum
