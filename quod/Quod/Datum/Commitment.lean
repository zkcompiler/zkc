module

public import Quod.Datum.Binders
public import Quod.Datum.Check.Code
public import Quod.Datum.Least

/-!
# What a commitment gives as code, and the uses of a deployment

A commitment to a kind of oracle message gives code in two parts, written over the naturals of the
kind, so that one text serves every size. A program of either part takes a setup value first, of a
type that is closed data.

**What a verifier has of it** (`CommitmentCode`): the type of a commitment, the type of the evidence
of one occurrence, and the program that checks an occurrence.

**What a prover runs of it** (`CommittingCode`): the type of what it keeps of a payload, and the
programs that commit to a payload and present the evidence at an index.

The two parts are apart, since a statement of soundness is about the first alone and rests on
nothing that only a prover runs. Each says whether it is one for a kind in a vocabulary
(`CommitmentCode.serves`, `CommittingCode.serves`): its programs are checked code there and fill the
slots that the kind and the types fix (`checkSlot`, `commitSlot`, `presentSlot`).

A use of a deployment is a kind with the code that serves it (`Use`). A prover has each use with
what it runs of the commitment (`CommittingUse`), and the uses that a verifier has of the same
deployment are those without it (`checkedUses`). A list of uses as a prover has them is the same as
the uses with a function of what it runs of each (`committingUses`, `runsOf`). A unit of the library
that implements kinds gives functions from a deployment's profile, the unit's arguments and the
types and functions that the kind mentions to the two parts at the kind (`CommitmentUnit`); a
deployment chooses a unit and its arguments for each kind (`Choice`). `uses?` gives the uses, and
`committingUses?` those of a prover, each part checked with `serves`. So the code of a commitment is
the same in every vocabulary that declares the kind alike.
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

/-- **What a verifier has of a commitment to a kind.** The two types are written over the kind's
naturals, and the program takes them first. Before its other values a program of a commitment takes
one setup value: a reference string that arrives with the claim, or the unit. It is no part of the
kind and is one for all messages, so its type is closed data.
* `check`: commitment, index, answer, evidence to whether this one occurrence holds. -/
structure CommitmentCode where
  /-- The declarations that the programs of the commitment use. -/
  vocabulary : Vocabulary
  /-- The type of the setup value, closed data. -/
  setup : Ty
  /-- The type of a commitment. -/
  com : Ty
  /-- The type of the evidence of one occurrence. -/
  evidence : Ty
  /-- The check of one occurrence against a commitment. -/
  check : Resolved

/-- **What a prover runs of a commitment to a kind**, beside what a verifier has of it. The type is
written over the kind's naturals, and each program takes them first, and then the setup value.
* `commit`: payload to the commitment and what is kept;
* `present`: payload, what is kept, index to the evidence. -/
structure CommittingCode where
  /-- The type of what the prover keeps of a payload. -/
  kept : Ty
  /-- The commitment to a payload, with what is kept. -/
  commit : Resolved
  /-- The evidence of a payload at an index. -/
  present : Resolved

/-- The slot that a check fills. -/
def CommitmentCode.checkSlot (code : CommitmentCode) (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, code.com, kind.index, kind.answer, code.evidence], .bool,
    code.check.signature.interface⟩

/-- The slot that a commit fills, beside the code that a verifier has. -/
def CommittingCode.commitSlot (committing : CommittingCode) (code : CommitmentCode)
    (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, kind.payload], .tuple [code.com, committing.kept],
    committing.commit.signature.interface⟩

/-- The slot that a present fills, beside the code that a verifier has. -/
def CommittingCode.presentSlot (committing : CommittingCode) (code : CommitmentCode)
    (kind : KindDecl) : Signature :=
  ⟨kind.statics.naturals, [code.setup, kind.payload, committing.kept, kind.index], code.evidence,
    committing.present.signature.interface⟩

/-- Whether the code is one for the kind: the kind is the one that the vocabulary declares at its
key, its check is checked code in the vocabulary and has the signature that the kind and the three
types fix, the setup is closed data, and the kind has no type parameter (a slot has naturals
only). -/
def CommitmentCode.serves (code : CommitmentCode) (whole : Vocabulary) (kind : KindDecl) :
    Bool :=
  whole.kind? kind.key == some kind && kind.statics.types.isEmpty &&
    whole.holds code.vocabulary && whole.forms 0 [] 0 code.setup &&
    code.setup.isData (fun _ => false) &&
    [code.com, code.evidence].all (whole.forms kind.statics.naturals [] 0) &&
    code.check.checked whole && code.check.signature.fills (code.checkSlot kind)

/-- Whether what a prover runs is of the commitment whose code a verifier has: its two programs are
checked code in the vocabulary and have the signatures that the kind and the types of the two parts
fix. -/
def CommittingCode.serves (committing : CommittingCode) (code : CommitmentCode)
    (whole : Vocabulary) (kind : KindDecl) : Bool :=
  whole.forms kind.statics.naturals [] 0 committing.kept &&
    committing.commit.checked whole && committing.present.checked whole &&
    committing.commit.signature.fills (committing.commitSlot code kind) &&
    committing.present.signature.fills (committing.presentSlot code kind)

/-- Where a code serves a kind in a vocabulary, every vocabulary that holds that one declares the
kind at its key. -/
theorem CommitmentCode.serves_declared {code : CommitmentCode} {whole larger : Vocabulary}
    {kind : KindDecl} (serves : code.serves whole kind = true) (holds : larger.holds whole = true) :
    larger.kind? kind.key = some kind := by
  unfold CommitmentCode.serves at serves
  simp only [Bool.and_eq_true, beq_iff_eq] at serves
  exact Vocabulary.kind?_of_holds holds (List.mem_of_find?_eq_some serves.1.1.1.1.1.1.1)

/-- A kind and the code of the commitment that serves it: a use of the deployment. -/
structure Use where
  /-- The kind used. -/
  kind : KindDecl
  /-- The code of the commitment to it. -/
  code : CommitmentCode

/-- **A use of the deployment as a prover has it**: with what the prover runs of the commitment. -/
structure CommittingUse extends Use where
  /-- What the prover runs of the commitment. -/
  committing : CommittingCode

/-- The uses of a deployment as a verifier has them, of those that a prover has. -/
def checkedUses (uses : List CommittingUse) : List Use := uses.map (·.toUse)

/-- Uses as a prover has them, given what it runs of the commitment of each. -/
def committingUses (runs : Use → CommittingCode) (uses : List Use) : List CommittingUse :=
  uses.map fun use => ⟨use, runs use⟩

/-- The uses that a verifier has are those that a prover is given what it runs of. -/
@[simp] theorem checkedUses_committingUses (runs : Use → CommittingCode) (uses : List Use) :
    checkedUses (committingUses runs uses) = uses := by
  simp [checkedUses, committingUses, Function.comp_def]

/-- What a prover runs of a use, by a list of uses as a prover has them: that of the first one whose
kind has the key of the use's. Of another kind the list says nothing, and the check stands in the
place of both programs. -/
def runsOf (uses : List CommittingUse) (use : Use) : CommittingCode :=
  match uses.find? (·.kind.key = use.kind.key) with
  | some found => found.committing
  | none => ⟨Core.unit, use.code.check, use.code.check⟩

/-- In a list whose keys are apart, an item is the first one with its key. -/
private theorem find?_of_apart {α κ : Type} [DecidableEq κ] {key : α → κ} :
    {items : List α} → (items.map key).Nodup → ∀ item ∈ items,
      items.find? (key · = key item) = some item
  | [], _ => fun _ none => nomatch none
  | first :: rest, apart => by
    obtain ⟨other, later⟩ := List.nodup_cons.mp apart
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact List.find?_cons_of_pos (decide_eq_true rfl)
    · have differ : key first ≠ key item := fun same => other (same ▸ List.mem_map_of_mem member)
      rw [List.find?_cons_of_neg (by simpa using differ)]
      exact find?_of_apart later item member

/-- **Uses as a prover has them are uses with a function of what it runs of each**, where the keys
of the kinds are apart, as they are in a deployment. -/
theorem committingUses_runsOf {uses : List CommittingUse}
    (apart : (uses.map (·.kind.key)).Nodup) :
    committingUses (runsOf uses) (checkedUses uses) = uses := by
  rw [committingUses, checkedUses, List.map_map]
  refine (List.map_congr_left fun use member => ?_).trans (List.map_id uses)
  change (⟨use.toUse, runsOf uses use.toUse⟩ : CommittingUse) = use
  rw [runsOf, find?_of_apart (key := fun use : CommittingUse => use.kind.key) apart use member]

/-- The chunk of an occurrence: the answer, then its evidence, as one value. -/
def Use.occurrence (use : Use) : Ty := .tuple [use.kind.answer, use.code.evidence]

/-- What the prover holds of a handle: the payload and what it keeps of it. -/
def CommittingUse.kept (use : CommittingUse) : Ty :=
  .tuple [use.kind.payload, use.committing.kept]

/-- **What a unit that implements a kind gives**: at the key of the use, the deployment's profile,
the use's arguments and the vocabulary that the kind's types need, the code of the commitment, or
none where the unit does not serve the kind (a length without a layout, a type parameter, a bad
number of arguments), and at the same what a prover runs of it. The unit's declarations carry the
key of the use (`Key.within`), so two uses of one unit declare apart. -/
structure CommitmentUnit where
  /-- The name by which a deployment chooses the unit. -/
  name : Key
  /-- The code at a kind, or none where the unit does not serve it. -/
  code? : (use : Key) → (profile : Nat) → (arguments : List Nat) → (types : List TypeDecl) →
    (functions : List FunctionDecl) → KindDecl → Option CommitmentCode
  /-- What a prover runs at a kind, or none where the unit does not serve it. -/
  committing? : (use : Key) → (profile : Nat) → (arguments : List Nat) → (types : List TypeDecl) →
    (functions : List FunctionDecl) → KindDecl → Option CommittingCode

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

/-- **The uses of a deployment as a prover has them**: each of the uses that a verifier has, with
what the same choice gives a prover; none where one gives nothing that fits. -/
def committingUses? (units : List CommitmentUnit) (vocabulary : Vocabulary) (profile : Nat)
    (choices : List Choice) (uses : List Use) : Option (List CommittingUse) :=
  uses.mapM fun use => do
    let choice ← choices.find? (·.kind = use.kind.key)
    let unit ← units.find? (·.name = choice.unit)
    let needed := vocabulary.mentioned [.kind use.kind.key]
    let committing ← unit.committing? use.kind.key profile choice.arguments needed.types
      needed.functions use.kind
    if committing.serves use.code vocabulary use.kind then some ⟨use, committing⟩ else none

end

end Quod.Datum
