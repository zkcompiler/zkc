module

public import QuodLibrary.Flat.Law
public import QuodLibrary.HashTree.Served
public import Demonstrandum.Theory.Opening.HashOpenings

/-!
# The flat hash at the labels that a use serves

The labels that a use of the flat hash serves are labels of its kind
(`QuodLibrary.Commitment.Served`). The theory's flat hash over these labels (`hash`) commits to a
payload by the hash of its bytes in the format of the profile (`encoding`) and reads a payload as
the interpretation does. Its rules are presented at the types of code (`presented`): a commitment
is the digest that is said and the evidence is the payload, each moved along the equation of its
type, and a position and a reply are themselves.

What is asked of the use is `Serves`: its kind is declared, has no parameter of types, and has a
payload with a value; its code is the flat code; the two functions of a digest pack and unpack it;
and the formats read back. So at a served label the commitment is a digest as it is said, the
evidence is the payload and nothing is kept (`com_type`, `evidence_type`, `kept_type`), and there is
a payload (`payload_nonempty`). The theory's hash is
sound (`sound`): the format reads back what it writes, so two payloads with the same bytes are
one. The setup of the use is the empty tuple (`setup_unit`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (D Packs digestIs)

variable {v : Vocabulary} (I : Interpretation v)

/-- **What the flat hash at the code's types asks of a use**, at the key of its hash, a profile,
the bytes of a digest and the types and functions that its payload needs. -/
structure Serves (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) : Prop where
  /-- The kind is declared. -/
  declared : v.kind? use.kind.key = some use.kind
  /-- The kind has no parameter of types. -/
  plain : use.kind.statics.types = []
  /-- The payload of the kind has a value, as it is written. -/
  inhabited : use.kind.payload.inhabited (fun _ => false) = true
  /-- The code is the flat hash's. -/
  coded : use.code = code key profile width types functions use.kind
  /-- The functions of a digest that is said pack one and unpack it. -/
  packs : Packs I (names key) width
  /-- The formats of the primitive types read back what they write at the profile. -/
  readsBack : I.formats.readsBack profile

variable {I} {uses : List Use} {use : Use} {key : Key} {profile width : Nat}
  {types : List TypeDecl} {functions : List FunctionDecl}

namespace Serves

variable (serves : Serves I use key profile width types functions) (label : Served uses use)
include serves

/-- The kind of a served label is the use's. -/
theorem found : v.kind? label.val.kind = some use.kind := by
  rw [← label.facts.1]
  exact serves.declared

/-- A commitment at a served label is a digest as it is said. -/
theorem com_type : (groundsOf uses).com label.val = .primitive (names key).type := by
  simp only [groundsOf, label.property, serves.coded]
  rfl

/-- The payload at a served label is the kind's payload at the label's naturals. -/
theorem payload_type : label.val.payload v = use.kind.payload.eval label.val.naturals [] [] := by
  simp only [OracleLabel.payload, typeAt, serves.found label, OracleLabel.statics,
    Statics.ofTypes, label.facts.2.1, List.map_nil]

/-- The evidence at a served label is the payload. -/
theorem evidence_type : (groundsOf uses).evidence label.val = label.val.payload v := by
  rw [serves.payload_type label]
  simp only [groundsOf, label.property, serves.coded]
  rfl

/-- What is kept at a served label is nothing. -/
theorem kept_type : (groundsOf uses).kept label.val = .tuple [] := by
  simp only [groundsOf, label.property, serves.coded]
  rfl

omit label in
/-- The payload of the kind has a value at every list of naturals. -/
theorem valued (naturals : List Nat) : (use.kind.payload.eval naturals [] []).hasValue = true :=
  hasValue_eval (fun _ => false) naturals [] (fun _ has => Bool.noConfusion has) _ _
    serves.inhabited

omit label in
/-- The payload of the kind is data at every list of naturals. -/
theorem data (naturals : List Nat) : (use.kind.payload.eval naturals [] []).isData = true := by
  have kind := Vocabulary.isData_of_check I.checked serves.declared
  simp only [KindDecl.isData, Bool.and_eq_true] at kind
  refine isData_eval _ naturals [] (fun position has => ?_) _ _ kind.1.1
  simp [serves.plain] at has

/-- There is a payload at a served label. -/
theorem payload_nonempty : Nonempty (PayloadOf I label.val) := by
  refine nonempty_of_hasValue I _ ?_
  rw [serves.payload_type label]
  exact serves.valued _

variable (uses) in
/-- A payload as the bytes that the hash takes, written in its format at the profile; bytes that
read as no payload are read as some payload. -/
noncomputable def encoding :
    Opening.Encoding (fun label : Served uses use => PayloadOf I label.val) (List UInt8) where
  put label payload := writeValue I.formats profile (label.val.payload v) payload
  get label bytes :=
    ((readValue I.formats profile (label.val.payload v) bytes).map Prod.fst).getD
      (Classical.choice (serves.payload_nonempty label))
  roundtrip label payload := by
    have read := readValue_writeValue I.formats profile serves.readsBack (label.val.payload v)
      (by rw [serves.payload_type label]; exact serves.data _) payload []
    rw [List.append_nil] at read
    rw [read]
    rfl

open Classical in
omit label in
variable (uses) in
/-- The theory's flat hash over the served labels, at the payloads, the positions and the answers
of the code. Where no payload was hashed to a commitment, its extractor gives some payload. -/
noncomputable def hash : Opening.Hash (List UInt8) (Digest width)
    (fun label : Served uses use => PayloadOf I label.val) (fun label => QueryPosition I label.val)
    (fun label => AnswerOf I label.val) (fun label => PayloadOf I label.val) :=
  letI : ∀ label : Served uses use, Inhabited (PayloadOf I label.val) :=
    fun label => ⟨Classical.choice (serves.payload_nonempty label)⟩
  Opening.Flat.hash (Digest width) (serves.encoding uses) (fun label => I.read label.val)

open Classical in
omit label in
variable (uses) in
/-- The flat hash over the served labels is sound. -/
theorem sound : (serves.hash uses).Sound := by
  let _ : ∀ label : Served uses use, Inhabited (PayloadOf I label.val) :=
    fun label => ⟨Classical.choice (serves.payload_nonempty label)⟩
  exact Opening.Flat.sound (Digest width) (serves.encoding uses) (fun label => I.read label.val)

/-- A commitment at a served label, as a digest of the carrier. -/
def heard (com : ComOf I (groundsOf uses) label.val) : D I width :=
  serves.packs.hear (cast (congrArg (El I.carrier) (serves.com_type label)) com)

/-- A commitment at a served label, as a digest of the unit. -/
def root (com : ComOf I (groundsOf uses) label.val) : Digest width :=
  cast (digestIs I width) (serves.heard label com)

/-- A commitment at a served label is written as its digest is said. -/
theorem written_com (com : ComOf I (groundsOf uses) label.val) :
    encode I.carrier ((groundsOf uses).com label.val) com =
      serves.packs.written (serves.heard label com) :=
  (encode_cast (carrier := I.carrier) (serves.com_type label) com).symm.trans
    (serves.packs.written_hear _).symm

omit label in
variable (uses) in
/-- **The rules of the theory's flat hash at the types of code**, over the served labels: a
commitment is the digest, and the evidence is the payload. -/
noncomputable def presented :
    Presentation (L := Served uses use) (C := fun label => ComOf I (groundsOf uses) label.val)
      (E := fun label => EvidenceOf I (groundsOf uses) label.val)
      (serves.hash uses).rules (fun label => I.read label.val) where
  label := id
  com label com := serves.root label com
  position _ := id
  reply _ := id
  evidence label proof := cast (congrArg (El I.carrier) (serves.evidence_type label)) proof
  back _ := id
  apart := by
    rintro ⟨first, left⟩ ⟨second, right⟩ same
    obtain ⟨labels, values⟩ := Sigma.mk.inj_iff.mp same
    obtain rfl : first = second := labels
    exact congrArg _ ((cast_inj _).mp (serves.packs.hear_injective
      ((cast_inj _).mp (eq_of_heq values))))
  replies _ := fun _ _ same => same
  reads _ _ _ := rfl

omit label in
/-- The setup of the flat hash's code is the empty tuple. -/
theorem setup_unit (setups : SetupsOf I uses) {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups) : setup = .tuple [] :=
  Demonstrandum.Opening.setup_unit setups inside (by rw [serves.coded]; rfl)

end Serves

end QuodLibrary.Flat
