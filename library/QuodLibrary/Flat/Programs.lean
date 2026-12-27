module

public import QuodLibrary.Flat.Side

/-!
# The two programs of the flat hash are the theory's prover, at the labels that a use serves

One use of the flat hash among the uses of a deployment. The theory's prover at the types of code
(`Serves.prover`) commits to a payload by the hash of its bytes and keeps nothing, and presents
the payload itself as the evidence. Its commitment is the answer of the hash at the payload
written (`committed`), and its occurrence meets the condition of the use's side at every answers
of the hash (`prover_honest`), so it is the honest prover of the side (`honest`).

Where a prover runs the flat hash's two programs of the use (`QuodLibrary.Flat.committing`), at
fixed functions whose answers at the hash are the theory's, the two programs that the code gives are
that prover (`runs_honest`): the commit by the law of the code's commit, the present by the law of
the code's present.

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (digestIs)

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {functions : List FunctionDecl}

namespace Serves

variable (serves : Serves I use key profile width types functions) {runs : Use → CommittingCode}
  (ran : runs use = Flat.committing key profile width types functions use.kind)

/-- A digest of the unit as a commitment at a served label. -/
def comOf (label : Served uses use) (digest : Digest width) : ComOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.com_type label)).symm
    (serves.packs.say (cast (digestIs I width).symm digest))

/-- A payload as the evidence of the code at a served label. -/
def evidenceOf (label : Served uses use) (payload : PayloadOf I label.val) :
    EvidenceOf I (groundsOf uses) label.val :=
  cast (congrArg (El I.carrier) (serves.evidence_type label)).symm payload

/-- The commitment of a digest as a commitment is the digest. -/
theorem root_comOf (label : Served uses use) (digest : Digest width) :
    serves.root label (serves.comOf label digest) = digest :=
  (congrArg (cast (digestIs I width)) ((congrArg serves.packs.hear (cast_back _ _ _)).trans
    (serves.packs.hear_say _))).trans (cast_back _ _ digest)

/-- The presentation's evidence of a payload as evidence is the payload. -/
theorem evidence_evidenceOf (label : Served uses use) (payload : PayloadOf I label.val) :
    (serves.presented uses).evidence label (serves.evidenceOf label payload) = payload :=
  cast_back _ _ _

variable (uses) in
/-- **The theory's prover of the flat hash at the types of the code**: it commits a payload by the
hash of its bytes, keeps nothing, and presents the payload. -/
noncomputable def prover : ProverAt I (groundsOf uses) (fun label : Served uses use => label.val)
    (List UInt8 →ₒ Digest width) where
  Kept _ := Unit
  commit label payload :=
    (fun made => (serves.comOf label made.1, ())) <$>
      (Opening.Flat.prover (Position := fun label : Served uses use => QueryPosition I label.val)
        (Digest width) (serves.encoding uses)).commit label payload.val
  present label payload _ _ := pure (serves.evidenceOf label payload.val)

/-- At answers of the hash, the prover commits a payload by the answer at its bytes. -/
theorem committed (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    (label : Served uses use) (payload : SentOf I (groundsOf uses) label.val) :
    (simulateQ answers ((serves.prover uses).commit label payload)).run =
      (serves.comOf label (answers ((serves.encoding uses).put label payload.val)), ()) := by
  change (simulateQ answers ((fun made : Digest width × Unit => (serves.comOf label made.1, ())) <$>
    (liftM ((List UInt8 →ₒ Digest width).query ((serves.encoding uses).put label payload.val)) >>=
      fun digest => pure (digest, ())))).run = _
  simp only [simulateQ_map, simulateQ_bind, simulateQ_query, OracleQuery.cont_query, id_map,
    simulateQ_pure]
  rfl

/-- **The prover's occurrence meets the condition of the use's side**: at every answers of the
hash, the hash of its payload is its commitment, and the payload reads as the answer. -/
theorem prover_honest (counted : Key)
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id) (label : Served uses use)
    (payload : SentOf I (groundsOf uses) label.val) (place : QueryPosition I label.val) :
    (serves.side uses counted).valid answers
      (honestAt (serves.prover uses) answers label payload place) := by
  refine (serves.valid_iff counted answers label _ place _ _).mpr ?_
  change answers ((serves.encoding uses).put label ((serves.presented uses).evidence label
      (serves.evidenceOf label payload.val))) =
        serves.root label (simulateQ answers ((serves.prover uses).commit label payload)).run.1 ∧
      I.read label.val ((serves.presented uses).evidence label
        (serves.evidenceOf label payload.val)) place = I.read label.val payload.val place
  rw [serves.committed answers label payload, serves.evidence_evidenceOf, serves.root_comOf]
  exact ⟨rfl, rfl⟩

/-! ## The programs are the prover -/

include ran in
/-- What is kept at a served label is nothing. -/
theorem kept_type (label : Served uses use) : keptOf uses runs label.val = .tuple [] := by
  simp only [keptOf, label.property, ran]
  rfl

/-- What the prover keeps, in the type of the code: nothing. -/
def keptAs (label : Served uses use) (_served : (groundsOf uses).serves label.val = true)
    (_kept : (serves.prover uses).Kept label) : KeptOf I (keptOf uses runs) label.val :=
  cast (congrArg (El I.carrier) (kept_type ran label)).symm ()

variable (uses) in
/-- **The honest prover of the use's side**: the theory's prover of the flat hash, with nothing
kept. -/
noncomputable def honest (counted : Key) :
    (serves.side uses counted).Honest (keptOf uses runs) where
  prover := serves.prover uses
  keptAs := serves.keptAs ran
  honest := serves.prover_honest counted

/-- **The programs that the code gives run the prover at the labels that the use serves**: at any
values of the setups, keys of the kinds apart, and fixed functions at which the hash of bytes is
the theory's answer at them. -/
theorem runs_honest (counted : Key) (setups : SetupsOf I uses)
    (apart : (uses.map (·.kind.key)).Nodup) {setup : Val I.carrier}
    (inside : (use, setup) ∈ withSetups I setups)
    (holds : v.holds (code key profile width types functions use.kind).vocabulary = true)
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (same : Answers I key width fixed answers) :
    (serves.honest uses ran counted).Runs (programsOf I setups runs) fixed answers where
  commit label payload := by
    have unit := serves.setup_unit setups inside
    subst unit
    change _ = some ((simulateQ answers ((serves.prover uses).commit label payload)).run.1,
      serves.keptAs ran label payload.property
        (simulateQ answers ((serves.prover uses).commit label payload)).run.2)
    rw [serves.committed answers label payload]
    refine programsOf_commit_fixed setups runs apart inside payload label.facts.1.symm _ ?_
    have comIs := encode_cast (carrier := I.carrier) (serves.com_type label).symm
      (serves.packs.say (cast (digestIs I width).symm
        (answers ((serves.encoding uses).put label payload.val))))
    have keptIs := encode_cast (carrier := I.carrier) (kept_type ran label).symm ()
    obtain ⟨⟨kind, naturals, typesAt⟩, served⟩ := label
    obtain ⟨rfl, rfl, count⟩ := Served.facts ⟨_, served⟩
    rw [ran]
    refine (flatCommit_law I key profile width types functions use.kind serves.declared fixed
      (fun bytes => cast (digestIs I width).symm (answers bytes)) same holds serves.packs
      naturals count payload.val).trans (congrArg some ?_)
    exact (congrArg₂ (fun com kept => Val.tuple [com, kept]) comIs keptIs).symm
  present label payload kept index := by
    have unit := serves.setup_unit setups inside
    subst unit
    refine programsOf_present_fixed setups runs apart inside payload _ index label.facts.1.symm
      (serves.evidenceOf label payload.val) ?_
    rw [ran, flatPresent I key profile width types functions use.kind holds
      label.val.naturals label.facts.2.2, simulateQ_pure]
    exact congrArg some (encode_cast (serves.evidence_type label).symm payload.val).symm

end Serves

end QuodLibrary.Flat
