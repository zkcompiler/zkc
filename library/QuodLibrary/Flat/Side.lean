module

public import QuodLibrary.Flat.Served
public import QuodLibrary.Commitment.Together
public import Demonstrandum.Semantics.UseKey

/-!
# The side of the flat hash at the labels that its use serves

One use of the flat hash among the uses of a deployment. **The side of the use** (`Serves.side`)
is the theory's flat hash at the types of the code, at the labels that the use serves, over the
primitive of the hash: its rules, the condition that the theory's check passes, a tariff of one
query, and the bound of the hash's loss at one query an opening.

**An occurrence meets the condition exactly where the hash of the payload in evidence, written, is
the commitment and the payload reads as the answer** (`Serves.valid_iff`), and **the test that the
code gives decides it** (`Serves.tests`), at fixed functions whose answers at the hash are the
theory's (`Answers`).

The side asks nothing of the other uses, and the test's law asks of them that the keys of the
kinds of all the uses are apart. A deployment puts the side among the sides of its labels
(`QuodLibrary.Commitment.Side.cons`, `QuodLibrary.Commitment.Side.along`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.HashTree (Digest digestType D digestIs)

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {functions : List FunctionDecl}

/-- **Fixed functions whose answers at the hash are the theory's**: the hash of the use, asked at
bytes, gives the answer of the theory's hash at them, written. -/
def Answers (I : Interpretation v) (key : Key) (width : Nat)
    (fixed : (operation : Operation I) → Option (El I.carrier operation.reply))
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id) : Prop :=
  ∀ bytes : ByteArray, simulateQ (fixedAll I fixed)
    (askAt I (payloadHash key width).key [.bytes bytes]) =
      some (encode I.carrier (digestType width)
        (cast (digestIs I width).symm (answers bytes.data.toList)))

namespace Serves

variable (serves : Serves I use key profile width types functions)

variable (uses) in
/-- **The side of the use**: the theory's flat hash at the types of the code, at the labels that
the use serves, with the loss of the hash at the class of a key. -/
noncomputable def side (counted : Key) :
    Side I (groundsOf uses) (fun label : Served uses use => label.val)
      (List UInt8 →ₒ Digest width) (List UInt8 →ₒ Digest width).randomOracle
      (Hashed.classes (List UInt8) counted) where
  rules := (serves.presented uses).rules
  reads := rfl
  valid answers occurrence :=
    (simulateQ answers ((serves.hash uses).test
      ((serves.presented uses).item occurrence)).run).run = some ⟨⟩
  separate answers :=
    (serves.presented uses).separate answers _ ((serves.hash uses).separate answers)
  tariff := (serves.hash uses).tariff
  loss count work := Hash.loss (Digest width) counted 1 count work
  bounded := fun count work =>
    (serves.presented uses).game (serves.hash uses).tariff count work _ ∅ _ _
      ((serves.hash uses).bounded (serves.sound uses) counted count work)

variable (uses) in
/-- The rules of the use's side extract a payload at every label that the use serves. -/
theorem side_extracts (counted : Key) : (serves.side uses counted).Extracts :=
  Presentation.rules_extracts (serves.presented uses) fun _ => ⟨_, rfl⟩

/-- The tariff of a served label is one query of the hash. -/
theorem tariff_served (counted : Key) (label : Served uses use) :
    (serves.side uses counted).tariff label = 1 := rfl

/-- An occurrence at a served label meets its condition exactly where the hash of the payload in
evidence, written, is the commitment and the payload reads as the answer at the position. -/
theorem valid_iff (counted : Key) (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    (label : Served uses use) (com : ComOf I (groundsOf uses) label.val)
    (place : QueryPosition I label.val) (answer : AnswerOf I label.val)
    (proof : EvidenceOf I (groundsOf uses) label.val) :
    (serves.side uses counted).valid answers ⟨label, com, place, answer, proof⟩ ↔
      answers ((serves.encoding uses).put label ((serves.presented uses).evidence label proof)) =
          serves.root label com ∧
        I.read label.val ((serves.presented uses).evidence label proof) place = answer := by
  classical
  change (simulateQ answers (OptionT.run (do
    let digest ← OptionT.lift (liftM ((List UInt8 →ₒ Digest width).query
      ((serves.encoding uses).put label ((serves.presented uses).evidence label proof))))
    if digest = serves.root label com ∧
        I.read label.val ((serves.presented uses).evidence label proof) place = answer
      then pure ⟨⟩ else failure : OptionT (OracleComp _) PUnit))).run = some ⟨⟩ ↔ _
  simp only [OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind,
    Option.elim_some, simulateQ_bind, Id.run_bind]
  have asked : (simulateQ answers (liftM ((List UInt8 →ₒ Digest width).query
      ((serves.encoding uses).put label ((serves.presented uses).evidence label proof))))).run =
      answers ((serves.encoding uses).put label ((serves.presented uses).evidence label proof)) :=
    by simp only [simulateQ_query, OracleQuery.cont_query, id_map]; rfl
  rw [asked]
  split
  · rename_i holds
    exact iff_of_true rfl holds
  · rename_i fails
    exact iff_of_false (by simp) fails

/-- **The test that the code gives decides the condition of an occurrence at a served label**, at
fixed functions at which the hash of bytes is the theory's answer at them. -/
theorem tests (counted : Key) (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (holds : v.holds (code key profile width types functions use.kind).vocabulary = true)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    (same : Answers I key width fixed answers) :
    TestsAt (lab := fun label : Served uses use => label.val) (testOf I setups) fixed
      ((serves.side uses counted).valid answers) := by
  classical
  rintro label ⟨com, place, answer, proof⟩
  refine ⟨decide ((serves.side uses counted).valid answers ⟨label, com, place, answer, proof⟩),
    ?_, decide_eq_true_iff⟩
  have means := serves.valid_iff counted answers label com place answer proof
  have unit := serves.setup_unit setups inside
  subst unit
  obtain ⟨⟨kind, naturals, typesAt⟩, served⟩ := label
  obtain ⟨rfl, rfl, count⟩ := Served.facts ⟨_, served⟩
  let label : Served uses use := ⟨⟨use.kind.key, naturals, []⟩, served⟩
  have found : entryAt? I setups ⟨use.kind.key, naturals, []⟩ = some (use, .tuple []) :=
    entryAt?_eq setups apart inside (label := ⟨use.kind.key, naturals, []⟩) rfl
  simp only [testOf, found]
  have comAt := encode_cast (carrier := I.carrier) (serves.com_type label) com
  have proofAt := encode_cast (carrier := I.carrier) (serves.evidence_type label) proof
  rw [← comAt, ← proofAt, serves.coded, ← settling_quieted]
  refine settling_of_fixed (fixed := quieted fixed)
    (fun operation is => by unfold quieted; exact ite_eq_left is) _ _ ?_
  have moved : ∀ digest : Digest width, digest = serves.root label com ↔
      cast (digestIs I width).symm digest =
        cast (congrArg (El I.carrier) (serves.com_type label)) com := fun digest =>
    ⟨fun equal => equal ▸ cast_back (digestIs I width).symm (digestIs I width) _,
      fun equal => (cast_back (digestIs I width) (digestIs I width).symm digest).symm.trans
        (congrArg (cast (digestIs I width)) equal)⟩
  have law := flatCheck_law I key profile width types functions use.kind serves.declared
    (quieted fixed) (digestType width) rfl
    (fun bytes => cast (digestIs I width).symm (answers bytes))
    (fun bytes => (ask_quieted fixed _ _ (Core.isInteraction_within key _)).trans (same bytes))
    holds naturals (cast (congrArg (El I.carrier) (serves.com_type label)) com) place answer
    ((serves.presented uses).evidence label proof)
    ((serves.side uses counted).valid answers ⟨label, com, place, answer, proof⟩)
    (means.trans (and_congr_left' (moved _)))
  rw [simulateQ_bind]
  erw [law]
  rfl

end Serves

end QuodLibrary.Flat
