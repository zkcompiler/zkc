module

import QuodSchemes.EqualRatio.Code
import QuodSchemes.EqualRatio.Installation
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.HandleValues
import Demonstrandum.Semantics.Signature
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.Goal.Knowledge
import Demonstrandum.Bridge.World.Total
import DemonstrandumTests.Support.Generic

/-!
The generated verifier with its slot filled, the generated prover, the possible games and the
correspondence of their arguments, and what the coverage of the goals fixes of the runs of the
generated programs.
-/

namespace QuodSchemesTests.EqualRatio.Entries

open Demonstrandum Quod.Datum QuodSchemes.EqualRatio
open DemonstrandumTests.Generic (genericParts_straightLine extractor_straightLine)

-- The code of the scheme is checked code.
example : [linkedVerify, linkedProve, SameRatio.linked].all (·.checked vocabulary) = true := by
  decide +kernel

variable (I : Interpretation vocabulary)

-- The verifier of the scheme, with its check filled in, at every proof that reads at the
-- proof's type: no fault, and no operation beside the challenge.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedVerify.signature.parameters) values) :
    Safe I (keyed I linkedVerify.signature.interface.keys)
      (Reads I (linkedVerify.signature.result.eval [] [] []))
      (meaning I linkedVerify [] values) :=
  meaning_safe I false linkedVerify (by decide +kernel) [] values (by decide +kernel) typed

-- The prover of the scheme.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] linkedProve.signature.parameters) values) :
    Safe I (keyed I linkedProve.signature.interface.keys)
      (Reads I (linkedProve.signature.result.eval [] [] []))
      (meaning I linkedProve [] values) :=
  meaning_safe I false linkedProve (by decide +kernel) [] values (by decide +kernel) typed

-- What a player of the game gives is of that type.
example (F : Type) [Field F] [DecidableEq F] :
    ElAll (interpretation F).carrier [.bytes, claimG, transcriptG] =
    (ByteArray × (F × F × F × F × Unit) × (((F × F × Unit) × F × Unit) × Unit) × Unit) := rfl

variable (m : Model vocabulary) (size : Nat)

-- The theory has a template for soundness, completeness, knowledge and unforgeability, and none
-- for a property whose game is not built: a goal that names one claims what is false.
example : property (vocabulary := vocabulary) Property.soundness = some soundness := by
  simp [property, Property.soundness, Property.completeness]

example : property (vocabulary := vocabulary) Property.completeness = some completeness := by
  simp [property]

example : property (vocabulary := vocabulary) Property.knowledge = some knowledge := by
  simp [property, Property.soundness, Property.completeness, Property.knowledge]

example : property (vocabulary := vocabulary) Property.zeroKnowledge = none := by
  simp [property, Property.soundness, Property.completeness, Property.knowledge,
    Property.zeroKnowledge, Property.unforgeability]

-- The relation takes what the games ask for, as the generated programs do (`verify_takes`,
-- `prove_takes`).
example : parametersAt SameRatio.linked [] = [claimG, fieldG] := rfl

-- So both games exist at the scheme, at any model of the vocabulary: the templates read the
-- generated verifier and prover and the scheme's one relation.
example (budget : Budget) :
    soundness.play .transcript m (scheme size) none budget =
      some (m.sound linkedVerify SameRatio.linked [] claimG transcriptG fieldG) :=
  soundness_of_generated m (scheme size) (verifier_generated size) rfl (inputs size) budget

example (budget : Budget) : completeness.play .transcript m (scheme size) none budget =
    some (m.complete linkedVerify linkedProve SameRatio.linked [] claimG transcriptG fieldG) :=
  completeness_of_generated m (scheme size) (verifier_generated size) (prover_generated size) rfl
    rfl (proverInputs size) budget

/-- A deployment of the tests which makes the relation the verifier, and this takes no tag. -/
def untagged : Deployment :=
  { Deployment.transcript with verifier := fun _ _ => some SameRatio.linked }

-- A verifier that takes no tag has no calling convention of the games, so no game of
-- soundness.
example (budget : Budget) : soundness.play untagged m (scheme 0) none budget = none :=
  soundness_of_refused m (scheme 0) (by decide +kernel) none budget

-- Exercise the two runners on arbitrary submissions and initial states
-- using only the admission checks, before either security proof.
open OracleComp

variable (F : Type) [Field F] [DecidableEq F] [SampleableType F] [Fintype F]

omit [Field F] [DecidableEq F] [SampleableType F] in
/-- The verifier of the scheme is the generated one at a covered goal. -/
theorem verify_of_covered {verify : Resolved}
    (generated : (scheme (Fintype.card F)).verifier vocabulary .transcript = some verify) :
    verify = linkedVerify :=
  Option.some.inj (generated.symm.trans (verifier_generated _))

omit [SampleableType F] [Fintype F] in
/-- What a player of the game gives reads at the types of the verifier. -/
theorem verify_reads (submission : ElAll (interpretation F).carrier [.bytes, claimG, transcriptG]) :
    ReadsAll (interpretation F) (parametersAt linkedVerify [])
      (encodeAll (interpretation F).carrier [.bytes, claimG, transcriptG] submission) := by
  rw [verify_takes]
  exact readsAll_encodeAll _ _ _

omit [SampleableType F] [Fintype F] in
/-- What an honest prover is given reads at the types of the prover. -/
theorem prove_reads (given : ElAll (interpretation F).carrier [.bytes, claimG, fieldG]) :
    ReadsAll (interpretation F) (parametersAt linkedProve [])
      (encodeAll (interpretation F).carrier [.bytes, claimG, fieldG] given) := by
  rw [prove_takes]
  exact readsAll_encodeAll _ _ _

/-- What the coverage of the goal of completeness gives of its game: the pieces, and that the model
runs their code. -/
theorem completeness_prepares : ∃ (construction : Option (Constructed Resolved))
    (pieces : (completeness (vocabulary := vocabulary)).Pieces),
    completeness.prepare .transcript (scheme (Fintype.card F)) construction = some pieces ∧
      (completeness.code pieces).all
        (fun code => (model F).runsCode code.statement code.naturals code.code) = true := by
  obtain ⟨template, pieces, found, prepared, running, -⟩ :=
    (model F).covers_iff.mp (covered F ⟨1, Nat.one_lt_two⟩)
  obtain rfl : template = completeness := (Option.some.inj found).symm
  exact ⟨_, pieces, prepared, running⟩

example (submission : ElAll (interpretation F).carrier [.bytes, claimG, transcriptG])
    (initial final : (model F).world.State) :
    (.error .fault, final) ∉ support (((model F).runs linkedVerify []
      (encodeAll (interpretation F).carrier _ submission)).run initial) := by
  obtain ⟨_, _, found, prepared, running, -⟩ :=
    (model F).covers_iff.mp (covered F ⟨0, Nat.zero_lt_two⟩)
  obtain ⟨verify, generated, safe⟩ := (model F).verifier_safe_of_prepared found prepared running
  obtain rfl := verify_of_covered F generated
  exact safe (by decide +kernel) _ (verify_reads F submission)
    (anyHoldsHandle_encodeAll _ _ rfl submission) initial final

example (tag : ByteArray) (claim : El (interpretation F).carrier claimG) (witness : F)
    (initial next : (model F).world.State) (made : Val (interpretation F).carrier)
    (hit : (.ok made, next) ∈ support (((model F).runs linkedProve []
      (encodeAll (interpretation F).carrier [.bytes, claimG, fieldG]
        (tag, claim, witness, ()))).run initial)) :
    Reads (interpretation F) transcriptG made ∧
      ∀ final, (.error .fault, final) ∉ support (((model F).runs linkedVerify []
        [.bytes tag, encode (interpretation F).carrier claimG claim, made]).run next) := by
  obtain ⟨_, _, prepared, running⟩ := completeness_prepares F
  obtain ⟨prove, proving, honest⟩ := (model F).honest_safe_of_prepared prepared running
  obtain rfl : prove = linkedProve := Option.some.inj (proving.symm.trans (prover_generated _))
  have read : Reads (interpretation F) transcriptG made := by
    rw [← prove_gives]
    exact honest (by decide +kernel) _ (prove_reads F (tag, claim, witness, ()))
      (anyHoldsHandle_encodeAll _ _ rfl _) initial next _ hit
  refine ⟨read, fun final => ?_⟩
  obtain ⟨proof, decoded⟩ := Option.isSome_iff_exists.mp read
  rw [← Provenance.reencode _ _ _ decoded]
  obtain ⟨_, _, found, prepared, running, -⟩ :=
    (model F).covers_iff.mp (covered F ⟨0, Nat.zero_lt_two⟩)
  obtain ⟨verify, generated, safe⟩ := (model F).verifier_safe_of_prepared found prepared running
  obtain rfl := verify_of_covered F generated
  exact safe (by decide +kernel)
    (encodeAll _ [.bytes, claimG, transcriptG] (tag, claim, proof, ()))
    (verify_reads F (tag, claim, proof, ())) (anyHoldsHandle_encodeAll _ _ rfl _) next final

include F in
-- That the prover is checked code is part of the coverage of the goal of completeness.
example : linkedProve.checked vocabulary = true := by
  obtain ⟨_, _, prepared, running⟩ := completeness_prepares F
  exact (model F).prover_checked_of_prepared prepared running (prover_generated _)

-- The model runs the generated prover, which reads the world's table rightly, so at a tag, a
-- claim and a witness its typed run at the proof type is its run.
example (tag : ByteArray) (claim : El (interpretation F).carrier claimG) (witness : F) :
    Except.map (encode (interpretation F).carrier transcriptG) <$>
        (model F).runsAt linkedProve []
          (encodeAll (interpretation F).carrier [.bytes, claimG, fieldG] (tag, claim, witness, ()))
          transcriptG =
      (model F).runs linkedProve []
        (encodeAll (interpretation F).carrier [.bytes, claimG, fieldG]
          (tag, claim, witness, ())) := by
  rw [← prove_gives]
  exact (model F).runsAt_of_runsCode (prove_runs F) (by decide +kernel) _
    (prove_reads F (tag, claim, witness, ())) (anyHoldsHandle_encodeAll _ _ rfl _)

/-! ## Totality -/

/-- The check of totality admits the generated verifier: no exit `stop`, no guarded function and
no natural that may have no strict value, in it or in the check of a proof that it calls. -/
theorem verify_stopFree : linkedVerify.stopFree = true := by decide +kernel

/-- So the generated verifier ends every run with a verdict, and the game of soundness and the
game in which the verifier does not reject a false claim are won alike. -/
example : (model F).total linkedVerify [] claimG transcriptG :=
  (model F).total_of_stopFree linkedVerify [] claimG transcriptG (by decide +kernel)
    (by decide +kernel) verify_stopFree (by decide +kernel) verify_takes rfl
    (Bool.and_eq_true_iff.mp (verify_runs F)).2

/-! ## Knowledge -/

open QuodLibrary.Arithmetic (field)
open QuodLibrary.Hash (claimTy commitTy)

-- The port of an extractor at the scheme's calling convention: given the tag, the claim and the
-- transcript, it gives a field element.
example : (scheme 0).inputs vocabulary .transcript = some ⟨claimG, transcriptG, fieldG⟩ :=
  inputs 0

/-- A straight-line extractor whose code part is the relation: the generic part of the registry
around code that is not of the port of an extractor. -/
def relationExtractor : Constructed Resolved :=
  ⟨GenericPart.straightLineKey, SameRatio.linked, .natural (.literal 0), .natural (.literal 1)⟩

/-- The relation takes a claim and a witness, not a tag, a claim and a transcript, and gives a
Boolean, not a field element: it does not take the port, so the template of knowledge gives no
game at it. -/
theorem relation_unported :
    (extractorPort claimG transcriptG fieldG).takes vocabulary [] SameRatio.linked = false := by
  decide +kernel

example (size : Nat) (budget : Budget) :
    knowledge.play .transcript (model F) (scheme size) (some relationExtractor) budget =
      none := by
  simp [Template.play, knowledge, CheckedScheme.convention, inputs, verifier_generated,
    relationExtractor, genericParts_straightLine, show (scheme size).setupStage = none from rfl,
    show (scheme size).naturals = [] from rfl, relation_unported]

/-- A proof: the commitment and the response. -/
def proofTy : Ty := .tuple [commitTy, field]

/-- Code of the port of an extractor at the scheme: it takes the proof out of the transcript and
gives its response. -/
def responseCode : Resolved :=
  .mk { vocabulary, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, [.bytes, claimTy, .tuple [proofTy]], field, ⟨[], []⟩⟩
        body := .mk [.compute proofTy (.project 0 0), .compute field (.project 0 1)] 0 }
    0 [] [] [] []

/-- A straight-line extractor of the port: the generic part of the registry around the code
that gives the response. -/
def responseExtractor : Constructed Resolved :=
  ⟨GenericPart.straightLineKey, responseCode, .natural (.literal 0), .natural (.literal 1)⟩

theorem response_ported :
    (extractorPort claimG transcriptG fieldG).takes vocabulary [] responseCode = true := by
  decide +kernel

-- The template of straight-line knowledge gives a game at the scheme at that extractor: the game
-- of knowledge at the witness type of the calling convention, at the extractor that calls the
-- code part once and reads what it gives at that type.
example (size : Nat) (budget : Budget) :
    knowledge.play .transcript (model F) (scheme size) (some responseExtractor) budget =
      some ((model F).knows linkedVerify SameRatio.linked [] claimG transcriptG fieldG fun _ =>
        (model F).readExtractor claimG transcriptG fieldG fun values =>
          (model F).call responseCode [] (model F).universalFace.oracles values) := by
  rw [knowledge_of_generated (model F) (scheme size) (verifier_generated size) rfl (inputs size)
    (algorithm := responseExtractor) genericParts_straightLine rfl response_ported budget,
    extractor_straightLine (model F)]
  rfl

-- Called on a tag, a claim and a transcript, the code gives the response.
example (tag : ByteArray) (g h u v a b z : F) :
    (model F).call responseCode [] (model F).universalFace.oracles
        [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      pure (some (ofField F z)) :=
  rfl

example (size : Nat) (budget : Budget) :
    knowledge.play .transcript (model F) (scheme size) none budget = none := by
  simp [Template.play, knowledge]

end QuodSchemesTests.EqualRatio.Entries
