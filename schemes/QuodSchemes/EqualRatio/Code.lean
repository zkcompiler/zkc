module

public import QuodSchemes.EqualRatio.Generated
public import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Signature
import Demonstrandum.Bridge.Program.Restrict

/-!
# Code equations at typed inputs

The generated verifier and the relation have these equations for arbitrary formats. The
verifier calls the decision on the claim and the transcript; the decision takes the proof out
of the transcript and calls the check of a proof, which asks the challenge. Every field value
enters the challenge directly. No byte encoding or decoding appears in the corresponding
processes.
-/

namespace QuodSchemes.EqualRatio

open Demonstrandum Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier times plus)
open QuodLibrary.Hash (challenge)

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F]

def fieldG : GroundTy := .primitive key% "field"
def claimG : GroundTy := .tuple [fieldG, fieldG, fieldG, fieldG]
def commitG : GroundTy := .tuple [fieldG, fieldG]
def proofG : GroundTy := .tuple [commitG, fieldG]
def transcriptG : GroundTy := .tuple [proofG]

/-- The verifier takes a tag, a claim and a transcript. -/
theorem verify_takes : parametersAt linkedVerify [] = [.bytes, claimG, transcriptG] := by
  decide +kernel

/-- The prover takes a tag, a claim and the witness, a field element. -/
theorem prove_takes : parametersAt linkedProve [] = [.bytes, claimG, fieldG] := by
  decide +kernel

/-- The prover gives a transcript. -/
theorem prove_gives : linkedProve.signature.result.eval [] [] [] = transcriptG := by
  decide +kernel

/-- A field element as a value. -/
def ofField (value : F) : Val (carrier F) := .primitive key% "field" value

/-- A claim as a value. -/
def ofClaim (g h u v : F) : Val (carrier F) :=
  .tuple [ofField F g, ofField F h, ofField F u, ofField F v]

/-- A proof as a value. -/
def ofProof (a b z : F) : Val (carrier F) :=
  .tuple [.tuple [ofField F a, ofField F b], ofField F z]

/-- A transcript as a value: the proof. -/
def ofTranscript (a b z : F) : Val (carrier F) := .tuple [ofProof F a b z]

/-- Whether a transcript passes the check. -/
def passes (g h u v a b c z : F) : Bool :=
  decide (times F z g = plus F a (times F c u)) && decide (times F z h = plus F b (times F c v))

/-- Whether a witness is in the relation with a claim. -/
def relatedBy (g h u v x : F) : Bool :=
  decide (u = times F x g) && decide (v = times F x h)

namespace WithFormats

variable (formats : Formats (carrier F))

def view : Interpretation vocabulary := { interpretation F with formats := formats }

/-- The coin asked at a claim and a commitment. -/
def asks (g h u v a b : F) : Operation (view F formats) :=
  ⟨challenge, [], [], rfl, ((g, h, u, v, ()), (a, b, ()), ())⟩

theorem meaning_check (g h u v a b c z : F) :
    meaning (view F formats) check.linked []
        [ofClaim F g h u v, .tuple [ofField F a, ofField F b], ofField F c, ofField F z] =
      pure (.bool (passes F g h u v a b c z)) := rfl

/-- The relation computes: it is a value with no operation. -/
theorem meaning_relation (g h u v x : F) :
    meaning (view F formats) SameRatio.linked [] [ofClaim F g h u v, ofField F x] =
      pure (.bool (relatedBy F g h u v x)) := rfl

/-- The verifier, written by hand: it asks the coin and accepts where the check passes. -/
def verifier (g h u v a b z : F) : Process (view F formats) (Val (carrier F)) := do
  let coin : F ← perform (asks F formats g h u v a b)
  if passes F g h u v a b coin z then pure (.tuple []) else exit .reject

/-- What the decision goes on with after the check, at an outcome of it and the values that it has
computed by then: its branch. It calls nothing there, so what it has in hand is of no account. -/
def decides (inHand : Environment (view F formats)) (outcome : Val (carrier F))
    (values : List (Val (carrier F))) : Process (view F formats) (Val (carrier F)) :=
  evalStatements (view F formats) inHand [] [
    .branch Core.unit .boolean 0 [
      .mk [.exit .reject, .branch Core.unit .variant 0 []] 0,
      .mk [.compute Core.unit (.tuple [])] 0],
    .compute Core.unit (.tuple [])] 0 [] (outcome :: values)

/-- The branch, by the law of a branch on a value that is not known. -/
theorem decides_eq (inHand : Environment (view F formats)) (passes : Bool)
    (values : List (Val (carrier F))) :
    decides F formats inHand (.bool passes) values =
      if passes then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean (view F formats) _ _ _ _ _ _ _ passes rfl]
  cases passes
  · show ((exit .reject : Process (view F formats) _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

/-- The check of a proof with the header that the decision has it with: it asks the challenge at the
claim and the commitment, and gives whether the check passes. -/
theorem meaning_check_proof (g h u v a b z : F) :
    meaning (view F formats) check_proof.linked.restrict []
        [ofClaim F g h u v, ofProof F a b z] =
      perform (asks F formats g h u v a b) >>= fun coin : F =>
        pure (.bool (passes F g h u v a b coin z)) := by
  rw [meaning_restrict (view F formats) (statement := false) (by decide +kernel)]
  rfl

/-- The generated decision takes the proof out of the transcript, calls the check of a proof on the
claim and the proof, and goes on to its branch, whatever program it has for the check. -/
theorem decision_calls : ∃ code : Def,
    decision = .mk code 0 [] [] [(check_proof.linked.restrict, [])] [] ∧
      ∀ (check : Resolved) (g h u v a b z : F), ∃ inHand,
        meaning (view F formats) (.mk code 0 [] [] [(check, [])] []) []
            [ofClaim F g h u v, ofTranscript F a b z] =
          meaning (view F formats) check [] [ofClaim F g h u v, ofProof F a b z] >>= fun outcome =>
            decides F formats inHand outcome
              [ofProof F a b z, ofTranscript F a b z, ofClaim F g h u v] := by
  rw [show decision = _ by cbv, show check_proof.linked.restrict = _ by cbv]
  exact ⟨_, rfl, fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩⟩

/-- The generated verifier calls the decision on the claim and the transcript. -/
theorem meaning_verify_decision (tag : ByteArray) (claim transcript : Val (carrier F)) :
    meaning (view F formats) linkedVerify [] [.bytes tag, claim, transcript] =
      meaning (view F formats) decision [] [claim, transcript] := by
  rw [show linkedVerify = _ by cbv, show decision = _ by cbv]
  exact Eq.trans rfl (bind_pure _)

/-- The generated verifier is the verifier. -/
theorem meaning_verify (tag : ByteArray) (g h u v a b z : F) :
    meaning (view F formats) linkedVerify [] [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      verifier F formats g h u v a b z := by
  obtain ⟨code, same, calls⟩ := decision_calls F formats
  obtain ⟨inHand, called⟩ := calls check_proof.linked.restrict g h u v a b z
  rw [meaning_verify_decision, same, called, meaning_check_proof]
  exact (bind_assoc _ _ _).trans
    (bind_congr fun coin : F => decides_eq F formats inHand (passes F g h u v a b coin z) _)

end WithFormats

abbrev asks (g h u v a b : F) : Operation (interpretation F) :=
  WithFormats.asks F (typedOnly F) g h u v a b

abbrev verifier (g h u v a b z : F) : Process (interpretation F) (Val (carrier F)) :=
  WithFormats.verifier F (typedOnly F) g h u v a b z

theorem meaning_relation (g h u v x : F) :
    meaning (interpretation F) SameRatio.linked [] [ofClaim F g h u v, ofField F x] =
      pure (.bool (relatedBy F g h u v x)) :=
  WithFormats.meaning_relation F (typedOnly F) g h u v x

theorem meaning_verify (tag : ByteArray) (g h u v a b z : F) :
    meaning (interpretation F) linkedVerify []
        [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      verifier F g h u v a b z :=
  WithFormats.meaning_verify F (typedOnly F) tag g h u v a b z

end

end QuodSchemes.EqualRatio
