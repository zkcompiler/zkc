module

public import QuodSchemes.EqualRatio.Generated
public import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Signature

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
open QuodLibrary.Arithmetic (carrier same times plus)
open QuodLibrary.Hash (challenge)

@[expose] public section

variable (F : Type) [Field F] [DecidableEq F]

def fieldG : GroundTy := .primitive key% "field"
def claimG : GroundTy := .tuple [fieldG, fieldG, fieldG, fieldG]
def commitG : GroundTy := .tuple [fieldG, fieldG]
def proofG : GroundTy := .tuple [commitG, fieldG]
def transcriptG : GroundTy := .tuple [proofG]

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
  same F (times F z g) (plus F a (times F c u)) && same F (times F z h) (plus F b (times F c v))

/-- Whether a witness is in the relation with a claim. -/
def relatedBy (g h u v x : F) : Bool :=
  same F u (times F x g) && same F v (times F x h)

namespace WithFormats

variable (formats : Formats (carrier F))

def view : Interpretation vocabulary := { interpretation F with formats := formats }

/-- The coin asked at a claim and a commitment. -/
def asks (g h u v a b : F) : Operation (view F formats) :=
  ⟨challenge, [], [], rfl, ((g, h, u, v, ()), (a, b, ()), ())⟩

theorem meaning_check (g h u v a b c z : F) :
    meaning (view F formats) linkedCheck []
        [ofClaim F g h u v, .tuple [ofField F a, ofField F b], ofField F c, ofField F z] =
      pure (.bool (passes F g h u v a b c z)) := rfl

/-- The relation computes: it is a value with no operation. -/
theorem meaning_relation (g h u v x : F) :
    meaning (view F formats) linkedRelation [] [ofClaim F g h u v, ofField F x] =
      pure (.bool (relatedBy F g h u v x)) := rfl

/-- The verifier, written by hand: it asks the coin and accepts where the check passes. -/
def verifier (g h u v a b z : F) : Process (view F formats) (Val (carrier F)) := do
  let coin : F ← perform (asks F formats g h u v a b)
  if passes F g h u v a b coin z then pure (.tuple []) else exit .reject

/-- What the decision has in hand: the check of a proof in its slot. -/
def environment : Environment (view F formats) :=
  ⟨[], meanings (view F formats) [] [(linkedCheckProof, [])],
    packageMeanings (view F formats) [] []⟩

/-- The decision from its branch on, at the values that it has computed by then. -/
def decides (g h u v a b z coin : F) : Process (view F formats) (Val (carrier F)) :=
  evalStatements (view F formats) (environment F formats) [] [
    .branch unit .boolean 0 [
      .mk [.exit .reject, .branch unit .variant 0 []] 0,
      .mk [.compute unit (.tuple [])] 0],
    .compute unit (.tuple [])] 0 []
    [.bool (passes F g h u v a b coin z), ofProof F a b z, ofTranscript F a b z,
      ofClaim F g h u v]

/-- The generated verifier calls the decision on the claim and the transcript. -/
theorem meaning_verify_decision (tag : ByteArray) (claim transcript : Val (carrier F)) :
    meaning (view F formats) linkedVerify [] [.bytes tag, claim, transcript] =
      meaning (view F formats) linkedDecision [] [claim, transcript] :=
  Eq.trans rfl (bind_pure (meaning (view F formats) linkedDecision [] [claim, transcript]))

/-- The decision up to its branch, computed. -/
theorem meaning_decision_branch (g h u v a b z : F) :
    meaning (view F formats) linkedDecision [] [ofClaim F g h u v, ofTranscript F a b z] =
      perform (asks F formats g h u v a b) >>= fun coin =>
        decides F formats g h u v a b z coin := by
  rfl

/-- The branch, by the law of a branch on a value that is not known. -/
theorem decides_eq (g h u v a b z coin : F) :
    decides F formats g h u v a b z coin =
      if passes F g h u v a b coin z then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean (view F formats) _ _ _ _ _ _ _
    (passes F g h u v a b coin z) rfl]
  cases passes F g h u v a b coin z
  · show ((exit .reject : Process (view F formats) _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

/-- The generated verifier is the verifier. -/
theorem meaning_verify (tag : ByteArray) (g h u v a b z : F) :
    meaning (view F formats) linkedVerify [] [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      verifier F formats g h u v a b z := by
  rw [meaning_verify_decision, meaning_decision_branch]
  exact bind_congr fun coin => decides_eq F formats g h u v a b z coin

end WithFormats

abbrev asks (g h u v a b : F) : Operation (interpretation F) :=
  WithFormats.asks F (typedOnly F) g h u v a b

abbrev verifier (g h u v a b z : F) : Process (interpretation F) (Val (carrier F)) :=
  WithFormats.verifier F (typedOnly F) g h u v a b z

theorem meaning_relation (g h u v x : F) :
    meaning (interpretation F) linkedRelation [] [ofClaim F g h u v, ofField F x] =
      pure (.bool (relatedBy F g h u v x)) :=
  WithFormats.meaning_relation F (typedOnly F) g h u v x

theorem meaning_verify (tag : ByteArray) (g h u v a b z : F) :
    meaning (interpretation F) linkedVerify []
        [.bytes tag, ofClaim F g h u v, ofTranscript F a b z] =
      verifier F g h u v a b z :=
  WithFormats.meaning_verify F (typedOnly F) tag g h u v a b z

end

end QuodSchemes.EqualRatio
