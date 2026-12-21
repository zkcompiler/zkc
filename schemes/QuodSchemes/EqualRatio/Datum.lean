module

public import Quod.Datum.Resolved
public import Quod.Datum.Scheme
public import Quod.Description.Linked
public import QuodLibrary.Hash.Datum

/-!
# Equal ratio over a field

The protocol is one description: the prover draws a nonce, computes the commitment, asks the
challenge at the claim and the commitment, and says the proof (the commitment and the
response); the decision asks the same challenge and checks that both equations hold. The
verifier and the prover are what projection gives of it; the scheme has one relation, which
both goals are about.
-/

namespace QuodSchemes.EqualRatio

open Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Hash (challenge claimTy commitTy)

@[expose] public section

/-- A proof: the commitment and the response. -/
def proofTy : Ty := .tuple [commitTy, field]

def unit : Ty := .tuple []
def noStatics : StaticArgs := ⟨[], []⟩

def vocabulary : Vocabulary :=
  { QuodLibrary.Arithmetic.vocabulary with operations := [challenge] }

/-! ## The code -/

/-- `z * g = a + c * u` and `z * h = b + c * v`, of the claim `(g, h, u, v)`, the commitment
`(a, b)`, the coin `c` and the response `z`. -/
def check : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [claimTy, commitTy, field, field], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute field (.project 2 0),
    .compute field (.project 3 1),
    .compute field (.project 5 0),
    .compute field (.project 6 1),
    .compute field (.project 7 2),
    .compute field (.project 8 3),
    .compute field (.function key% "field.mul" noStatics [6, 3]),
    .compute field (.function key% "field.mul" noStatics [8, 2]),
    .compute field (.function key% "field.add" noStatics [7, 0]),
    .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [2, 0]),
    .compute field (.function key% "field.mul" noStatics [10, 6]),
    .compute field (.function key% "field.mul" noStatics [12, 5]),
    .compute field (.function key% "field.add" noStatics [10, 0]),
    .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [2, 0]),
    .compute .bool (.function Core.boolAnd.key noStatics [4, 0])] 0

/-- The check of a proof at a claim: the coin asked at the claim and the commitment, and the
check at it. -/
def checkProof : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨0, [claimTy, proofTy], .bool, ⟨[challenge.key], []⟩⟩
  body := .mk [
    .compute commitTy (.project 0 0),
    .op field challenge.key noStatics [2, 0],
    .compute field (.project 2 1),
    .call .bool 0 [] [4, 2, 1, 0]] 0

/-- The prover: its witness is `x`; it draws, computes and asks the challenge, and says the
proof. -/
def proverRole : Role :=
  ⟨false, field, unit, ⟨[Core.sample.key, challenge.key], []⟩, [Core.send.key], []⟩

/-- The verifier: the public verifier, with no witness. -/
def verifierRole : Role := ⟨true, unit, unit, ⟨[], []⟩, [], []⟩

/-- The protocol, of the claim. The prover draws a nonce `k`, computes the commitment
`(k * g, k * h)`, asks the challenge at the claim and the commitment, computes the response
`k + c * x` and says the proof; the check is told the claim and the proof. The transcript is
the proof. -/
def description : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [checkProof.signature]
  packages := []
  protocols := []
  signature := ⟨0, [proverRole, verifierRole], claimTy, unit, .tuple [proofTy],
    ⟨[challenge.key], []⟩⟩
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute field (.project 3 0)),
    .own 0 (.compute field (.project 4 1)),
    .own 0 (.compute field (.function key% "field.mul" noStatics [2, 1])),
    .own 0 (.compute field (.function key% "field.mul" noStatics [3, 1])),
    .own 0 (.compute commitTy (.tuple [1, 0])),
    .perform 0 field challenge.key noStatics [8, 0],
    .own 0 (.compute field (.function key% "field.mul" noStatics [0, 8])),
    .own 0 (.compute field (.function key% "field.add" noStatics [7, 0])),
    .own 0 (.compute proofTy (.tuple [3, 0])),
    .send 0 proofTy 0,
    .tell 0 [] [13, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The relation, of the claim and the witness `x`: `u = x * g` and `v = x * h`. -/
def relation : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [claimTy, field], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute field (.project 1 0),
    .compute field (.project 2 1),
    .compute field (.project 3 2),
    .compute field (.project 4 3),
    .compute field (.function key% "field.mul" noStatics [4, 3]),
    .compute field (.function key% "field.mul" noStatics [5, 3]),
    .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [3, 1]),
    .compute .bool (.function Core.dataEq.key ⟨[], [field]⟩ [3, 1]),
    .compute .bool (.function Core.boolAnd.key noStatics [1, 0])] 0

def linkedCheck : Resolved := .mk check 0 [] [] [] []
def linkedCheckProof : Resolved := .mk checkProof 0 [] [] [(linkedCheck, [])] []
def linkedRelation : Resolved := .mk relation 0 [] [] [] []

/-- The protocol, linked: its check is the check of a proof. -/
def stage : ResolvedDescription := .mk description 0 [] [] [(linkedCheckProof, [])] [] []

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

end

end QuodSchemes.EqualRatio
