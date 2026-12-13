module

public import Quod.Datum.Resolved
public import Quod.Datum.Scheme
public import QuodLibrary.Hash.Datum

/-!
# Equal ratio over a field

The prover gives a commitment and a response. The verifier asks for a
challenge on the claim and the commitment, then checks that both equations
hold. The two goal positions refer to the same relation.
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
    .compute .bool (.function key% "field.eq" noStatics [2, 0]),
    .compute field (.function key% "field.mul" noStatics [10, 6]),
    .compute field (.function key% "field.mul" noStatics [12, 5]),
    .compute field (.function key% "field.add" noStatics [10, 0]),
    .compute .bool (.function key% "field.eq" noStatics [2, 0]),
    .compute .bool (.function key% "bool.and" noStatics [4, 0])] 0

/-- The arm that rejects. An exit binds a value of the variant of no case, so the arm gives
the empty tuple after it. -/
def reject : Body := .mk [.exit .reject, .compute unit (.tuple [])] 0

/-- The arm that accepts. -/
def accept : Body := .mk [.compute unit (.tuple [])] 0

/-- The verifier, of the tag, the claim and a proof: the coin is asked at the claim and the
commitment, and the check decides. -/
def verify : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨0, [.bytes, claimTy, proofTy], unit, [challenge.key]⟩
  body := .mk [
    .compute commitTy (.project 0 0),
    .op field challenge.key noStatics [2, 0],
    .compute field (.project 2 1),
    .call .bool 0 [] [4, 2, 1, 0],
    .branch unit .boolean 0 [reject, accept]] 0

/-- The prover, of the tag, the claim and the witness `x`: a nonce `k`, the commitment
`(k * g, k * h)`, the coin asked at the claim and the commitment, the response `k + c * x`. -/
def prove : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, claimTy, field], proofTy, [Core.sample.key, challenge.key]⟩
  body := .mk [
    .op field Core.sample.key ⟨[], [field]⟩ [],
    .compute field (.project 2 0),
    .compute field (.project 3 1),
    .compute field (.function key% "field.mul" noStatics [2, 1]),
    .compute field (.function key% "field.mul" noStatics [3, 1]),
    .compute commitTy (.tuple [1, 0]),
    .op field challenge.key noStatics [7, 0],
    .compute field (.function key% "field.mul" noStatics [0, 7]),
    .compute field (.function key% "field.add" noStatics [7, 0]),
    .compute proofTy (.tuple [3, 0])] 0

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
    .compute .bool (.function key% "field.eq" noStatics [3, 1]),
    .compute .bool (.function key% "field.eq" noStatics [3, 1]),
    .compute .bool (.function key% "bool.and" noStatics [1, 0])] 0

def linkedCheck : Resolved := .mk check 0 [] [] [] []
def linkedVerify : Resolved := .mk verify 0 [] [] [(linkedCheck, [])] []
def linkedProve : Resolved := .mk prove 0 [] [] [] []
def linkedRelation : Resolved := .mk relation 0 [] [] [] []

/-- The class charged for challenge queries in the soundness bound. -/
def oracle : Key := key% "oracle"

/-- The goal of soundness, with an error over a number: one more than the challenges asked,
over the number. -/
def goal (size : Nat) : Goal Resolved where
  property := Property.soundness
  relation := linkedRelation
  construction := none
  reductions := []
  error := .mul (.add (.count oracle) (.ratio (.literal 1) (.literal 1)))
    (.ratio (.literal 1) (.literal size))

/-- The goal of completeness, with the error zero: the honest prover's proof of a related
claim is always accepted. -/
def complete : Goal Resolved where
  property := Property.completeness
  relation := linkedRelation
  construction := none
  reductions := []
  error := .ratio (.literal 0) (.literal 1)

/-- The scheme, with its two goals. -/
def scheme (size : Nat) : Scheme Resolved :=
  ⟨linkedVerify, linkedProve, none, [], [goal size, complete]⟩

end

end QuodSchemes.EqualRatio
