module

public import Demonstrandum.Statement.GoalStatement
public import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Steps
public import Quod.Datum.Check.Code
public import DemonstrandumTests.Support.Unwritten
public import Mathlib.Algebra.Field.Basic
import Demonstrandum.Semantics.Signature

/-!
A scheme in code whose claim is that one value is the same multiple of two bases, over a
field: a prover and a verifier that are not interactive, with the coin of a three-move
protocol asked of an operation `challenge` at the claim and the commitment, and the relation
of the claim and a witness. The meaning of each, at an interpretation over any field, is the
process that a reader would write by hand. The verifier branches on what it computed from
the answer of the operation, so its meaning is computed up to the branch and then taken by
the law of a branch on a value that is not known.

Then the games of the properties at this scheme: the game of soundness and the game of
completeness exist at it, at any model of the vocabulary, and a scheme whose verifier takes
no tag, or whose relation is of another claim, has neither.
-/

namespace DemonstrandumTests.Statement.EqualRatioScheme

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The vocabulary -/

def field : Ty := .primitive key% "field"

/-- A claim: two bases and two values. -/
def claimTy : Ty := .tuple [field, field, field, field]

/-- A commitment: a value for each base. -/
def commitTy : Ty := .tuple [field, field]

/-- A proof: the commitment and the response. -/
def proofTy : Ty := .tuple [commitTy, field]

def unit : Ty := .tuple []
def noStatics : StaticArgs := ⟨[], []⟩

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

/-- The coin of the protocol, asked at a claim and a commitment. -/
def challenge : OperationDecl := ⟨.declared key% "challenge", ⟨0, []⟩, [claimTy, commitTy], field⟩

def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "bool.and" [.bool, .bool] .bool,
    function key% "field.eq" [field, field] .bool,
    function key% "field.add" [field, field] field, function key% "field.mul" [field, field] field]
  operations := [challenge]
  kinds := []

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

-- The code of the scheme is checked code.
example : [linkedVerify, linkedProve, linkedRelation].all (·.checked vocabulary) = true := by decide +kernel

/-! ## The interpretation over a field -/

variable (F : Type) [Field F] [DecidableEq F]

def same (left right : F) : Bool := decide (left = right)
def plus (left right : F) : F := left + right
def times (left right : F) : F := left * right

/-- The carriers, by key. -/
def carrier : Carriers := fun key => if key = key% "field" then F else Unit

/-- The interpretation of the vocabulary over the field: a meaning for each of its functions,
in its order. No test here reads a format. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  carrier := carrier F
  inhabited := fun key => by
    unfold carrier
    split
    · exact ⟨(0 : F)⟩
    · exact ⟨()⟩
  functions :=
    ((.total fun _ (left, right, ()) => left && right :
        FunctionMeaning (carrier F) (function key% "bool.and" [.bool, .bool] .bool)),
     (.total fun _ (left, right, ()) => same F left right :
        FunctionMeaning (carrier F) (function key% "field.eq" [field, field] .bool)),
     (.total fun _ (left, right, ()) => plus F left right :
        FunctionMeaning (carrier F) (function key% "field.add" [field, field] field)),
     (.total fun _ (left, right, ()) => times F left right :
        FunctionMeaning (carrier F) (function key% "field.mul" [field, field] field)), ())

local notation "I" => interpretation F

def fieldG : GroundTy := .primitive key% "field"
def claimG : GroundTy := .tuple [fieldG, fieldG, fieldG, fieldG]
def commitG : GroundTy := .tuple [fieldG, fieldG]
def proofG : GroundTy := .tuple [commitG, fieldG]

/-- A field element as a value. -/
def ofField (value : F) : Val (I).carrier := .primitive key% "field" value

/-- A claim as a value. -/
def ofClaim (g h u v : F) : Val (I).carrier :=
  .tuple [ofField F g, ofField F h, ofField F u, ofField F v]

/-- A proof as a value. -/
def ofProof (a b z : F) : Val (I).carrier :=
  .tuple [.tuple [ofField F a, ofField F b], ofField F z]

/-- The coin asked at a claim and a commitment. -/
def asks (g h u v a b : F) : Operation I :=
  ⟨challenge, [], [], rfl, ((g, h, u, v, ()), (a, b, ()), ())⟩

/-- A nonce of the prover. -/
def samples : Operation I := ⟨Core.sample, [], [fieldG], rfl, ()⟩

/-! ## The meanings -/

/-- Whether a transcript passes the check. -/
def passes (g h u v a b c z : F) : Bool :=
  same F (times F z g) (plus F a (times F c u)) && same F (times F z h) (plus F b (times F c v))

-- The check is the two equations.
example (g h u v a b c z : F) :
    meaning I linkedCheck []
        [ofClaim F g h u v, .tuple [ofField F a, ofField F b], ofField F c, ofField F z] =
      pure (.bool (passes F g h u v a b c z)) := rfl

/-- Whether a witness is in the relation with a claim. -/
def relatedBy (g h u v x : F) : Bool :=
  same F u (times F x g) && same F v (times F x h)

/-- The relation computes: it is a value with no operation. -/
theorem meaning_relation (g h u v x : F) :
    meaning I linkedRelation [] [ofClaim F g h u v, ofField F x] =
      pure (.bool (relatedBy F g h u v x)) := rfl

/-- The prover, written by hand. -/
def prover (g h u v x : F) : Process I (Val (I).carrier) := do
  let nonce : F ← perform (samples F)
  let coin : F ← perform (asks F g h u v (times F nonce g) (times F nonce h))
  pure (ofProof F (times F nonce g) (times F nonce h) (plus F nonce (times F coin x)))

-- The prover's code is the prover.
example (tag : ByteArray) (g h u v x : F) :
    meaning I linkedProve [] [.bytes tag, ofClaim F g h u v, ofField F x] =
      prover F g h u v x := rfl

/-- The verifier, written by hand: it asks the coin and accepts where the check passes. -/
def verifier (g h u v a b z : F) : Process I (Val (I).carrier) := do
  let coin : F ← perform (asks F g h u v a b)
  if passes F g h u v a b coin z then pure (.tuple []) else exit .reject

/-- What the verifier's code has in hand at its branch. -/
def environment : Environment I := ⟨[], meanings I [] [(linkedCheck, [])], packageMeanings I [] []⟩

/-- The verifier's code from its branch on, at the values that it has computed by then. -/
def decides (tag : ByteArray) (g h u v a b z coin : F) : Process I (Val (I).carrier) :=
  evalStatements I (environment F) [] [.branch unit .boolean 0 [reject, accept]] 0 []
    [.bool (passes F g h u v a b coin z), ofField F z, ofField F coin,
      .tuple [ofField F a, ofField F b], ofProof F a b z, ofClaim F g h u v, .bytes tag]

/-- The verifier's code up to its branch, computed. -/
theorem meaning_verify_branch (tag : ByteArray) (g h u v a b z : F) :
    meaning I linkedVerify [] [.bytes tag, ofClaim F g h u v, ofProof F a b z] =
      (perform (asks F g h u v a b) >>= fun coin => decides F tag g h u v a b z coin) := rfl

/-- The branch, by the law of a branch on a value that is not known. -/
theorem decides_eq (tag : ByteArray) (g h u v a b z coin : F) :
    decides F tag g h u v a b z coin =
      if passes F g h u v a b coin z then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean I _ _ _ _ _ _ _ (passes F g h u v a b coin z) rfl]
  cases passes F g h u v a b coin z
  · show ((exit .reject : Process I _) >>= _) >>= _ = _
    simp
  · rfl

/-- The verifier's code is the verifier. -/
theorem meaning_verify (tag : ByteArray) (g h u v a b z : F) :
    meaning I linkedVerify [] [.bytes tag, ofClaim F g h u v, ofProof F a b z] =
      verifier F g h u v a b z := by
  rw [meaning_verify_branch]
  exact bind_congr fun coin => decides_eq F tag g h u v a b z coin

/-! ## The games of the properties at the scheme -/

/-- The goal of soundness, with an error over a number: one more than the challenges asked,
over the number. -/
def goal (size : Nat) : Goal Resolved where
  property := Property.soundness
  relation := linkedRelation
  construction := none
  reductions := []
  error := .mul (.add (.count key% "oracle") (.ratio (.literal 1) (.literal 1)))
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

variable (model : Model vocabulary) (size : Nat)

-- The theory has a game for soundness and for completeness, and none for a property whose
-- game is not built: a goal that names one claims what is false.
example : property model Property.soundness = some (soundness model) := by
  simp [property, Property.soundness, Property.completeness]

example : property model Property.completeness = some (completeness model) := by
  simp [property]

example : property model Property.knowledge = none := by
  simp [property, Property.soundness, Property.completeness, Property.knowledge]

example : property model Property.zeroKnowledge = none := by
  simp [property, Property.soundness, Property.completeness, Property.zeroKnowledge]

-- The entries and the relation take what the games ask for.
example : parametersAt linkedVerify [] = [.bytes, claimG, proofG] := rfl
example : parametersAt linkedProve [] = [.bytes, claimG, fieldG] := rfl
example : parametersAt linkedRelation [] = [claimG, fieldG] := rfl

-- So both games exist at the scheme, at any model of the vocabulary.
example : (soundness model (scheme size) (goal size)).isSome = true := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have relates : parametersAt (goal size).relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [soundness, verifies, relates]
  split
  · rfl
  · next wrong => exact absurd ⟨trivial, rfl⟩ wrong

example : (completeness model (scheme size) (goal size)).isSome = true := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have proves : parametersAt (scheme size).prove (scheme size).naturals =
      [.bytes, claimG, fieldG] := rfl
  have relates : parametersAt (goal size).relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [completeness, verifies, proves, relates]
  split
  · rfl
  · next wrong => exact absurd ⟨trivial, trivial, trivial, rfl⟩ wrong

-- A scheme whose verifier takes no tag has no game of soundness, and neither has a goal
-- whose relation is of another claim than the verifier's.
example : soundness model { scheme size with verify := linkedRelation } (goal size) = none := by
  have verifies : parametersAt linkedRelation (scheme size).naturals = [claimG, fieldG] := rfl
  have relates : parametersAt (goal size).relation (scheme size).naturals = [claimG, fieldG] := rfl
  simp only [soundness, verifies, relates]
  rfl

example : soundness model (scheme size) { goal size with relation := linkedProve } = none := by
  have verifies : parametersAt (scheme size).verify (scheme size).naturals =
      [.bytes, claimG, proofG] := rfl
  have relates : parametersAt linkedProve (scheme size).naturals = [.bytes, claimG, fieldG] := rfl
  simp only [soundness, verifies, relates]

end

end DemonstrandumTests.Statement.EqualRatioScheme
