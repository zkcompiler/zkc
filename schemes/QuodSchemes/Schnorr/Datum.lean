module

public import Quod.Datum.Resolved
public import Quod.Datum.Scheme
public import Quod.Description.Linked
public import QuodLibrary.Group.Datum
public import QuodLibrary.MessageHash.Datum

/-!
# The Schnorr signature over a group of prime order

Two stages. The key generation: the signer draws its secret `x`, multiplies the generator by it
and says the public key `X = x * G`, which is the stage's public output, and keeps `x` as its
result. The signing of a message, whose claim is the pair of the public key and the message:
the signer draws a nonce `r`, computes the commitment `R = r * G`, asks the challenge
`c = H(R, m)` at the commitment and the message, and says the signature `(R, r + c * x)`; the
check asks the same challenge and checks `z * G = R + c * X`. The verifier and the prover are
what projection gives of the signing stage, deployed directly; the keys are the program of the
key generation.

The goal is existential unforgeability under chosen messages, with one reduction to the
discrete logarithm in the group by forking the adversary at the query of the challenge that its
forgery answers. Its error is a bound of that kind: the square root of the number of challenges
times the advantage of the solver, with the chance of guessing a challenge and of a collision
of the commitments that the signing oracle programs, each over the order of the group. The
reduction names a generic part that the theory's registry does not have: it would run the
adversary twice from the query of the challenge with the answers after it drawn again, and
answer the signing oracle without the secret by programming the challenge, so the goal is not
covered and its statement is false until the registry has it.
-/

namespace QuodSchemes.Schnorr

open Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Group (group)
open QuodLibrary.MessageHash (challenge)

@[expose] public section

def unit : Ty := .tuple []
def noStatics : StaticArgs := ⟨[], []⟩

/-- The arithmetic unit's field, the group unit's group and functions, and the challenge. -/
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [
    QuodLibrary.Arithmetic.function key% "bool.and" [.bool, .bool] .bool,
    QuodLibrary.Arithmetic.function key% "field.eq" [field, field] .bool,
    QuodLibrary.Group.function key% "group.eq" [group, group] .bool,
    QuodLibrary.Arithmetic.function key% "field.add" [field, field] field,
    QuodLibrary.Group.function key% "field.inv" [field] field,
    QuodLibrary.Arithmetic.function key% "field.mul" [field, field] field,
    QuodLibrary.Group.function key% "field.sub" [field, field] field,
    QuodLibrary.Group.function key% "group.add" [group, group] group,
    QuodLibrary.Group.function key% "group.scale" [field, group] group,
    QuodLibrary.Group.function key% "group.generator" [] group]
  operations := [challenge]
  kinds := []

/-- A message. -/
def message : Ty := .bytes

/-- The claim of the signing stage: the public key and the message. -/
def claimTy : Ty := .tuple [group, message]

/-- A signature: the commitment and the response. -/
def signatureTy : Ty := .tuple [group, field]

/-! ## The key generation -/

/-- The signer: it draws its secret and says the public key; its result is the secret. -/
def keySigner : Role := ⟨false, unit, field, ⟨[Core.sample.key], []⟩, [Core.send.key], []⟩

/-- The public verifier of a stage: no witness and no result. -/
def verifierRole : Role := ⟨true, unit, unit, ⟨[], []⟩, [], []⟩

/-- The key generation: the signer draws `x`, computes `x * G` and says it; the public output
is what it said, and the signer's result is `x`. -/
def keyGeneration : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := ⟨0, [keySigner, verifierRole], unit, group, .tuple [group], ⟨[], []⟩⟩
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute group (.function key% "group.generator" noStatics [])),
    .own 0 (.compute group (.function key% "group.scale" noStatics [1, 0])),
    .send 0 group 0,
    .shared (.compute unit (.tuple []))] [1, 4, 0]

/-! ## The signing of a message -/

/-- `z * G = R + c * X`, of the claim `(X, m)`, the commitment `R`, the challenge `c` and the
response `z`. -/
def check : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [claimTy, group, field, field], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute group (.project 3 0),
    .compute group (.function key% "group.generator" noStatics []),
    .compute group (.function key% "group.scale" noStatics [2, 0]),
    .compute group (.function key% "group.scale" noStatics [4, 2]),
    .compute group (.function key% "group.add" noStatics [6, 0]),
    .compute .bool (.function key% "group.eq" noStatics [2, 0])] 0

/-- The check of a signature at a claim: the challenge asked at the commitment and the message,
and the check at it. -/
def checkSignature : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  signature := ⟨0, [claimTy, signatureTy], .bool, ⟨[challenge.key], []⟩⟩
  body := .mk [
    .compute group (.project 0 0),
    .compute message (.project 2 1),
    .op field challenge.key noStatics [1, 0],
    .compute field (.project 3 1),
    .call .bool 0 [] [5, 3, 1, 0]] 0

/-- The signer of a message: its witness is the secret `x`; it draws a nonce, computes the
commitment, asks the challenge and says the signature. -/
def signer : Role :=
  ⟨false, field, unit, ⟨[Core.sample.key, challenge.key], []⟩, [Core.send.key], []⟩

/-- The signing of a message, of the claim `(X, m)`: the signer draws `r`, computes
`R = r * G`, asks `c = H(R, m)`, computes `z = r + c * x` and says `(R, z)`; the check is told
the claim and the signature. The transcript is the signature. -/
def signing : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [checkSignature.signature]
  packages := []
  protocols := []
  signature := ⟨0, [signer, verifierRole], claimTy, unit, .tuple [signatureTy],
    ⟨[challenge.key], []⟩⟩
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute group (.function key% "group.generator" noStatics [])),
    .own 0 (.compute group (.function key% "group.scale" noStatics [1, 0])),
    .own 0 (.compute message (.project 5 1)),
    .perform 0 field challenge.key noStatics [1, 0],
    .own 0 (.compute field (.function key% "field.mul" noStatics [0, 6])),
    .own 0 (.compute field (.function key% "field.add" noStatics [5, 0])),
    .own 0 (.compute signatureTy (.tuple [4, 0])),
    .send 0 signatureTy 0,
    .tell 0 [] [11, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The relation, of the claim `(X, m)` and the secret `x`: `X = x * G`. -/
def relation : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [claimTy, field], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute group (.project 1 0),
    .compute group (.function key% "group.generator" noStatics []),
    .compute group (.function key% "group.scale" noStatics [2, 0]),
    .compute .bool (.function key% "group.eq" noStatics [2, 0])] 0

/-- The extraction of the logarithm from two signatures with one commitment, of the two
challenges `c`, `c'` and the two responses `z`, `z'`: `(z - z') / (c - c')`. -/
def extract : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [field, field, field, field], field, ⟨[], []⟩⟩
  body := .mk [
    .compute field (.function key% "field.sub" noStatics [1, 0]),
    .compute field (.function key% "field.sub" noStatics [4, 3]),
    .compute field (.function key% "field.inv" noStatics [0]),
    .compute field (.function key% "field.mul" noStatics [2, 0])] 0

def linkedCheck : Resolved := .mk check 0 [] [] [] []
def linkedCheckSignature : Resolved := .mk checkSignature 0 [] [] [(linkedCheck, [])] []
def linkedRelation : Resolved := .mk relation 0 [] [] [] []
def linkedExtract : Resolved := .mk extract 0 [] [] [] []

/-- The key generation, linked. -/
def keyStage : ResolvedDescription := .mk keyGeneration 0 [] [] [] [] []

/-- The signing, linked: its check is the check of a signature. -/
def signingStage : ResolvedDescription :=
  .mk signing 0 [] [] [(linkedCheckSignature, [])] [] []

/-! ## The goal -/

/-- The class charged for the challenge's queries. -/
def oracle : Key := key% "oracle"

/-- The key of the generic part that forks the adversary at a query of the challenge. The
theory's registry does not have it. -/
def forking : Key := key% "forking"

/-- The reduction to the discrete logarithm: the forking part, which runs the adversary twice
and calls the extraction once; the solver asks the problem nothing. -/
def reduction : Reduction Resolved :=
  ⟨⟨forking, linkedExtract, .natural (.literal 2), .natural (.literal 1)⟩,
    QuodLibrary.Group.discreteLogarithm, []⟩

/-- The challenges that a play asks: the adversary's and the referee's one. -/
def challenges : Error := .add (.count oracle) (.ratio (.literal 1) (.literal 1))

/-- The goal of unforgeability, at the order of the group:
`sqrt (q * Adv) + q / p + s * (s + q) / p`, where `q` is the number of challenges that a play
asks, `s` the number of signatures that the adversary asks, `Adv` the advantage of the solver
of the discrete logarithm and `p` the order of the group. -/
def goal (order : Nat) : Goal Resolved where
  property := Property.unforgeability
  construction := none
  reductions := [reduction]
  error := .add (.squareRoot (.mul challenges (.advantage 0)))
    (.add (.mul challenges (.ratio (.literal 1) (.literal order)))
      (.mul (.count Property.signingClass)
        (.mul (.add (.count Property.signingClass) challenges)
          (.ratio (.literal 1) (.literal order)))))

end

end QuodSchemes.Schnorr
