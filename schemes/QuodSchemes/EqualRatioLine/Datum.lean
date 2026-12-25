module

public import QuodSchemes.EqualRatio.Datum
public import QuodLibrary.Transport.Datum

/-!
# Equal ratio over the line: the description

The claim is four field elements `(g, h, u, v)`, and it holds where `u = x * g` and `v = x * h`
for one `x`, the witness. The protocol is one block of coins between two messages. The prover
samples a nonce `r` and says the commitment `(r * g, r * h)`; the verifier draws a coin `c` of the
field; the prover says the response `r + c * x`; and a told check asks the two equations of the
response, of the claim, the commitment and the coin.

The types of a claim and a commitment, the check and the relation are those of the scheme whose
one message is a proof (`QuodSchemes.EqualRatio`): there the challenge is an operation that the
prover asks, and here it is a coin that the verifier draws, so a deployment says where it comes
from.

The description and its code are over the vocabulary of the field alone and say nothing of the
line. The scheme's vocabulary adds the transport unit's at one slot of a width, a number of bytes
(`vocabulary`), so that the protocol can be deployed over the line. The width is a parameter of the
scheme: a deployment chooses one, and a slot gives a coin of the field where its bytes reduce to
the number of elements (`Demonstrandum.reduces`).
-/

namespace QuodSchemes.EqualRatioLine

open Quod.Datum
open QuodLibrary.Arithmetic (field)
open QuodLibrary.Hash (claimTy commitTy)

@[expose] public section

/-- The vocabulary of the code: the field and its operations. -/
abbrev operations : Vocabulary := QuodLibrary.Arithmetic.vocabulary

/-- The vocabulary of the scheme at a width: the field and its operations, and the transport unit's
declarations at one slot of that many bytes. -/
def vocabulary (width : Nat) : Vocabulary where
  types := operations.types
  functions := operations.functions ++ (QuodLibrary.Transport.vocabulary width 1).functions
  operations := (QuodLibrary.Transport.vocabulary width 1).operations
  kinds := []

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The check of a response, `z * g = a + c * u` and `z * h = b + c * v`, of the claim, the
commitment `(a, b)`, the coin `c` and the response `z`. -/
def check : Def := { EqualRatio.check with vocabulary := operations }

/-- The relation, of the claim and the witness `x`: `u = x * g` and `v = x * h`. -/
def relation : Def := { EqualRatio.relation with vocabulary := operations }

/-- The prover: its witness is `x`, it samples, and it says the commitment and the response. -/
def proverRole : Role :=
  ⟨false, field, unit, ⟨[Core.sample.key], []⟩, [Core.send.key], []⟩

/-- The public verifier, which draws the coin. -/
def verifierRole : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The transcript: the commitment, the coin and the response. -/
def transcriptTy : Ty := .tuple [commitTy, field, field]

/-- The protocol, of the claim. -/
def description : Description where
  vocabulary := operations
  families := []
  interfaces := []
  slots := [check.signature]
  packages := []
  protocols := []
  signature := ⟨0, [proverRole, verifierRole], claimTy, unit, transcriptTy, ⟨[], []⟩⟩
  body := .mk [
    .perform 0 field Core.sample.key ⟨[], [field]⟩ [],
    .own 0 (.compute field (.project 3 0)),
    .own 0 (.compute field (.project 4 1)),
    .own 0 (.compute field (.function key% "field.mul" EqualRatio.noStatics [2, 1])),
    .own 0 (.compute field (.function key% "field.mul" EqualRatio.noStatics [3, 1])),
    .own 0 (.compute commitTy (.tuple [1, 0])),
    .send 0 commitTy 0,
    .coin 1 field,
    .own 0 (.compute field (.function key% "field.mul" EqualRatio.noStatics [0, 9])),
    .own 0 (.compute field (.function key% "field.add" EqualRatio.noStatics [8, 0])),
    .send 0 field 0,
    .tell 0 [] [13, 4, 3, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The check in hand. -/
def linkedCheck : Resolved := .mk check 0 [] [] [] []

/-- The relation in hand. -/
def linkedRelation : Resolved := .mk relation 0 [] [] [] []

/-- The protocol linked with its check. -/
def stage : ResolvedDescription := .mk description 0 [] [] [(linkedCheck, [])] [] []

end

end QuodSchemes.EqualRatioLine
