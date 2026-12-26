module

public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
public import QuodLibrary.Hash.Datum
public import QuodSchemesTests.Support.Units
import QuodSchemes.EqualRatio.Datum
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The equal ratio as a text

The text says the protocol, its two checks and the relation, with the operators of the field. The
kernel finds that each of them is the written one, and that the protocol linked with its checks is
the written stage.
-/

namespace QuodSchemesTests.EqualRatio.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.EqualRatio

@[expose] public section

def units : List UnitData := [QuodLibrary.Arithmetic.declarations, QuodLibrary.Hash.declarations]

/-- The text before the protocol. -/
abbrev before : List Nat := characters% "module equal_ratio

use arithmetic 1
use hash 1

type Claim = (field, field, field, field)
type Commitment = (field, field)
type Proof = (Commitment, field)

def check(claim: Claim, commitment: Commitment, c: field, z: field) -> bool:
    a = commitment.0
    b = commitment.1
    g = claim.0
    h = claim.1
    u = claim.2
    v = claim.3
    return bool::and(z * g == a + c * u, z * h == b + c * v)

def check_proof(claim: Claim, proof: Proof) -> bool:
    commitment = proof.0
    c <- ask challenge(claim, commitment)
    return check(claim, commitment, c, proof.1)
"

/-- The protocol and the relation. -/
abbrev after : List Nat := characters% "
pub protocol EqualRatio roles(P, public V)(claim: Claim @(P, V), x: field @P):
    P:
        k <- sample field
        g = claim.0
        h = claim.1
        commitment = (k * g, k * h)
        c <- ask challenge(claim, commitment)
    proof <- send (commitment, k + c * x) to V
    guard @V check_proof(claim, proof)

relation SameRatio of EqualRatio:
    g = claim.0
    h = claim.1
    u = claim.2
    v = claim.3
    first = x * g
    second = x * h
    return bool::and(u == first, v == second)
"

abbrev text : List Nat := before ++ after

end

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text QuodLibrary.records) =
    some vocabulary := by
  kernel_rfl

/-- **The text gives the written protocol**, linked with its checks. -/
example : valueOf (·.protocols.map (·.linked)) (elaborateWith units text QuodLibrary.records) =
    some [some stage] := by
  kernel_rfl

example : valueOf (·.definitions.map (·.code)) (elaborateWith units text QuodLibrary.records) =
    some [some check, some checkProof] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.linked))
      (elaborateWith units text QuodLibrary.records) =
    some [(key% "EqualRatio", some linkedRelation)] := by
  kernel_rfl

/-- A response that takes the challenge away from the nonce is refused: no unit in use gives the
field a difference. -/
example : refusedIn (elaborateWith units · QuodLibrary.records) .type .operator
    (characters% "use arithmetic 1

def response(k: field, c: field, x: field) -> field: k ¶- c * x
") = true := by
  kernel_rfl

example : gives units [description] text QuodLibrary.records = some true := by kernel_rfl

/-- With the challenge and the witness of the response in the other order, the text gives another
protocol. -/
example : gives units [description] (before ++
    characters% "
pub protocol EqualRatio roles(P, public V)(claim: Claim @(P, V), x: field @P):
    P:
        k <- sample field
        g = claim.0
        h = claim.1
        commitment = (k * g, k * h)
        c <- ask challenge(claim, commitment)
    proof <- send (commitment, k + x * c) to V
    guard @V check_proof(claim, proof)
") QuodLibrary.records = some false := by
  kernel_rfl

end QuodSchemesTests.EqualRatio.Text
