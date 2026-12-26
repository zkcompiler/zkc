module

public import Quod.Frontend.File
public import QuodLibrary.MessageHash.Datum
public import QuodSchemesTests.Support.Units
import QuodSchemes.Schnorr.Datum
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The signature of Schnorr as a text

The text says the generation of a key, the signing of a message, the definitions and the relation,
with the operators of the field and of the group. The kernel finds that each of them is the written
one, and that the two protocols linked with their checks are the written stages. The text does not
say that the first protocol is the setup of the second.

The operators of the group are those of its record. Beside a record in which two of the functions
are exchanged the text is refused, and so is a text with the group beside records without it.
-/

namespace QuodSchemesTests.Schnorr.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.Schnorr

@[expose] public section

def units : List UnitData := textUnits ++ [QuodLibrary.MessageHash.declarations]

/-- The text before the signing. -/
abbrev before : List Nat := characters% "module schnorr_signature

use arithmetic 1
use group 1
use message::hash 1

type Claim = (group, bytes)
type Signature = (group, field)

def check(claim: Claim, commitment: group, c: field, z: field) -> bool:
    key = claim.0
    return z * group::generator() == commitment + c * key

def check_signature(claim: Claim, signature: Signature) -> bool:
    commitment = signature.0
    message = claim.1
    c <- ask message::challenge(commitment, message)
    return check(claim, commitment, c, signature.1)

def extract(c: field, d: field, z: field, w: field) -> field:
    return (z - w) * field::inv(c - d)

pub protocol KeyGeneration roles(Signer, public V)() -> (
        key: group @(Signer, V), secret: field @Signer):
    x @Signer <- sample field
    said <- send x * group::generator() to V
    return (said, x)
"

/-- The signing and the relation. -/
abbrev after : List Nat := characters% "
pub protocol Signing roles(Signer, public V)(claim: Claim @(Signer, V), x: field @Signer):
    Signer:
        r <- sample field
        commitment = r * group::generator()
        c <- ask message::challenge(commitment, claim.1)
    signature <- send (commitment, r + c * x) to V
    guard @V check_signature(claim, signature)

relation Discrete of Signing:
    key = claim.0
    return key == x * group::generator()
"

abbrev text : List Nat := before ++ after

end

/-- The units in use declare the vocabulary of the scheme. -/
example : valueOf (·.vocabulary) (elaborateWith units text textRecords) = some vocabulary := by
  kernel_rfl

/-- **The text gives the written protocols**, linked with their checks. -/
example : valueOf (·.protocols.map (·.linked)) (elaborateWith units text textRecords) =
    some [some keyStage, some signingStage] := by
  kernel_rfl

example : valueOf (·.definitions.map (·.code)) (elaborateWith units text textRecords) =
    some [some check, some checkSignature, some extract] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.linked))
      (elaborateWith units text textRecords) =
    some [(key% "Signing", some linkedRelation)] := by
  kernel_rfl

example : gives units [keyGeneration, signing] text textRecords = some true := by kernel_rfl

/-- Where the challenge is asked at the key, and not at the commitment, the text gives another
protocol. -/
example : gives units [keyGeneration, signing] (before ++
    characters% "
pub protocol Signing roles(Signer, public V)(claim: Claim @(Signer, V), x: field @Signer):
    Signer:
        r <- sample field
        commitment = r * group::generator()
        c <- ask message::challenge(claim.0, claim.1)
    signature <- send (commitment, r + c * x) to V
    guard @V check_signature(claim, signature)
") textRecords = some false := by
  kernel_rfl

/-! ## The operators of the group -/

/-- **A text of a scheme writes the operators of the group.** `just data` and `just path` read a
text beside these units and these records. -/
example : valueOf (·.definitions.length) (elaborateWith textUnits (characters% "module m
use arithmetic 1
use group 1

def multiple(x: field, g: group) -> group: x * g
") textRecords) = some 1 := by
  kernel_rfl

/-- Beside the records of the library alone the group has no operators. -/
example : refusedIn (elaborateWith textUnits · QuodLibrary.records) .type .operator
    (characters% "use arithmetic 1
use group 1

def multiple(x: field, g: group) -> group: x ¶* g
") = true := by
  kernel_rfl

/-- A multiple is of an element of the group by a value of the field, in this order. -/
example : refusedIn (elaborateWith textUnits · textRecords) .type .operator
    (characters% "use arithmetic 1
use group 1

def image(x: field) -> group: group::generator() ¶* x
") = true := by
  kernel_rfl

/-- The records of the texts, with these functions under `-`, `+` and `*` in that of the group. -/
def operating (minus plus times : Key) : List UnitRecord :=
  textRecords.map fun record =>
    if record.name = group.name then
      { record with operators := [(.minus, minus), (.plus, plus), (.times, times)] }
    else record

example : operating key% "field.sub" key% "group.add" key% "group.scale" = textRecords := by
  kernel_rfl

/-- **Where two functions of the group are exchanged, the text of the signature is refused.** The
difference of two scalars under `+` or `*` is a second meaning beside the sum or the product of the
arithmetic, and the use of the group is refused. -/
example : refusedAt .name 4 5 (.twoMeanings key% "field.sub")
    (elaborateWith units text
      (operating key% "group.add" key% "field.sub" key% "group.scale")) = true := by
  kernel_rfl

example : refusedAt .name 4 5 (.twoMeanings key% "field.sub")
    (elaborateWith units text
      (operating key% "group.scale" key% "group.add" key% "field.sub")) = true := by
  kernel_rfl

/-- With the sum and the multiple exchanged, the first multiple that the text writes is refused. -/
example : refusedAt .type 12 14 .operator
    (elaborateWith units text
      (operating key% "field.sub" key% "group.scale" key% "group.add")) = true := by
  kernel_rfl

end QuodSchemesTests.Schnorr.Text
