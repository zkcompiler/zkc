module

public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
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
-/

namespace QuodSchemesTests.Schnorr.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.Schnorr

@[expose] public section

def units : List UnitData := textUnits ++ [QuodLibrary.MessageHash.declarations]

/-- The records of the library, and that of the group. -/
def records : List UnitRecord := QuodLibrary.records ++ [group]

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
example : valueOf (·.vocabulary) (elaborateWith units text records) = some vocabulary := by
  kernel_rfl

/-- **The text gives the written protocols**, linked with their checks. -/
example : valueOf (·.protocols.map (·.linked)) (elaborateWith units text records) =
    some [some keyStage, some signingStage] := by
  kernel_rfl

example : valueOf (·.definitions.map (·.code)) (elaborateWith units text records) =
    some [some check, some checkSignature, some extract] := by
  kernel_rfl

example : valueOf (·.relations.map fun made => (made.protocol, made.definition.linked))
      (elaborateWith units text records) =
    some [(key% "Signing", some linkedRelation)] := by
  kernel_rfl

/-- A multiple is of an element of the group by a value of the field, in this order. -/
example : refusedIn (elaborateWith units · records) .type .operator (characters% "use arithmetic 1
use group 1

def image(x: field) -> group: group::generator() ¶* x
") = true := by
  kernel_rfl

example : gives units [keyGeneration, signing] text records = some true := by kernel_rfl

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
") records = some false := by
  kernel_rfl

end QuodSchemesTests.Schnorr.Text
