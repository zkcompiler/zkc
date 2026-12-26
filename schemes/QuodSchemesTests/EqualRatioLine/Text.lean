module

public import Quod.Frontend.File
public import QuodLibrary.Catalogue.Datum
public import QuodSchemesTests.Support.Units
import QuodSchemes.EqualRatioLine.Spec
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# The equal ratio over the line as a text

The text says the protocol, its check, the relation, and the scheme with its deployment and its
goals. The prover samples its nonce and the verifier draws its coin, both from the field. The kernel
finds that the scheme of the text is the written one (`written`), at a slot of 8 bytes and the
number of elements of a field of `2 ^ 31 - 1`. A text has no name for the number of elements of a
field, so the bound of its goal holds the two numbers, and the text says the scheme there alone.
-/

namespace QuodSchemesTests.EqualRatioLine.Text

open Quod.Datum Quod.Frontend QuodTests.Frontend QuodSchemes.EqualRatioLine
open Demonstrandum (CheckedScheme)

@[expose] public section

def units : List TextUnit := [arithmetic]

/-- The text before the protocol. -/
abbrev before : List Nat := characters% "module equal_ratio_line

use arithmetic 1

type Claim = (field, field, field, field)
type Commitment = (field, field)

def check(claim: Claim, commitment: Commitment, c: field, z: field) -> bool:
    a = commitment.0
    b = commitment.1
    g = claim.0
    h = claim.1
    u = claim.2
    v = claim.3
    return bool::and(z * g == a + c * u, z * h == b + c * v)
"

abbrev protocol : List Nat := characters% "
pub protocol EqualRatio roles(P, public V)(claim: Claim @(P, V), x: field @P):
    r @P <- sample field
    g @P = claim.0
    h @P = claim.1
    commitment <- send (r * g, r * h) to V
    c <- draw field from V to P
    z <- send r + c * x to V
    guard @V check(claim, commitment, c, z)
"

abbrev relation : List Nat := characters% "
relation SameRatio of EqualRatio:
    g = claim.0
    h = claim.1
    u = claim.2
    v = claim.3
    first = x * g
    second = x * h
    return bool::and(u == first, v == second)
"

/-- The scheme up to its goals. The unit of the line stands in no line with `use`: the protocol uses
nothing of it. -/
abbrev scheme : List Nat := characters% "
scheme Line of EqualRatio:
    relation = SameRatio
    deployment = line(purpose = \"\\x04\", format = 0):
        line = transport 1 (slot = 8, hash = \"sha2-256.mgf1\")
"

abbrev goals : List Nat := characters% "    goal soundness <= (
        (line::queries + 1) * (4294967297 / 4294967296 * (1 / 2147483647)))
    goal completeness <= 0
"

abbrev text : List Nat := before ++ protocol ++ relation ++ scheme ++ goals

end

/-! ## The scheme -/

/-- The scheme of a text as a statement reads it, at a capacity of a block of coins, where the
deployment is a line with no unit beside its transport. -/
def stated (capacity : Nat) (made : SchemeDefinition) : Option CheckedScheme :=
  match made.deployment with
  | ⟨format, .line purpose ⟨_, _, [slot], _⟩, [], []⟩ => some {
      stages := made.stages
      relation := made.relation
      deployment := QuodLibrary.Transport.lineDeployment purpose format slot capacity
      naturals := []
      goals := made.goals }
  | _ => none

/-- The schemes that a text gives, seen through a function. -/
def schemes {α : Type} (read : SchemeDefinition → α) (text : List Nat) : Option (List α) :=
  valueOf (·.schemes.map read) (elaborateWith units text QuodLibrary.records)

/-- The written scheme at a slot of 8 bytes and a field of `2 ^ 31 - 1` elements. -/
def narrow : CheckedScheme := QuodSchemes.EqualRatioLine.scheme 8 (2 ^ 31 - 1)

/-- **The scheme of the text is the written one**, at blocks of one coin. -/
theorem written : schemes (stated 1) text = some [some narrow] := by kernel_rfl

/-- What is chosen of the deployment, with the key of the transport's use and the function that
computes the hash of the line. -/
example : schemes (·.deployment) text = some [⟨0,
    .line purpose ⟨key% "line", ⟨key% "transport", 1⟩, [8], [.named key% "sha2-256.mgf1"]⟩,
    [], []⟩] := by
  kernel_rfl

/-- Whether the scheme of these lines, after the protocol and the relation, has the deployment and
the bounds of the written one. -/
def agrees (lines : List Nat) : Option (List Bool) :=
  schemes (fun made => match stated 1 made with
    | some said => decide (said.deployment = narrow.deployment ∧
        said.goals.map (·.error) = narrow.goals.map (·.error))
    | none => false) (before ++ protocol ++ relation ++ lines)

example : agrees (scheme ++ goals) = some [true] := by kernel_rfl

/-- With a slot of one byte fewer. -/
example : agrees ((characters% "
scheme Line of EqualRatio:
    relation = SameRatio
    deployment = line(purpose = \"\\x04\", format = 0):
        line = transport 1 (slot = 7)
") ++ goals) = some [false] := by kernel_rfl

/-- With a bound that does not count the one coin of the verifier. -/
example : agrees (scheme ++ characters% "    goal soundness <= (
        line::queries * (4294967297 / 4294967296 * (1 / 2147483647)))
    goal completeness <= 0
") = some [false] := by kernel_rfl

/-! ## The items of the scheme -/

/-- The unit in use declares the vocabulary of the code, which says nothing of the line. -/
example : valueOf (·.vocabulary) (elaborateWith units text QuodLibrary.records) =
    some operations := by
  kernel_rfl

/-- **The text gives the written protocol**, linked with its check. -/
example : valueOf (·.protocols.map (·.linked)) (elaborateWith units text QuodLibrary.records) =
    some [some stage] := by
  kernel_rfl

example : valueOf (fun made => (made.definitions ++ made.relations.map (·.definition)).map (·.code))
      (elaborateWith units text QuodLibrary.records) =
    some [some check, some QuodSchemes.EqualRatioLine.relation] := by
  kernel_rfl

example : gives units [description] (before ++ protocol) = some true := by kernel_rfl

/-- Where the coin is drawn before the commitment is said, the text gives another protocol. -/
example : gives units [description] (before ++ characters% "
pub protocol EqualRatio roles(P, public V)(claim: Claim @(P, V), x: field @P):
    r @P <- sample field
    g @P = claim.0
    h @P = claim.1
    c <- draw field from V to P
    commitment <- send (r * g, r * h) to V
    z <- send r + c * x to V
    guard @V check(claim, commitment, c, z)
") = some false := by
  kernel_rfl

/-- The nonce is drawn by the prover alone: a coin of the verifier in its place gives another
protocol. -/
example : gives units [description] (before ++ characters% "
pub protocol EqualRatio roles(P, public V)(claim: Claim @(P, V), x: field @P):
    r <- draw field from V to P
    g @P = claim.0
    h @P = claim.1
    commitment <- send (r * g, r * h) to V
    c <- draw field from V to P
    z <- send r + c * x to V
    guard @V check(claim, commitment, c, z)
") = some false := by
  kernel_rfl

end QuodSchemesTests.EqualRatioLine.Text
