module

public import Quod.Datum.Ground

/-!
# The relation of the equality of two logarithms

The types of a scalar, an element of the group and a claim, and the relation `Multiple` between a
claim `(g, h, u, w)` and a scalar witness `x`. Kept apart from `Argument` so that the published
statement does not publicly import proofs or bridges.
-/

namespace QuodSchemes.EqualLogarithm

open Quod.Datum

@[expose] public section

/-- The type of a scalar. -/
abbrev scalarType : GroundTy := .primitive key% "field"

/-- The type of an element of the group. -/
abbrev elementType : GroundTy := .primitive key% "group"

/-- The type of a claim: two bases and their two multiples. -/
abbrev claimType : GroundTy := .tuple [elementType, elementType, elementType, elementType]

/-- **The relation**: the witness `x` of a claim `(g, h, u, w)` multiplies `g` to `u` and `h` to
`w`. In the group of residues, where the multiple is the power, it is the logarithm of `u` to the
base `g` and of `w` to the base `h`. -/
def Multiple (K M : Type) [SMul K M] : M × M × M × M × Unit → K → Prop :=
  fun (g, h, u, w, _) x => u = x • g ∧ w = x • h

end

end QuodSchemes.EqualLogarithm
