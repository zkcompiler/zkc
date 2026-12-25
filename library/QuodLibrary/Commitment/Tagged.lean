module

public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Statement.Games

/-!
# The interaction at names and the relation, at tagged claims

A deployed verifier takes a tag before the claim, and the line holds both, so the games over the
line are stated at tagged claims: the bytes of a tag and a claim. The interaction at names at a
tagged claim is the interaction at the claim, whatever the tag (`taggedNames`), and a tagged claim
is valid where some witness is related to the claim (`taggedValid`).
-/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum

@[expose] public section

variable {v : Vocabulary}

/-- The interaction at names of a hearer and a decision of code at tagged claims: the interaction at
the claim, whatever the tag. -/
noncomputable def taggedNames (I : Interpretation v) (profile : Nat) (hearer decision : Resolved)
    (naturals : List Nat) (claim : GroundTy) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (List UInt8 × El I.carrier claim) (Val I.carrier) (Val I.carrier) where
  hearing x := (namesOf I profile hearer decision naturals claim).hearing x.2
  decision x := (namesOf I profile hearer decision naturals claim).decision x.2

/-- Whether a tagged claim is valid: some witness is related to the claim. -/
def taggedValid (I : Interpretation v) (relation : Resolved) (naturals : List Nat)
    (claim witness : GroundTy) (tagged : List UInt8 × El I.carrier claim) : Prop :=
  ∃ witnessed : El I.carrier witness,
    relates I relation naturals
      [encode I.carrier claim tagged.2, encode I.carrier witness witnessed]

end

end QuodLibrary.Commitment
