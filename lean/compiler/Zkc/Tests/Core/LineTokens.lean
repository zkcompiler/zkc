import Zkc.Core.Scheme.LinesTokens

/-!
The verifier's checks, at a reading of tokens.

`Lines.verifier_checksKnown` is for any tables of a commitment and any reading of tokens whose
openings are on tokens that their payloads hold. Here it is applied: the tables are the lines'
(`Lines.tables`) with the unit as a table, and the reading (`unitTokens`) takes a line's
sealed type as its token and pairs a token with nothing. It reads tokens as the lines do
(`unitTokens_reads`), so for every scheme with a commit line whose inputs hold no sealed type,
every check of the verifier is on a token that it got (`verifier_checksGot`). The model is
any that has equality of its values.

The tables of a deployed commitment and the reading that pairs a token with its table are the
bridge's.
-/

namespace Zkc.Core.LineTokensTests
open Zkc.Core

section
variable {V : Vocabulary} (M : Model V) [equal : ∀ τ : V.Ty, DecidableEq (M.Val τ)]
  (L : Lines V) {Ins : Type}

/-- A reading of tokens for the lines' tables with the unit as a table: a line's sealed type
is a token, its digest the token with its type, and a pair is the token alone. -/
def unitTokens (inputs : Ins → List (Key × ((τ : V.Ty) × M.Val τ))) :
    (L.tables M Unit fun _ _ => true).Tokens Ins Ins where
  config := L.tokenConfig
  digest τ x := ⟨τ, x⟩
  pair τ := τ
  split _ y := ((), y)
  mkPair _ _ x := x
  split_mkPair _ _ _ := rfl
  valid_mkPair _ _ _ valid := valid
  valid_split _ _ valid := valid
  unpair σ := some σ
  unpair_iff _ _ := ⟨fun same => Option.some.inj same, fun same => congrArg some same⟩
  inputs := inputs
  forget := id
  first insw := (inputs insw).map fun token => (token, ())
  beside ins _ := ins
  forget_beside _ _ := rfl
  first_beside _ _ := rfl
  beside_inputs _ _ _ _ := rfl

/-- It reads tokens as the lines do. -/
theorem unitTokens_reads (inputs : Ins → List (Key × ((τ : V.Ty) × M.Val τ))) :
    L.ReadsTokens M (unitTokens M L inputs) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- **Every check of the verifier of a scheme with a commit line whose inputs hold no sealed
type is on a token that it got.** -/
theorem verifier_checksGot (lines : L.declaration.commits ≠ [])
    (plain : ∀ a ∈ L.entry.ins, a.ty.holdsSealed = false)
    (ins : HList (RV M L.verifier) L.entry.ins) :
    (unitTokens M L fun (_ : Ins) => []).ChecksKnown []
      (roleMeaning M L.admitted.program L.callee L.verifier [] ins) :=
  Lines.verifier_checksKnown (Lines.opensHeld (unitTokens_reads M L _)) lines [] ins
    (RV.all_everySealed_of_plain ins plain)

end

end Zkc.Core.LineTokensTests
