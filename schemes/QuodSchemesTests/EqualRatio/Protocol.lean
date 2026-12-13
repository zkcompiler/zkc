module

import QuodSchemes.EqualRatio.Protocol
import Demonstrandum.Theory.Interaction.Drawing
import Mathlib.Algebra.Field.ZMod

/-! Hearing, replay, error bounds and concrete claims over a field of five elements. -/

namespace QuodSchemesTests.EqualRatio.Protocol

open Demonstrandum Quod.Datum OracleSpec OracleComp QuodSchemes.EqualRatio.Protocol

section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-! ## The hearing process -/

-- A response heard first is a rejection, as is a second commitment where the response is due.
example (z : F) : (hearing F).advance [.heard (.response z)] = some .reject := rfl
example (a b c a' b' : F) :
    (hearing F).advance [.heard (.commitment a b), .coin () c, .heard (.commitment a' b')] =
      some .reject := rfl

-- After a commitment the process stands at a coin, and a coin where a value is heard is no
-- step of it.
example (a b : F) :
    ((hearing F).advance [.heard (.commitment a b)]).map (·.atCoin) = some true := rfl
example (c : F) : ((hearing F).advance [.coin () c]).isNone = true := rfl

-- A commitment, a coin and a response end with the transcript of the three.
example (a b c z : F) :
    (hearing F).advance [.heard (.commitment a b), .coin () c, .heard (.response z)] =
      some (.done ⟨a, b, c, z⟩) := rfl

-- A commitment is followed by a coin: the process has no bound of zero blocks.
example : ¬ (hearing F).blocksAtMost 0 := fun held => held (.commitment 0 0)

-- The first coin of a block is the seed, and a later coin of the same block has no draw.
example (seed : F) : (Drawing.oneCoin F).draw 0 () seed = some seed := rfl
example (seed : F) : (Drawing.oneCoin F).draw 1 () seed = none := rfl

-- So the block after a commitment is the seed, and a block of two coins is a rejection.
example (a b seed : F) :
    (((hearing F).advance [.heard (.commitment a b)]).bind fun after =>
      after.blockFrom (Drawing.oneCoin F).draw 0 seed).map (·.1) = some [.coin () seed] := rfl
example (seed : F) :
    (Hearing.coin () fun _ => Hearing.coin () fun _ => .done () :
      Hearing Unit Unit (fun _ => F) Unit).blockFrom (Drawing.oneCoin F).draw 0 seed = none := rfl

-- The replay of a commitment and a response from a table: the coin is the seed of the cell
-- at the commitment.
example (cell : List (Said F) → F) (a b z : F) :
    (replay (Drawing.oneCoin F).draw (fun heard => (pure (cell heard) : Id F)) (hearing F) []
      [.commitment a b, .response z]).run =
      some ([.heard (.commitment a b), .coin () (cell [.commitment a b]), .heard (.response z)],
        ⟨a, b, cell [.commitment a b], z⟩) := by
  simp [replay, settle, hearing, Hearing.blockFrom, Drawing.oneCoin]

/-! ## The bound of the game -/

-- The route from the three: no player that asks a number of cells wins the game of state
-- restoration with more than that number and the one block, times the ratio and the error.
noncomputable example :
    ((interaction F).stateRestoration (Drawing.oneCoin F) (related F) (fun _ (_ : Unit) => True)
      (keeps F).extract).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) * (1 * ((1 : ENNReal) / Fintype.card F)) :=
  (sound F).stateRestoration (Drawing.oneCoin F) 1 (oneBlock F) _ fun _ _ => le_rfl

-- The same bound in plain form: no player that asks a number of cells wins with more than
-- that number and one, over the size of the field.
example :
    ((interaction F).stateRestoration (Drawing.oneCoin F) (related F) (fun _ (_ : Unit) => True)
      (keeps F).extract).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) / Fintype.card F :=
  fun budget player within =>
    ((sound F).stateRestoration (Drawing.oneCoin F) 1 (oneBlock F) _ (fun _ _ => le_rfl) budget player
      within).trans (le_of_eq (by show _ * (1 * _) = _; rw [one_mul, mul_one_div]))

end

/-! ## At the field of five elements -/

/-- Five is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- The claim `(1, 2, 3, 1)` is related by three, and the honest transcript of the commitment
-- `(4, 3)`, that is four times the bases, passes at the coin two.
example : related (ZMod 5) ⟨1, 2, 3, 1⟩ () := ⟨3, by decide, by decide⟩
example : checks (ZMod 5) ⟨1, 2, 3, 1⟩ ⟨4, 3, 2, 0⟩ := ⟨by decide, by decide⟩

-- The claim `(1, 2, 3, 2)` is not related, and with the commitment `(4, 3)` a response passes
-- at the coin zero, and none at the coin one.
example : ¬ related (ZMod 5) ⟨1, 2, 3, 2⟩ () := by
  unfold related
  decide
example : checks (ZMod 5) ⟨1, 2, 3, 2⟩ ⟨4, 3, 0, 4⟩ := ⟨by decide, by decide⟩
example : ∀ z, ¬ checks (ZMod 5) ⟨1, 2, 3, 2⟩ ⟨4, 3, 1, z⟩ := by
  unfold checks
  decide

end QuodSchemesTests.EqualRatio.Protocol
