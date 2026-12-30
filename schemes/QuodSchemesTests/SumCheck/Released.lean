module

import QuodSchemes.SumCheck.Released

/-!
# What the release of sum-check says

The four theorems of the release (`QuodSchemes.SumCheck.Released`) in a reader's words. The type of
a claim, the relation and the bound are written out here at the sizes of the release, and each
statement is proved by the listed theorem alone. So a listed theorem of another relation, or of
another bound, is refused here. Which instance has the digest is asked where the release is made.
-/

namespace QuodSchemesTests.SumCheck.Released

open Quod.Datum Demonstrandum QuodLibrary QuodSchemes QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

/-- An element of the field. -/
abbrev field : GroundTy := .primitive key% "field"

/-- The residues of the prime `2 ^ 255 - 19`. -/
abbrev Number : Type := ZMod (2 ^ 255 - 19)

section

variable {digest prover : DigestNumber} {types : Carriers} {claim witness : GroundTy}
  {relation other : Relates types claim witness} {bound least : Budget → ENNReal}

/-- Soundness with the relation and the bound in other words. -/
theorem sound_in_words (stated : Sound catalogue digest types claim witness relation bound)
    (same : relation = other) (equal : bound = least) :
    Sound catalogue digest types claim witness other least := same ▸ equal ▸ stated

/-- Completeness with the relation in other words. -/
theorem complete_in_words
    (stated : Complete catalogue digest prover types claim witness relation bound)
    (same : relation = other) :
    Complete catalogue digest prover types claim witness other bound := same ▸ stated

end

/-- `1 + 1 / 2 ^ 256`, which a text writes as one fraction. -/
theorem bias : ((2 ^ 256 + 1 : Nat) / (2 ^ 256 : Nat) : ENNReal) = 1 + 1 / 2 ^ 256 := by
  rw [Nat.cast_add, ENNReal.add_div, ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)]
  norm_num

/-! ## A table with two columns and eight rows -/

/-- The number of a claim is the sum over the rows of its table of the products of their two
entries. -/
def Summed (claim : (Fin 8 → Fin 2 → Number) × Number × Unit) (_ : Unit) : Prop :=
  claim.2.1 = ∑ row, claim.1 row 0 * claim.1 row 1

theorem summed : Author.Table.Related (F := ZMod Primes.p25519) 2 3 = Summed :=
  funext fun claim => funext fun _ => congrArg (claim.2.1 = ·) <|
    Finset.sum_congr rfl fun _ _ => Fin.prod_univ_two _

/-- **Sum-check of the table is sound**, but for so much at `q` queries of the line:
`(q + 3) * (1 + 1 / 2 ^ 256) * 2 / p`. -/
example := (sound_in_words Released.Table.sound_2_3 summed (by
    funext budget
    rw [SumCheckRules.Table.bound, bias]
    simp only [← mul_div_assoc, ← mul_assoc]
    rfl) :
  Sound catalogue _ (Arithmetic.carrier Number)
    (.tuple [.sequence 8 fun _ => .sequence 2 fun _ => field, field]) (.tuple []) Summed
    fun budget => (budget key% "line.queries" + 3) * (1 + 1 / 2 ^ 256) * 2 / (2 ^ 255 - 19 : Nat))

/-- **It is complete**, with no error. -/
example := (complete_in_words Released.Table.complete_2_3 summed :
  Complete catalogue _ _ (Arithmetic.carrier Number)
    (.tuple [.sequence 8 fun _ => .sequence 2 fun _ => field, field]) (.tuple []) Summed
    fun _ => 0)

/-! ## The product of eight values -/

/-- The output of a claim is the product of its eight inputs. -/
def Multiplied (claim : (Fin 8 → Number) × Number × Unit) (_ : Unit) : Prop :=
  claim.1 0 * claim.1 1 * claim.1 2 * claim.1 3 * claim.1 4 * claim.1 5 * claim.1 6 * claim.1 7 =
    claim.2.1

theorem multiplied : Author.Tree.Related (F := ZMod Primes.p25519) 3 = Multiplied :=
  funext fun claim => funext fun _ => congrArg (· = claim.2.1) (Fin.prod_univ_eight _)

/-- **The tree of products is sound**, but for so much at `q` queries of the line:
`(q + 6) * (1 + 1 / 2 ^ 256) * 3 / p`. -/
example := (sound_in_words Released.Tree.sound_3 multiplied (by
    funext budget
    have six : ((3 * (3 + 1) : Nat) / (2 : Nat) : ENNReal) = 6 := by
      rw [show 3 * (3 + 1) = 6 * 2 from rfl, Nat.cast_mul]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    rw [SumCheckRules.Tree.bound, bias, six]
    simp only [← mul_div_assoc, ← mul_assoc]
    rfl) :
  Sound catalogue _ (Arithmetic.carrier Number)
    (.tuple [.sequence 8 fun _ => field, field]) (.tuple []) Multiplied
    fun budget => (budget key% "line.queries" + 6) * (1 + 1 / 2 ^ 256) * 3 / (2 ^ 255 - 19 : Nat))

/-- **It is complete**, with no error. -/
example := (complete_in_words Released.Tree.complete_3 multiplied :
  Complete catalogue _ _ (Arithmetic.carrier Number)
    (.tuple [.sequence 8 fun _ => field, field]) (.tuple []) Multiplied fun _ => 0)

end QuodSchemesTests.SumCheck.Released
