module

public import QuodSchemes.SumCheck.Author.Completeness
public import QuodSchemes.SumCheck.Author.Soundness
public import QuodSchemes.SumCheck.SpokenRecords

/-!
# What the records of sum-check are given

For each record of the text that its relation is the one in a reader's words, that some claim has a
witness and some has none, evidence of its protocol, and that its provers pass. The published
statements take these by their names.
-/

namespace QuodSchemes.SumCheck.Author

open QuodLibrary.Arithmetic QuodSchemes.SumCheckRules

public section

/-- `Table`, with a chance of the degree over the size of the field at each coin. A table of zeros
with one more than its sum has no witness. -/
noncomputable def Table.soundness (d n : Nat) :
    Table.Soundness Primes.p25519 d n (Table.Related d n) d where
  same := adds_iff d n
  unrelated := ⟨(fun _ _ => 0, (∑ _row : Fin (2 ^ n), ∏ _column : Fin d, 0) + 1, ()),
    fun _ same => one_ne_zero (add_eq_left.mp same)⟩
  proof answers := sumEvidence answers d n

/-- `Table`: a table of zeros with its sum has a witness. -/
theorem Table.completeness (d n : Nat) :
    Table.Completeness Primes.p25519 d n (Table.Related d n) where
  same := adds_iff d n
  related := ⟨(fun _ _ => 0, ∑ _row : Fin (2 ^ n), ∏ _column : Fin d, 0, ()), (), rfl⟩
  proof answers claim related := (sum_passes d n claim related).spoken answers

/-- `Tree`, with a chance of three over the size of the field at each coin. Inputs of ones with the
output zero have no witness. -/
noncomputable def Tree.soundness (n : Nat) :
    Tree.Soundness Primes.p25519 n (Tree.Related n) 3 where
  same := multiplies_iff n
  unrelated := ⟨(fun _ => 1, 0, ()), fun _ same =>
    one_ne_zero (Finset.prod_const_one.symm.trans same)⟩
  proof answers := productEvidence answers n

/-- `Tree`: ones with their product have a witness. -/
theorem Tree.completeness (n : Nat) : Tree.Completeness Primes.p25519 n (Tree.Related n) where
  same := multiplies_iff n
  related := ⟨(fun _ => 1, ∏ _input : Fin (2 ^ n), 1, ()), (), rfl⟩
  proof answers claim related := (product_passes n claim related).spoken answers

/-- Layers of gates that add the first value below to itself. -/
def doubling (w n : Nat) : Circuits.Layers (ZMod Primes.p25519) w n :=
  fun _ _ => (0, fun _ => 0, fun _ => 0, ())

/-- `CircuitAt`, with a chance of three over the size of the field at each coin. A claim with one
more than the value of the outputs at its point has no witness. -/
noncomputable def CircuitAt.soundness (w n : Nat) :
    CircuitAt.Soundness Primes.p25519 w n (CircuitAt.Related w n) 3 where
  same := Circuits.computesAt_iff w n
  unrelated := ⟨(doubling w n, fun _ => 0, fun _ => 0,
      extension w (outputs w n (doubling w n) fun _ => 0) (fun _ => 0) + 1, ()),
    fun _ same => one_ne_zero (add_eq_left.mp (Eq.symm same))⟩
  proof answers := outputAtEvidence answers w n

/-- `CircuitAt`: the value of the outputs of a circuit at a point has a witness. -/
theorem CircuitAt.completeness (w n : Nat) :
    CircuitAt.Completeness Primes.p25519 w n (CircuitAt.Related w n) where
  same := Circuits.computesAt_iff w n
  related := ⟨(doubling w n, fun _ => 0, fun _ => 0,
    extension w (outputs w n (doubling w n) fun _ => 0) fun _ => 0, ()), (), rfl⟩
  proof answers claim related := (outputAt_passes w n claim related).spoken answers

/-- `Circuit`, with a chance of `w + 3` over the size of the field at each block of coins. A claim
with one more than each output of its circuit has no witness. -/
noncomputable def Circuit.soundness (w n : Nat) :
    Circuit.Soundness Primes.p25519 w n (Circuit.Related w n) (w + 3) where
  same := Circuits.computes_iff w n
  unrelated := ⟨(doubling w n, fun _ => 0,
      fun output => outputs w n (doubling w n) (fun _ => 0) output + 1, ()),
    fun _ same => one_ne_zero
      (add_eq_left.mp (congrFun same ⟨0, Nat.two_pow_pos w⟩).symm)⟩
  proof answers := outputEvidence answers w n

/-- `Circuit`: the outputs of a circuit at its inputs have a witness. -/
theorem Circuit.completeness (w n : Nat) :
    Circuit.Completeness Primes.p25519 w n (Circuit.Related w n) where
  same := Circuits.computes_iff w n
  related := ⟨(doubling w n, fun _ => 0, outputs w n (doubling w n) fun _ => 0, ()), (), rfl⟩
  proof answers claim related := (output_passes w n claim related).spoken answers

end

end QuodSchemes.SumCheck.Author
