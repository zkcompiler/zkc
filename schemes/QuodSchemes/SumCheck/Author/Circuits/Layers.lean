module

public import QuodSchemes.SumCheck.Author.Circuits.Gates

/-!
# The functions of the layers of a circuit over a field

What the layers of the text compute is what a reader's layers compute (`through_fold`), so the
relation of the text is the one in a reader's words (`computesAt_iff`). Between two rounds the
protocol keeps a claim on the values that the layers which are left compute of the inputs (`Kept`).
The first claim is the relation of the text (`kept_zero`), the claim on a round's layer is what is
kept (`kept_step`), and the last check is what is kept at the end (`kept_last`). The prover of the
text holds the values of the layers (`below_eq`), so what is kept passes. No interpretation and no
description stands here.
-/

namespace QuodSchemes.SumCheck.Author.Circuits

open Demonstrandum.Unsized QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (nth)
open Finset (range)

@[expose] public section

variable {F : Type} [Field F]

/-- The layers of gates of a claim, from the inputs up. -/
abbrev Layers (F : Type) (w n : Nat) : Type :=
  Fin n → Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit

/-- A claim of `CircuitAt`: the layers, the inputs, a point and the value of the outputs there. -/
abbrev CircuitAtClaim (F : Type) (w n : Nat) : Type :=
  Layers F w n × (Fin (2 ^ w) → F) × (Fin w → F) × F × Unit

/-- A claim on a layer: a weight for each value and the weighted sum. -/
abbrev Form (F : Type) (w : Nat) : Type := (Fin (2 ^ w) → F) × F × Unit

/-- A claim on a layer of gates: the gates, and the claim on what they compute. -/
abbrev GatesClaim (F : Type) (w : Nat) : Type :=
  (Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit) × Form F w × Unit

variable (w n : Nat)

/-- The layers of a claim, as the functions of the text take them. -/
abbrev layersOf (layers : Layers F w n) : Nat → Nat → Gate F :=
  nth fun j => nth fun k => ((layers j k).1, nth (layers j k).2.1, nth (layers j k).2.2.1, ())

/-- A layer above is what its gates compute of the layer below. -/
theorem through_succ (m : Nat) (circuit : Nat → Nat → Gate F) (inputs : Nat → F) :
    through w (m + 1) circuit inputs = computed w (circuit m) (through w m circuit inputs) :=
  rfl

/-! ## In a reader's words -/

/-- **The weight of a place at a point is the product over its digits**: the coordinate where the
digit is one, and one less the coordinate where it is zero. -/
theorem weights_bits (place : Nat → F) : ∀ (m : Nat) {j : Nat}, j < 2 ^ m →
    Cube.weights place m j = ∏ i ∈ range m, if j.testBit i then place i else 1 - place i
  | 0, _, _ => by simp [Cube.weights]
  | m + 1, j, below => by
    rw [Finset.prod_range_succ]
    by_cases low : j < 2 ^ m
    · rw [Cube.weights_low place low, weights_bits place m low, Nat.testBit_lt_two_pow low]
      simp
    · have less : j - 2 ^ m < 2 ^ m := by rw [pow_succ] at below; omega
      have high : j = 2 ^ m * 1 + (j - 2 ^ m) := by omega
      have digits := Nat.testBit_two_pow_mul_add 1 less
      rw [← high] at digits
      rw [show j = 2 ^ m + (j - 2 ^ m) by omega, Cube.weights_high, weights_bits place m less,
        ← show j = 2 ^ m + (j - 2 ^ m) by omega, digits m]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.testBit_one_zero]
      exact congrArg (· * place m) (Finset.prod_congr rfl fun i inside => by
        simp only [digits i, Finset.mem_range.mp inside, ↓reduceIte])

/-- **The value at a point is the extension**, of a column that has the values and a place that has
the coordinates. -/
theorem evaluate_extension {column place : Nat → F} {values : Fin (2 ^ w) → F}
    {point : Fin w → F} (same : ∀ j : Fin (2 ^ w), column j = values j)
    (places : ∀ i : Fin w, place i = point i) :
    Cube.evaluate column place w = extension w values point := by
  rw [Cube.evaluate, Finset.sum_range, extension]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weights_bits place w j.isLt, Finset.prod_range, same]
  exact congrArg (· * values j) (Finset.prod_congr rfl fun i _ => by rw [places])

/-- **What the gates of the text compute is what a reader's layer computes.** -/
theorem computed_gateValues (gates : Fin (2 ^ w) → F × (Fin w → F) × (Fin w → F) × Unit)
    {below : Nat → F} {values : Fin (2 ^ w) → F} (same : ∀ j : Fin (2 ^ w), below j = values j)
    (gate : Fin (2 ^ w)) :
    computed w (gatesOf w gates) below gate = gateValues w gates values gate := by
  have read : gatesOf w gates gate =
      ((gates gate).1, nth (gates gate).2.1, nth (gates gate).2.2.1, ()) := by simp [nth]
  rw [computed_eq, Cube.gate, gateValues, read,
    evaluate_extension w (place := nth (gates gate).2.1) (point := (gates gate).2.1) same
      (fun i => by simp [nth]),
    evaluate_extension w (place := nth (gates gate).2.2.1) (point := (gates gate).2.2.1) same
      (fun i => by simp [nth])]

/-- **The layers of the text compute what a reader's layers compute**, one after the other. -/
theorem through_fold (layers : Layers F w n) (inputs : Fin (2 ^ w) → F) :
    ∀ (m : Nat) (inside : m ≤ n) (j : Fin (2 ^ w)),
      through w m (layersOf w n layers) (nth inputs) j =
        Fin.foldl m (fun values i => gateValues w (layers (Fin.castLE inside i)) values) inputs j
  | 0, _, j => by
    show nth inputs j = _
    simp [nth]
  | m + 1, inside, j => by
    have layer : layersOf w n layers m = gatesOf w (layers ⟨m, inside⟩) := by
      simp [nth, show m < n from inside]
    rw [through_succ, Fin.foldl_succ_last, layer]
    exact computed_gateValues w _
      (fun j => through_fold layers inputs m (Nat.le_of_succ_le inside) j) j

/-- **The relation of `CircuitAt` in the text is the one in a reader's words.** -/
theorem computesAt_iff [DecidableEq F] (claim : CircuitAtClaim F w n) (known : Unit) :
    ComputesAt w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ()) ()
        = true ↔ CircuitAt.Related w n claim known := by
  rw [ComputesAt, decide_eq_true_iff, evaluate_eq, CircuitAt.Related, outputs,
    evaluate_extension w (place := nth claim.2.2.1) (point := claim.2.2.1)
      (fun j => through_fold w n claim.1 claim.2.1 n le_rfl j) (fun i => by simp [nth])]
  exact Iff.rfl

/-! ## What is kept between two rounds -/

/-- **What is kept at a round**: the carried claim holds of the values that the layers which are
left compute of the inputs. The layers are those of the carried list. -/
def Kept (claim : CircuitAtClaim F w n) (i : Nat) (state : Form F w) (layers : Layers F w n) :
    Prop :=
  Holds (through w (n - i) (layersOf w n layers) (nth claim.2.1)) w state

/-- What the claim on the layer of a round says: its sum is the weighted sum of what its gates
compute of the values below. -/
def ValidAt (claim : CircuitAtClaim F w n) (i : Nat) (_state : Form F w) (layers : Layers F w n)
    (called : GatesClaim F w) : Prop :=
  called.2.1.2.1 = weighed (2 ^ w) (nth called.2.1.1)
    (computed w (gatesOf w called.1) (through w (n - i - 1) (layersOf w n layers) (nth claim.2.1)))

/-- The list that the loop carries is the list. -/
theorem carried_same (i m : Nat) (layers : Layers F w n) :
    (fun (j : Fin n) (k : Fin (2 ^ w)) =>
      ((carried w i m (layersOf w n layers) j k).1,
        (fun l : Fin w => (carried w i m (layersOf w n layers) j k).2.1 l),
        (fun l : Fin w => (carried w i m (layersOf w n layers) j k).2.2.1 l), ())) = layers := by
  funext j k
  simp [carried, nth]

/-- The layer that a round reads is the layer of the list. -/
theorem layer_same {m : Nat} (inside : m < n) (layers : Layers F w n) :
    gatesOf w (fun j : Fin (2 ^ w) => ((layersOf w n layers m j).1,
      (fun k : Fin w => (layersOf w n layers m j).2.1 k),
      (fun k : Fin w => (layersOf w n layers m j).2.2.1 k), ())) = layersOf w n layers m := by
  have same : (fun j : Fin (2 ^ w) => ((layersOf w n layers m j).1,
      (fun k : Fin w => (layersOf w n layers m j).2.1 k),
      (fun k : Fin w => (layersOf w n layers m j).2.2.1 k), ())) = layers ⟨m, inside⟩ := by
    funext j
    simp [nth, inside]
  rw [same]
  simp [nth, inside]

/-- **The first claim is the relation of the text.** -/
theorem kept_zero [DecidableEq F] (claim : CircuitAtClaim F w n) :
    Kept w n claim 0 ((fun j : Fin (2 ^ w) => weights w (nth claim.2.2.1) j), claim.2.2.2.1, ())
        claim.1 ↔
      ComputesAt w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ()) ()
        = true := by
  rw [Kept, Holds, ComputesAt, decide_eq_true_iff, Nat.sub_zero, weighed_nth, weighed_eq,
    evaluate_eq, Cube.evaluate, weights_eq]
  exact eq_comm

/-- **What holds after the layer of a round is what is kept at the next.** -/
theorem kept_next (claim : CircuitAtClaim F w n) (i m : Nat) (output : Form F w)
    (layers : Layers F w n) :
    Kept w n claim (i + 1) output (fun (j : Fin n) (k : Fin (2 ^ w)) =>
        ((carried w i m (layersOf w n layers) j k).1,
          (fun l : Fin w => (carried w i m (layersOf w n layers) j k).2.1 l),
          (fun l : Fin w => (carried w i m (layersOf w n layers) j k).2.2.1 l), ())) ↔
      Holds (through w (n - i - 1) (layersOf w n layers) (nth claim.2.1)) w output := by
  rw [carried_same]
  exact Iff.rfl

/-- **The claim on a round's layer is what is kept**: the layer that the round reads computes the
values of this round from those of the next. -/
theorem kept_step (claim : CircuitAtClaim F w n) {i : Nat} (below : i < n) (state : Form F w)
    (layers : Layers F w n) :
    ValidAt w n claim i state layers
        ((fun j : Fin (2 ^ w) => ((layersOf w n layers (n - i - 1) j).1,
          (fun k : Fin w => (layersOf w n layers (n - i - 1) j).2.1 k),
          (fun k : Fin w => (layersOf w n layers (n - i - 1) j).2.2.1 k), ())), state, ()) ↔
      Kept w n claim i state layers := by
  rw [ValidAt, layer_same w n (by omega), Kept, Holds, show n - i = n - i - 1 + 1 by omega,
    through_succ, Nat.add_sub_cancel]

/-- **The last check is what is kept at the end**: no layer is left, and the values are the
inputs. -/
theorem kept_last [DecidableEq F] (claim : CircuitAtClaim F w n) (last : Form F w)
    (layers : Layers F w n) (circuit : Nat → Nat → Gate F) (point : Nat → F) :
    OutputAt.check w n (circuit, nth claim.2.1, point, claim.2.2.2.1, ())
      (nth last.1, last.2.1, ()) = true ↔ Kept w n claim n last layers := by
  rw [Kept, Holds, Nat.sub_self, OutputAt.check, decide_eq_true_iff]
  exact eq_comm

/-! ## The values that the prover holds -/

/-- **The layers that the prover of the text keeps**: at the round `i` the values below the layer
that the round reads, which the layers under it compute of the inputs. -/
theorem below_eq (circuit : Nat → Nat → Gate F) (inputs : Nat → F) {i : Nat} (inside : i < n) :
    below w n circuit inputs i = through w (n - i - 1) circuit inputs := by
  have key := stateAt_eq (step := fun k (s : (Nat → F) × (Nat → Nat → F) × Unit) =>
      (computed w (circuit k) s.1, (fun j => if j < 1 then s.1 else s.2.1 (j - 1)), ()))
    (first := (inputs, (fun _ => inputs), ()))
    (fun count => (through w count circuit inputs,
      (fun j => if j < count then through w (count - 1 - j) circuit inputs else inputs), ()))
    rfl (fun done => Prod.ext rfl (Prod.ext (funext fun j => by
      show (if j < done + 1 then through w (done + 1 - 1 - j) circuit inputs else inputs) =
        if j < 1 then through w done circuit inputs
        else if j - 1 < done then through w (done - 1 - (j - 1)) circuit inputs else inputs
      split_ifs <;> first | rfl | exact congrArg (through w · circuit inputs) (by omega) | omega)
      rfl)) n
  rw [below, key]
  simp only [inside, ↓reduceIte]
  exact congrArg (through w · circuit inputs) (by omega)

end

end QuodSchemes.SumCheck.Author.Circuits
