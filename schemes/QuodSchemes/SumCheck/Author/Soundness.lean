module

public import QuodSchemes.SumCheck.Author.Circuits.Outputs
public import QuodSchemes.SumCheck.Rules

/-!
# Sum-check, a tree of products and a circuit are sound

What the functions of the text are over a field, put into the rules that are printed of the text:
evidence of each protocol, wherever the arithmetic is. A coin of sum-check errs at `d` elements of
the field at most, for a table of `d` columns, and a coin of the tree or of the layers of a circuit
at three at most. The `w` coins of the point for the outputs of a circuit stand in one block, and
each errs at one element at most.
-/

namespace QuodSchemes.SumCheck.Author

open Quod.Datum Demonstrandum Demonstrandum.Source QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (Declared Element OfRing)
open Demonstrandum.Unsized (nth)

public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} [Field (Element I)] [OfRing I]
  [Finite (Element I)] [∀ type, SampleableType (CoinOf I type)] (answers : QueryImpl (Asks I) Id)

/-- **Sum-check reduces a sum over a table to its product at a point**, but for the degree over the
size of the field at each coin. -/
noncomputable def sumCheckEvidence (d n : Nat) (table : Nat → Nat → Element I) :
    SumCheck.Evidence answers d n (fun sum => sum = total d (2 ^ n) table)
      (fun last => last.2.1 = product d n table (nth last.1))
      ((d : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  (SumCheck.sound answers d n (kept := Kept d n table) fun i below =>
    Round.sound_few answers d i _ (few_coins d n table below _)).change
    (fun _ related => (Eq.trans related (sumAt_zero _ _ _ _)).trans (total_eq d _ table).symm)
    fun _ related => (related.trans (product_eq d n table _)).trans (sumAt_last _ _ _ n).symm

/-- **`Sum` proves the relation of the text**, but for the same error. -/
noncomputable def sumEvidence (d n : Nat) :
    Sum.Evidence answers d n
      (fun claim => Adds d n (nth fun j => nth (claim.1 j), claim.2.1, ()) () = true)
      (fun _ => True) ((d : ENNReal) / (Nat.card (Element I) : ENNReal)) :=
  (Sum.sound answers d n fun claim =>
    (sumCheckEvidence answers d n (nth fun j => nth (claim.1 j))).change (fun _ known => known)
      fun _ passes => (of_decide_eq_true passes).symm).change
    (fun _ related => decide_eq_true (Eq.symm related)) fun _ known => known

/-- **A layer comes down to the next one**, whatever its values are, but for three over the size of
the field at each coin. -/
noncomputable def layerEvidence (i : Nat) (next : Nat → Element I) :
    Layer.Evidence answers i
      (fun claim => claim.2.1 = Cube.evaluate (Cube.above next i) (nth claim.1) i)
      (fun last => last.2.1 = Cube.evaluate next (nth last.1) (i + 1))
      ((3 : Nat) / (Nat.card (Element I) : ENNReal)) :=
  (Layer.sound answers i
    (validSumCheck := fun claim sum => sum = total 3 (2 ^ i) (layerTable next i (nth claim.1)))
    (validJoin := fun _ _ => Ended next i)
    (fun claim => sumCheckEvidence answers 3 i (layerTable next i (nth claim.1)))
    (fun _ _ => (Join.sound_few answers i (one_coin next i)).mono
      (ENNReal.div_le_div_right (by norm_num) _))).change
    (fun claim related => Eq.trans related (total_layerTable next i (nth claim.1)))
    fun _ held => held

/-- **`Product` proves the relation of the text**, that the output is the product of the inputs, but
for three over the size of the field at each coin. -/
noncomputable def productEvidence (n : Nat) :
    Product.Evidence answers n (fun claim => Multiplies n (nth claim.1, claim.2.1, ()) () = true)
      (fun _ => True) ((3 : Nat) / (Nat.card (Element I) : ENNReal)) :=
  (Product.sound answers n (kept := fun claim => OnLayer (nth claim.1) n)
    (fun claim i below => (layerEvidence answers i (layer (nth claim.1) n (i + 1))).change
      (fun _ related => related.trans (by rw [above_layer _ below])) fun _ held => held)
    fun claim last passes => (of_decide_eq_true passes).symm.trans
      ((evaluate_eq n _ _).trans (by rw [layer_last]))).change
    (fun claim => (onLayer_zero (F := Element I) n claim _).mp) fun _ held => held

open Circuits in
/-- **A layer of gates comes down to the layer below**, whatever the values there are, but for three
over the size of the field at each coin: a claim on what the gates compute of the values gives a
claim on the values. -/
noncomputable def gatesEvidence (w : Nat) (values : Nat → Element I) :
    Gates.Evidence answers w
      (fun claim => claim.2.1.2.1 =
        weighed (2 ^ w) (nth claim.2.1.1) (computed w (gatesOf w claim.1) values))
      (Holds values w) ((3 : Nat) / (Nat.card (Element I) : ENNReal)) :=
  (Gates.sound answers w
    (validSumCheck := fun claim sum =>
      sum = total 3 (2 ^ (2 * w + 1)) (wires w (gatesOf w claim.1) (nth claim.2.1.1) values))
    (validBelow2 := fun _ _ => Circuits.Ended values w)
    (fun claim => sumCheckEvidence answers 3 (2 * w + 1)
      (wires w (gatesOf w claim.1) (nth claim.2.1.1) values))
    (fun _ _ => (Below.sound_few answers w (Circuits.one_coin values w)).mono
      (ENNReal.div_le_div_right (by norm_num) _))).change
    (fun claim related => related.trans (total_wires w _ _ values)) fun _ held => held

open Circuits in
/-- **`OutputAt` proves the relation of the text**, that the value is that of the outputs at the
point, but for three over the size of the field at each coin. -/
noncomputable def outputAtEvidence (w n : Nat) :
    OutputAt.Evidence answers w n
      (fun claim => ComputesAt w n
        (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, claim.2.2.2.1, ()) () = true)
      (fun _ => True) ((3 : Nat) / (Nat.card (Element I) : ENNReal)) :=
  (OutputAt.sound answers w n (kept := Circuits.Kept w n) (valid := ValidAt w n)
    (fun claim i _ _ layers =>
      (gatesEvidence answers w (through w (n - i - 1) (layersOf w n layers) (nth claim.2.1))).change
        (fun _ related => related) fun output => (kept_next w n claim i _ output layers).mp)
    (fun claim _ below state layers => (kept_step w n claim below state layers).mp)
    fun claim last layers => (kept_last w n claim last layers _ _).mp).change
    (fun claim => (kept_zero (F := Element I) w n claim).mp) fun _ held => held

open Circuits in
/-- **`Output` proves the relation of the text**, that the outputs are those which the layers
compute of the inputs, but for `w + 3` over the size of the field at each block of coins. -/
noncomputable def outputEvidence (w n : Nat) :
    Output.Evidence answers w n
      (fun claim => Computes w n (layersOf w n claim.1, nth claim.2.1, nth claim.2.2.1, ()) ()
        = true)
      (fun _ => True) ((w + 3 : Nat) / (Nat.card (Element I) : ENNReal)) :=
  (Output.sound answers w n (kept := KeptAt w n)
    (validOutputAt := fun _ _ called => ComputesAt w n
      (layersOf w n called.1, nth called.2.1, nth called.2.2.1, called.2.2.2.1, ()) () = true)
    (each := (1 : Nat) / (Nat.card (Element I) : ENNReal))
    (fun claim _ below => Pick.sound_few answers _ fun spot differ =>
      keptAt_few (F := Element I) w n claim below spot differ)
    (fun claim last => (keptAt_last (F := Element I) w n claim last).mpr)
    (fun _ _ => (outputAtEvidence answers w n).mono
      (ENNReal.div_le_div_right (by exact_mod_cast Nat.le_add_left 3 w) _))
    (by
      rw [Nat.cast_one, ← mul_div_assoc, mul_one]
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_add_right w 3) _)).change
    (fun claim => (keptAt_zero (F := Element I) w n claim _).mp) fun _ held => held

end

end QuodSchemes.SumCheck.Author
