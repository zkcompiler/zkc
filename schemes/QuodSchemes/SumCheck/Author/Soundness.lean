module

public import QuodSchemes.SumCheck.Author.Layers
public import QuodSchemes.SumCheck.Rules

/-!
# Sum-check and a tree of products are sound

What the functions of the text are over a field, put into the rules that are printed of the text:
evidence of each protocol, wherever the arithmetic is. A coin of sum-check errs at `d` elements of
the field at most, for a table of `d` columns, and a coin of the tree at three at most.
-/

namespace QuodSchemes.SumCheck.Author

open Quod.Datum Demonstrandum Demonstrandum.Source QuodSchemes.SumCheckRules
open QuodLibrary.Arithmetic (Declared Element OfRing nth)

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

end

end QuodSchemes.SumCheck.Author
