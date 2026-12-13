module

public import Demonstrandum.Theory.Interaction
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
# Sampling the only coin in a block

Any hearing with one coin per block can use this drawing. The argument
for its probability ratio does not depend on the protocol or its field.
-/

namespace Demonstrandum.Drawing

open OracleSpec OracleComp

@[expose] public section

/-- The drawing of a model whose blocks have one coin: the seed of a cell is the first coin of
a block, and a later coin of the same block has no draw. Within the ratio one at every hearing
process that stands at a coin: a block of one coin is drawn as a uniform coin, and a block of
more coins is a rejection, which adds nothing. It is a drawing of any type of coin that can
be sampled. -/
noncomputable def oneCoin (F : Type) [SampleableType F] : Drawing Unit (fun _ => F) where
  Seed := F
  draw := fun index _ seed => if index = 0 then some seed else none
  ratio := 1
  within := fun hearing starts event => by
    cases hearing with
    | coin type next =>
      cases type
      rw [one_mul, ← bind_pure ($ᵗ F), Hearing.block]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun value => ?_
      classical
      rw [prEvent_pure]
      split_ifs with drawn
      · obtain ⟨coins, after, found, held⟩ := drawn
        cases next_is : next value <;> simp_all [Hearing.blockFrom, Hearing.block]
      · exact zero_le
    | done _ | reject | hear _ => simp [Hearing.atCoin] at starts

end

end Demonstrandum.Drawing
