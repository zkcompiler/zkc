module

public import ZkcFormal.Committed.CheckedGame
public import VCVio.OracleComp.EvalDist.Measure

@[expose] public section

/-!
The lazy oracle that samples, and the cache over an oracle whose answers are uniform, give one
distribution.

The games of this package run a computation with a hash under the lazy oracle that samples a
fresh reply (`OracleSpec.randomOracle`, a `ProbComp`). The library's bounds for a hash run it
under a cache over the oracle itself (`OracleSpec.cachingOracle`), with the measure of an oracle
whose answers are uniform. From any cache the two runs have one distribution
(`evalDist_randomOracle_bind`), so an event has one probability in both
(`prEvent_randomOracle_eq_cachingOracle`).
-/

namespace ZkcFormal.Committed
open OracleComp OracleSpec

section Overlay
variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)] [UniformAnswerMeasure spec] {A B : Type}

/-- **One distribution, before any continuations of one distribution.** -/
theorem evalDist_randomOracle_bind [MeasurableSpace B] (oa : OracleComp spec A) :
    ∀ (cache : spec.QueryCache) (g : A × spec.QueryCache → ProbComp B)
      (f : A × spec.QueryCache → OracleComp spec B), (∀ x, 𝒟[g x] = 𝒟[f x]) →
      𝒟[(simulateQ spec.randomOracle oa).run cache >>= g] =
        𝒟[(simulateQ spec.cachingOracle oa).run cache >>= f] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro cache g f same
    simpa using same (a, cache)
  | query_bind t k ih =>
    intro cache g f same
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    cases hit : cache t with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hit,
        cachingOracle.eq_withCaching, QueryImpl.withCaching_run_some _ hit, pure_bind, pure_bind]
      exact ih v cache g f same
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hit,
        cachingOracle.eq_withCaching, QueryImpl.withCaching_run_none _ hit, bind_map_left,
        bind_map_left]
      let : MeasurableSpace (spec.Range t) := ⊤
      exact evalDist_bind_eq_query_bind_of_uniform t _ SampleableType.evalDist_uniformSample _ _
        fun u => ih u _ g f same

/-- **An event of a run has one probability** under the lazy oracle that samples and under the
cache over the oracle with uniform answers. -/
theorem prEvent_randomOracle_eq_cachingOracle (oa : OracleComp spec A)
    (cache : spec.QueryCache) (p : A × spec.QueryCache → Prop) :
    Pr{let r ← (simulateQ spec.randomOracle oa).run cache}[p r] =
      Pr{let r ← (simulateQ spec.cachingOracle oa).run cache}[p r] := by
  have same := evalDist_randomOracle_bind (B := Prop) oa cache (fun x => pure (p x))
    (fun x => pure (p x)) (fun x => by simp)
  simp only [prEvent, bind_pure_comp] at same ⊢
  rw [same]

end Overlay

end ZkcFormal.Committed
