module

public import Demonstrandum.Theory.Opening.Composition
public import Demonstrandum.Theory.Opening.Tables

/-!
# The random oracle of a sum of two primitives at one side

The random oracle of the sum of two primitives keeps one cache, which is a pair of caches, one for
each primitive. At a query of the first primitive it is the random oracle of the first primitive at
the first cache, with the second cache untouched (`LeftPrimitive.paired`). So a program over the
first primitive, lifted to the sum and run lazily at a cache, runs as the program at the first cache
(`LeftPrimitive.checks`). The first side of a log of the sum (`leftLog`, in `Composition`) takes
an appended log to the appended sides (`LeftPrimitive.append`). `RightPrimitive.paired`,
`RightPrimitive.checks` and `RightPrimitive.append` are the same at the second primitive and its
side of the log (`rightLog`). `LeftPrimitive.checks` and `RightPrimitive.checks` are the hypothesis
on lazy runs that `advantage_trimmed` (in `Opening.Trim`) asks of the projection of caches to one
side.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {κ : Type} {other : OracleSpec.{0, 0} κ}

namespace LeftPrimitive

/-- The first side of an appended log is the appended first sides. -/
theorem append (log : QueryLog (prim + other)) (more : QueryLog (prim + other)) :
    leftLog (log ++ more) = leftLog log ++ leftLog more := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨_ | _, _⟩ <;> simp [leftLog, ih]

variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- The full step, with the unasked cache left untouched. -/
theorem paired (c : prim.QueryCache) (d : other.QueryCache) (t : ι) :
    ((prim + other).randomOracle (.inl t)).run (QueryCache.addEquiv prim other (c, d)) =
      (fun z => (z.1, QueryCache.addEquiv prim other (z.2, d))) <$>
        (prim.randomOracle t).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, QueryCache.addEquiv_apply_inl]
  cases c t with
  | some value => simp
  | none =>
    simp only [map_bind, map_pure, ← QueryCache.addEquiv_cacheQuery_inl]
    rfl

/-- A program over the first primitive, lifted to the sum and run lazily at a cache, runs as the
program at the first cache. -/
theorem checks {α : Type} (prog : OracleComp prim α) (cache : (prim + other).QueryCache) :
    Tables.lazily (liftComp prog (prim + other)) cache = Tables.lazily prog cache.fst := by
  unfold Tables.lazily
  induction prog using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind t next ih =>
    obtain ⟨⟨c, d⟩, rfl⟩ := (QueryCache.addEquiv prim other).surjective cache
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (prim + other).randomOracle
      (liftM ((prim + other).query (.inl t)) >>= fun v =>
        liftComp (next v) (prim + other))).run' _ = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, paired,
      bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1 _

end LeftPrimitive

namespace RightPrimitive

/-- The second side of an appended log is the appended second sides. -/
theorem append (log : QueryLog (prim + other)) (more : QueryLog (prim + other)) :
    rightLog (log ++ more) = rightLog log ++ rightLog more := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨_ | _, _⟩ <;> simp [rightLog, ih]

variable [DecidableEq ι] [∀ i, SampleableType (prim.Range i)]
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- The full step, with the unasked cache left untouched. -/
theorem paired (c : prim.QueryCache) (d : other.QueryCache) (t : κ) :
    ((prim + other).randomOracle (.inr t)).run (QueryCache.addEquiv prim other (c, d)) =
      (fun z => (z.1, QueryCache.addEquiv prim other (c, z.2))) <$>
        (other.randomOracle t).run d := by
  rw [randomOracle.run_eq, randomOracle.run_eq, QueryCache.addEquiv_apply_inr]
  cases d t with
  | some value => simp
  | none =>
    simp only [map_bind, map_pure, ← QueryCache.addEquiv_cacheQuery_inr]
    rfl

/-- A program over the second primitive, lifted to the sum and run lazily at a cache, runs as
the program at the second cache. -/
theorem checks {α : Type} (prog : OracleComp other α) (cache : (prim + other).QueryCache) :
    Tables.lazily (liftComp prog (prim + other)) cache = Tables.lazily prog cache.snd := by
  unfold Tables.lazily
  induction prog using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind t next ih =>
    obtain ⟨⟨c, d⟩, rfl⟩ := (QueryCache.addEquiv prim other).surjective cache
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (prim + other).randomOracle
      (liftM ((prim + other).query (.inr t)) >>= fun v =>
        liftComp (next v) (prim + other))).run' _ = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, paired,
      bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    exact ih z.1 _

end RightPrimitive

end

end Demonstrandum.Opening
