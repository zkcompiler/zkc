module

public import ZkcFormal.Transfer.Statement
public import VCVio.OracleComp.EvalDist.Sum

@[expose] public section

/-!
Two facts of probability that the bound of a bad cell rests on.

- A reader run on a uniform cell of its reach's length has the reader's own distribution over
  fresh uniform codes (`Reader.prEvent_runOn_uniform`).
- A bound of each value's probability by a multiple of another computation's gives the same
  bound of every event (`prEvent_some_le_mul`).
-/


namespace ZkcFormal.Transfer
open OracleComp OracleSpec
open scoped ENNReal

variable {C : Type} {A : Type}

/-- An event that does not read a uniform sample has the probability of the event alone. -/
theorem prEvent_const_uniformSample (α : Type) [SampleableType α] (c : Prop) :
    Pr{let _ ← $ᵗ α}[c] = Pr{let _ ← (pure () : ProbComp Unit)}[c] := by
  by_cases hc : c
  · rw [prEvent_const_of_lossless _
      ((SampleableType.prEvent_uniformSample_eq_one_iff (fun _ => True)).mpr fun _ => trivial) hc]
    simp [hc]
  · rw [prEvent_const_of_not _ hc]
    simp [hc]

/-- A first code and the rest are a cell one longer, one to one. -/
theorem bijective_cons (n : ℕ) : Function.Bijective
    (Function.uncurry fun (c : C) (rest : Fin n → C) => (Fin.cons c rest : Fin (n + 1) → C)) :=
  ⟨fun ⟨c, rest⟩ ⟨c', rest'⟩ same => by
      obtain ⟨first, others⟩ := Fin.cons_inj.mp same
      exact Prod.ext first others,
    fun u => ⟨(u 0, Fin.tail u), Fin.cons_self_tail u⟩⟩

/-- **A reader on a uniform cell.** For a reader of at most `n` reads, its run on the codes of
a uniform cell of length `n` gives each event the probability that the reader gives it over
fresh uniform codes. -/
theorem Reader.prEvent_runOn_uniform [SampleableType C] [cells : ∀ n, SampleableType (Fin n → C)]
    {n : ℕ} {r : Reader C A} (within : r.Within n) (event : Option A → Prop) :
    Pr{let u ← $ᵗ (Fin n → C)}[event (r.runOn (List.ofFn u))] =
      Pr{let out ← r.sample}[event out] := by
  induction within with
  | done n a =>
    simp only [Reader.runOn, Reader.sample]
    rw [prEvent_const_uniformSample]
    simp
  | stop n =>
    simp only [Reader.runOn, Reader.sample]
    rw [prEvent_const_uniformSample]
    simp
  | read n k each ih =>
    rw [← SampleableType.prEvent_uniformSample_pair_of_bijective (bijective_cons n)
      (fun u => event ((Reader.read k).runOn (List.ofFn u)))]
    simp only [List.ofFn_cons, Reader.runOn, Reader.sample]
    have step := prEvent_bind_congr_of_forall ($ᵗ C) (fun _ => $ᵗ (Fin n → C))
      (fun x => (k x).sample) (fun x y => event ((k x).runOn (List.ofFn y)))
      (fun _ out => event out) ih
    simpa only [prEvent_norm] using step

/-- A reader of no read is its run on no code, as a computation. -/
theorem Reader.sample_of_within_zero [SampleableType C] {r : Reader C A} (within : r.Within 0) :
    r.sample = pure (r.runOn []) := by
  cases within <;> rfl

/-- **From each value to every event.** If a computation of an optional value gives each value
at most `c` times the probability that another gives it, it gives the values of a set at most
`c` times the probability that the other gives the set. -/
theorem prEvent_some_le_mul (optional : ProbComp (Option A)) (plain : ProbComp A) (c : ℝ≥0∞)
    (each : ∀ value, Pr{let out ← optional}[out = some value] ≤
      c * Pr{let drawn ← plain}[drawn = value]) (S : A → Prop) :
    Pr{let out ← optional}[∃ value, out = some value ∧ S value] ≤
      c * Pr{let drawn ← plain}[S drawn] := by
  classical
  rw [prEvent_eq_tsum_ite, prEvent_eq_tsum_ite, tsum_option _ CompleteLattice.summable,
    ← ENNReal.tsum_mul_left]
  simp only [reduceCtorEq, false_and, exists_false, ite_false, zero_add, Option.some.injEq,
    exists_eq_left']
  refine tsum_le_tsum fun value => ?_
  split
  · exact each value
  · simp

end ZkcFormal.Transfer
