module

public import Demonstrandum.Probability
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# The law of the two readings

For every body, the strict run is equal in distribution to the total run, instrumented with
its first exit and read as a strict outcome. It is not an equality of processes: after an exit
the total run still performs the operations that follow, and the strict run does not. So the
law needs distributions, and is stated where the other operations are answered in a signature
that has them.

Consequences: the strict run returns `a` exactly as often as the total run returns `a` with
the verdict true and no exit; the strict run ends by `reject` at most as often as the total
run ends with the verdict false.
-/

namespace Demonstrandum

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

@[expose] public section

section Instrumented

variable {ι : Type} {base : OracleSpec.{0, 0} ι} {κ : Type} {out : OracleSpec.{0, 0} κ}
  (pass : QueryImpl base (OracleComp out))

/-- The first exit, recorded beside the total run: a passive state for `extendState`. -/
def recordExit {ι : Type} {base : OracleSpec.{0, 0} ι} : (t : (base + control).Domain) → Bool → (base + control).Range t → Bool →
    Option Exit → Option Exit
  | .inl _, _, _, _, e => e
  | .inr c, _, _, _, e => e.or (some c)

/-- The total handler, instrumented with the first exit. -/
def instrumentedWith : QueryImpl (base + control) (StateT (Bool × Option Exit) (OracleComp out)) :=
  (totalWith pass).extendState recordExit

end Instrumented

/-- The outcome of an instrumented total run read as a strict outcome. -/
def asStrict {α : Type} : α × Bool × Option Exit → Except Exit α
  | (a, _, none) => .ok a
  | (_, _, some e) => .error e

/-- The invariant of the instrumented total run started with the flag `true`: no exit yet means
the flag is still `true`; a first exit by `reject` means the flag is `false`. -/
def Good (s : Bool × Option Exit) : Prop :=
  (s.2 = none → s.1 = true) ∧ (s.2 = some .reject → s.1 = false)


end

public section

set_option linter.unusedSectionVars false

section Theorems


variable {ι : Type} {base : OracleSpec.{0, 0} ι} {κ : Type} {out : OracleSpec.{0, 0} κ}
  [out.UniformAnswerMeasure] (pass : QueryImpl base (OracleComp out))

@[simp] lemma instImpl_inl_run (t : ι) (s : Bool × Option Exit) :
    (instrumentedWith pass (.inl t)).run s = (fun u => (u, s)) <$> pass t := by
  simp [instrumentedWith, totalWith, passThrough, recordExit, QueryImpl.extendState_apply]

@[simp] lemma instImpl_inr_run (c : Exit) (s : Bool × Option Exit) :
    (instrumentedWith pass (.inr c)).run s =
      pure ((), ((match c with | .stop => s.1 | .reject => false), s.2.or (some c))) := by
  cases c <;> simp [instrumentedWith, totalWith, totalControl, recordExit, QueryImpl.extendState_apply]

/-- The projection of the instrumented run is the total run (the library's
`extendState_run_proj_eq`). -/
theorem inst_proj_eq {α : Type} (body : OracleComp (base + control) α) (b : Bool)
    (e : Option Exit) :
    Prod.map id Prod.fst <$> (simulateQ (instrumentedWith pass) body).run (b, e) =
      (simulateQ (totalWith pass) body).run b :=
  extendState_run_proj_eq _ _ body b e

/-- Once an exit is recorded, it stays. -/
theorem inst_exit_stays {α : Type} (body : OracleComp (base + control) α) (s : Bool × Option Exit)
    (c : Exit) (hs : s.2 = some c) :
    ∀ z ∈ support ((simulateQ (instrumentedWith pass) body).run s), z.2.2 = some c := by
  refine simulateQ_run_preserves_inv_of_query (instrumentedWith pass) (fun s => s.2 = some c) ?_ body s hs
  rintro (t | c') s' hs' y hy
  · rw [instImpl_inl_run, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact hs'
  · rw [instImpl_inr_run, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp [hs']

/-- The invariant `Good` holds at the end of every instrumented run that starts in it. -/
theorem inst_good {α : Type} (body : OracleComp (base + control) α) (s : Bool × Option Exit)
    (hs : Good s) :
    ∀ z ∈ support ((simulateQ (instrumentedWith pass) body).run s), Good z.2 := by
  refine simulateQ_run_preserves_inv_of_query (instrumentedWith pass) Good ?_ body s hs
  rintro (t | c) ⟨b, e⟩ hs' y hy
  · rw [instImpl_inl_run, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact hs'
  · rw [instImpl_inr_run, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rcases e with _ | e <;> cases c <;> simp_all [Good]

lemma strict_inl_bind {α : Type} (t : ι) (k : base.Range t → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inl t)) >>= k)).run =
      pass t >>= fun u => (simulateQ (strictWith pass) (k u)).run := by
  rw [simulateQ_query_bind]
  simp [strictWith, passThrough, ExceptT.run_bind]

lemma strict_inr_bind {α : Type} (c : Exit) (k : Unit → OracleComp (base + control) α) :
    (simulateQ (strictWith pass) (liftM ((base + control).query (.inr c)) >>= k)).run =
      pure (.error c) := by
  rw [simulateQ_query_bind]
  simp [strictWith, strictControl]

lemma inst_inl_bind {α : Type} (t : ι) (k : base.Range t → OracleComp (base + control) α)
    (s : Bool × Option Exit) :
    (simulateQ (instrumentedWith pass) (liftM ((base + control).query (.inl t)) >>= k)).run s =
      pass t >>= fun u => (simulateQ (instrumentedWith pass) (k u)).run s := by
  rw [simulateQ_query_bind, StateT.run_bind]
  simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
  rw [instImpl_inl_run, bind_map_left]

lemma inst_inr_bind {α : Type} (c : Exit) (k : Unit → OracleComp (base + control) α)
    (s : Bool × Option Exit) :
    (simulateQ (instrumentedWith pass) (liftM ((base + control).query (.inr c)) >>= k)).run s =
      (simulateQ (instrumentedWith pass) (k ())).run
        ((match c with | .stop => s.1 | .reject => false), s.2.or (some c)) := by
  rw [simulateQ_query_bind, StateT.run_bind]
  simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
  rw [instImpl_inr_run, pure_bind]

/-- After an exit, the decoded outcome is that exit, whatever follows. -/
lemma decode_inst_of_exit {α : Type} (oa : OracleComp (base + control) α)
    (s : Bool × Option Exit) (c : Exit) (hs : s.2 = some c) :
    asStrict <$> (simulateQ (instrumentedWith pass) oa).run s =ᵈ (pure (.error c) : (OracleComp out) _) := by
  have hX := inst_exit_stays pass oa s c hs
  have h1 : asStrict <$> (simulateQ (instrumentedWith pass) oa).run s =ᵈ
      (fun _ => (Except.error c : Except Exit α)) <$> (simulateQ (instrumentedWith pass) oa).run s := by
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => by
      obtain ⟨a, f, e⟩ := z
      obtain rfl : e = some c := hX _ hz
      exact EvalDistEq.rfl
  exact h1.trans (OracleComp.EvalDistEq.map_const _ _)

/-- **The equation of the two readings.** For every body, the strict run is equal in
distribution to the instrumented total run read through `asStrict`. -/
theorem strict_evalDistEq_decode_inst {α : Type} (body : OracleComp (base + control) α)
    (b : Bool) :
    (simulateQ (strictWith pass) body).run =ᵈ
      asStrict <$> (simulateQ (instrumentedWith pass) body).run (b, none) := by
  induction body using OracleComp.inductionOn generalizing b with
  | pure x => simp [asStrict]
  | query_bind t k ih =>
    rcases t with t | c
    · rw [strict_inl_bind, inst_inl_bind, map_bind]
      exact EvalDistEq.bind_right _ fun u => ih u b
    · rw [strict_inr_bind, inst_inr_bind]
      exact (decode_inst_of_exit pass (k ()) _ c rfl).symm


lemma good_init : Good (true, none) := ⟨fun _ => rfl, fun h => nomatch h⟩

/-- **Bullet 1, support form.** The strict run can return `a` exactly when the instrumented total
run can return `a` with the flag `true` and no exit (no `stop`, no `reject`). -/
theorem strict_ok_mem_support_iff {α : Type} (body : OracleComp (base + control) α) (a : α) :
    Except.ok a ∈ support (simulateQ (strictWith pass) body).run ↔
      (a, true, none) ∈ support ((simulateQ (instrumentedWith pass) body).run (true, none)) := by
  rw [OracleComp.support_eq_of_evalDistEq (strict_evalDistEq_decode_inst pass body true),
    support_map]
  constructor
  · rintro ⟨⟨a', f, e⟩, hz, hdec⟩
    rcases e with _ | e
    · obtain rfl : a' = a := by simpa [asStrict] using hdec
      obtain rfl : f = true := (inst_good pass body _ good_init _ hz).1 rfl
      exact hz
    · simp [asStrict] at hdec
  · exact fun h => ⟨_, h, rfl⟩

/-- **Bullet 1, probability form.** The strict run returns `a` with the probability that the
instrumented total run returns `a` with the flag `true` and no exit. -/
theorem prEvent_strict_ok {α : Type} (body : OracleComp (base + control) α) (a : α) :
    Pr{let r ← (simulateQ (strictWith pass) body).run}[r = .ok a] =
      Pr{let z ← (simulateQ (instrumentedWith pass) body).run (true, none)}[z = (a, true, none)] := by
  rw [(strict_evalDistEq_decode_inst pass body true).prEvent_eq, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun ⟨a', f, e⟩ hz => ?_
  have hg := inst_good pass body _ good_init _ hz
  rcases e with _ | e
  · obtain rfl : f = true := hg.1 rfl
    simp [asStrict]
  · simp [asStrict]

/-- **Bullet 1, on the total handler itself** (through the library's `extendState_run_proj_eq`):
the strict run returns `a` at most as often as the total run returns `a` with the flag `true`. -/
theorem prEvent_strict_ok_le_total {α : Type} (body : OracleComp (base + control) α) (a : α) :
    Pr{let r ← (simulateQ (strictWith pass) body).run}[r = .ok a] ≤
      Pr{let z ← (simulateQ (totalWith pass) body).run true}[z = (a, true)] := by
  rw [prEvent_strict_ok, ← inst_proj_eq pass body true none, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun z _ h => by subst h; rfl

/-- **Bullet 2, support form.** Every instrumented total run whose first exit is `reject` ends
with the flag `false`; and the strict run can end by `reject` exactly when such a run exists. -/
theorem inst_reject_flag {α : Type} (body : OracleComp (base + control) α) :
    ∀ z ∈ support ((simulateQ (instrumentedWith pass) body).run (true, none)),
      z.2.2 = some .reject → z.2.1 = false :=
  fun z hz => (inst_good pass body _ good_init z hz).2

theorem strict_reject_mem_support_iff {α : Type} (body : OracleComp (base + control) α) :
    Except.error .reject ∈ support (simulateQ (strictWith pass) body).run ↔
      ∃ z ∈ support ((simulateQ (instrumentedWith pass) body).run (true, none)),
        z.2.2 = some .reject := by
  rw [OracleComp.support_eq_of_evalDistEq (strict_evalDistEq_decode_inst pass body true),
    support_map]
  constructor
  · rintro ⟨⟨a', f, e⟩, hz, hdec⟩
    rcases e with _ | e
    · simp [asStrict] at hdec
    · exact ⟨_, hz, by simpa [asStrict] using hdec⟩
  · rintro ⟨⟨a', f, e⟩, hz, rfl⟩
    exact ⟨_, hz, rfl⟩

/-- **Bullet 2, probability form on the total handler.** The strict run ends by `reject` at most
as often as the total run ends with the flag `false`. -/
theorem prEvent_strict_reject_le_total {α : Type} (body : OracleComp (base + control) α) :
    Pr{let r ← (simulateQ (strictWith pass) body).run}[r = .error .reject] ≤
      Pr{let z ← (simulateQ (totalWith pass) body).run true}[z.2 = false] := by
  rw [(strict_evalDistEq_decode_inst pass body true).prEvent_eq, prEvent_map,
    ← inst_proj_eq pass body true none, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun ⟨a', f, e⟩ hz h => ?_
  rcases e with _ | e
  · simp [asStrict] at h
  · obtain rfl : e = .reject := by simpa [asStrict] using h
    exact inst_reject_flag pass body _ hz rfl

end Theorems



/-- **The literal pass-through.** With `pass := QueryImpl.id' base`, each handler re-issues every
other operation unchanged into `OracleComp base`; the equation holds whenever `base` has a uniform
answer measure. -/
theorem strict_evalDistEq_decode_inst_id {ι : Type} {base : OracleSpec.{0, 0} ι}
    [base.UniformAnswerMeasure] {α : Type} (body : OracleComp (base + control) α) :
    (simulateQ (strictWith (QueryImpl.id' base)) body).run =ᵈ
      asStrict <$> (simulateQ (instrumentedWith (QueryImpl.id' base)) body).run (true, none) :=
  strict_evalDistEq_decode_inst _ body true


end

end Demonstrandum
