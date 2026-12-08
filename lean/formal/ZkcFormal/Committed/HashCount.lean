module

public import ZkcFormal.Committed.Statement

@[expose] public section

/-!
How often a reader's run in the committed game asks the hash: a reader that makes at most `n`
requests, each check of which asks the hash at most `m` times, asks it at most `n * m` times
(`committedRun_hashBound`). The bound on a check is asked of the openings that the reader's
requests can be (`Commitment.opened`), not of every opening of the module.
-/

namespace ZkcFormal.Committed
open ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess

variable {V : Vocabulary} {M : Model V} {Ins Out : Type} {Code : Type} {dec : Decoding M Code}

/-- A request. -/
def isRequest : ROp M → Bool
  | .own (.request _) .. => true
  | _ => false

/-- A run of a handler whose step asks at most `m` queries of `P` at a counted effect and none
at another asks at most `n * m` along every path, where at most `n` effects are counted. -/
theorem run_bounded {ι : Type} {spec : OracleSpec ι} (P : ι → Prop) [DecidablePred P]
    (h : QueryImpl (specOf (RSig M)) (GameM spec M Code)) (counts : ROp M → Bool) (m : ℕ)
    (hstep : ∀ op s, IsQueryBoundP (((h op).run s).run) P (if counts op then m else 0))
    {α : Type} {n : ℕ} {p : Program M α} (hp : CountedAtMost counts n p) (s : Feed M Code) :
    IsQueryBoundP (((simulateQ h (embed p)).run s).run) P (n * m) := by
  induction hp generalizing s with
  | done n a => simp [embed]
  | halt n w => simp [embed]
  | counted n op is k rest ih =>
      have step : simulateQ h (OracleComp.queryBind (spec := specOf (RSig M)) op
          fun reply => embed (k reply)) = h op >>= fun reply => simulateQ h (embed (k reply)) :=
        rfl
      rw [embed, step, StateT.run_bind, OptionT.run_bind]
      refine isQueryBoundP_bind_le (n := m) (m := n * m) ?_ (fun out _ => ?_)
        (by rw [Nat.succ_mul]; omega)
      · simpa [is] using hstep op s
      · rcases out with _ | ⟨reply, state⟩
        · simp []
        · simpa [Option.elimM] using ih reply state
  | other n op not k rest ih =>
      have step : simulateQ h (OracleComp.queryBind (spec := specOf (RSig M)) op
          fun reply => embed (k reply)) = h op >>= fun reply => simulateQ h (embed (k reply)) :=
        rfl
      rw [embed, step, StateT.run_bind, OptionT.run_bind]
      refine isQueryBoundP_bind_le (n := 0) (m := n * m) ?_ (fun out _ => ?_) (by omega)
      · simpa [not] using hstep op s
      · rcases out with _ | ⟨reply, state⟩
        · simp []
        · simpa [Option.elimM] using ih reply state
  | more le _ ih => exact (ih s).mono (Nat.mul_le_mul_right m le)

variable (T : KeyedTable M Ins dec) (S : Commitment M)

/-- A computation over the hash alone asks the hash, in the committed game, as often as it
asks at all. -/
theorem hashed_bound {A : Type} (oa : OracleComp (S.Query →ₒ S.Reply) A) (m : ℕ)
    (bound : IsTotalQueryBound oa m) :
    IsQueryBoundP (hashed T S oa) (isHashQuery ·) m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure a => simp [hashed]
  | query_bind q k ih =>
    rw [isTotalQueryBound_query_bind_iff] at bound
    have unfolded : hashed T S (liftM ((S.Query →ₒ S.Reply).query q) >>= k) =
        liftM ((cspec T S).query (.inr (.inr q))) >>= fun u => hashed T S (k u) := by
      simp [hashed]
    rw [unfolded, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inr bound.1, fun u => ih u _ (bound.2 u)⟩

/-- A uniform choice asks no hash. -/
theorem liftComp_noHash {α : Type} (draw : ProbComp α) :
    IsQueryBoundP (liftComp draw (cspec T S)) (isHashQuery ·) 0 := by
  refine IsQueryBoundP.of_imp (p' := fun t => t.isRight) ?_ (isQueryBoundP_liftM_isRight draw)
  intro t ht
  rcases t with _ | _ | _ <;> simp_all [isHashQuery]

/-- **A step of the committed game asks the hash at a request only**, and there as often as the
request's check does. -/
theorem committedStep_hashBound (draws : LawDraws M) (m : ℕ)
    (checks : ∀ service operands payload opening,
      S.opened service operands payload = some opening → IsTotalQueryBound (S.check opening) m)
    (ins : Ins) (op : ROp M) (s : Feed M Code) :
    IsQueryBoundP (committedStep T S draws ins op s) (isHashQuery ·)
      (if isRequest op then m else 0) := by
  cases op with
  | give => simp [committedStep, step]
  | get kind giver at_ τ =>
      simp only [committedStep, step, isRequest]
      split
      · simp
      · split
        · split <;> simp
        · simp
  | own kind hearers at_ operands payload τ =>
      cases kind with
      | coin law =>
          cases hearers with
          | nil =>
              simp only [committedStep, step, isRequest, committedArms]
              simp only [Bool.false_eq_true, ite_false, isQueryBoundP_map_iff]
              split
              · rw [isQueryBoundP_map_iff]; exact liftComp_noHash T S _
              · simp
          | cons h rest =>
              simp only [committedStep, step, isRequest, committedArms, codesAt]
              simp only [Bool.false_eq_true, ite_false]
              refine isQueryBoundP_bind_zero _ _ ?_ fun codes => ?_
              · split
                · simp
                · rw [isQueryBoundP_map_iff]
                  exact (isQueryBoundP_query_iff (spec := cspec T S)
                    (p := fun x => isHashQuery x = true)
                    (Sum.inr (Sum.inl (T.key ins s.view at_.site))) 0).2 fun h => by cases h
              · split <;> simp
      | request service =>
          simp only [committedStep, isRequest]
          split
          next opening unit isOpening _ =>
            exact isQueryBoundP_bind_le (n := m) (m := 0)
              (hashed_bound T S _ m (checks _ _ _ _ isOpening)) (fun _ _ => by simp) (by simp)
          · simp
  | hear => simp [committedStep, step]
  | begin => simp [committedStep, step]
  | settle => simp [committedStep, step]

/-- **The reader's run in the committed game asks the hash at most `n * m` times**, where the
reader makes at most `n` requests and a check that a request can be asks at most `m` times. -/
theorem committedRun_hashBound (draws : LawDraws M) (reader : Ins → Program M Out) (n m : ℕ)
    (checks : ∀ service operands payload opening,
      S.opened service operands payload = some opening → IsTotalQueryBound (S.check opening) m)
    (ins : Ins) (requests : CountedAtMost isRequest n (reader ins))
    (messages : List ((τ : V.Ty) × M.Val τ)) :
    IsQueryBoundP (committedRun T S draws reader ins messages) (isHashQuery ·) (n * m) := by
  rw [committedRun, isQueryBoundP_map_iff]
  exact run_bounded _ ⟨fun op s => OptionT.mk (committedStep T S draws ins op s)⟩ isRequest m
    (fun op s => by exact committedStep_hashBound T S draws m checks ins op s) requests _

end ZkcFormal.Committed
