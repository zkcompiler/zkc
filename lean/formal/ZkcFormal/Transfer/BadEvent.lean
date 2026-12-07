module

public import ZkcFormal.Transfer.Replay
public import ZkcFormal.Transfer.Readers
public import ZkcFormal.Transfer.Charge

@[expose] public section

/-!
The bad event of the proof's game and the trace: a winning run against a fixed table arrives
at a coin that leaves doom, whose key is in the log.

A key is **bad** in a table when some run of the verifier against the table arrives, doomed,
at a coin with that key whose value in the table leaves doom.
-/


namespace ZkcFormal.Transfer
open Zkc.Core OracleComp OracleSpec ZkcFormal.Written ZkcFormal.ProbabilisticProcess
open scoped ENNReal

variable {V : Vocabulary} {M : Model V} {Ins : Type} {Code : Type} [Fintype Code] [Nonempty Code]
  {dec : Decoding M Code} {draws : LawDraws M} (T : KeyedTable M Ins dec) (codes : LawCodes draws)
  {Out : Type} {verifier : Ins → Program M Out} {rejected : Ins → Prop}
  {lost : Ins → Out → Prop} {heard unheard : Occurrence → ℝ≥0∞}

omit [Fintype Code] [Nonempty Code] in
/-- A reply of a step against a table is one that the judgment speaks of. -/
theorem stepOn_replied (g : CellTable T codes) (ins : Ins) (op : ROp M) (s : Feed M Code)
    {r : (RSig M).Reply op} {s' : Feed M Code}
    (stepped : stepOn T codes g ins op s = some (r, s')) : Replied op r := by
  rcases op with ⟨⟩ | ⟨kind, giver, at_, τ⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    try first | exact trivial | (simp only [stepOn] at stepped; cases stepped; done)
  · simp only [stepOn] at stepped
    cases messages : s.messages with
    | nil => rw [messages] at stepped; cases stepped
    | cons first rest =>
      obtain ⟨τ', x⟩ := first
      rw [messages] at stepped
      by_cases same : τ' = τ
      · subst same
        simp only [dite_true] at stepped
        split at stepped
        next valid => cases stepped; exact valid
        next => cases stepped
      · simp only [same, dite_false] at stepped
        cases stepped
  · simp only [stepOn] at stepped
    cases stepped
    rfl

omit [Fintype Code] [Nonempty Code] in
/-- A call that a run arrives at is a call that the process asks. -/
theorem Arrives.asks {g : CellTable T codes} {ins : Ins} {A : Type} {p : Program M A}
    {s : Feed M Code} {op : ROp M} {k : (RSig M).Reply op → Program M A} {t : Feed M Code}
    (arrives : Arrives T codes g ins p s op k t) : Asks op p := by
  induction arrives with
  | here op k s => exact .here k
  | later op k s r s' op' k' t _ _ ih => exact .later op k r ih

omit [Fintype Code] [Nonempty Code] in
/-- **A step that leaves doom.** A run against a table from a doomed process that returns an
output that is not lost arrives, doomed, at a call whose step leaves doom. (The statement names
one such call; it does not say that no earlier step left doom.) -/
theorem leaves (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    (g : CellTable T codes) (ins : Ins) (p : Program M Out) :
    ∀ (s : Feed M Code) (out : Out) (e : Feed M Code), judgment.doomed ins p →
      replay T codes g ins p s = some (.inl out, e) → ¬ lost ins out →
      ∃ op k t r t', Arrives T codes g ins p s op k t ∧ judgment.doomed ins (.call op k) ∧
        stepOn T codes g ins op t = some (r, t') ∧ ¬ judgment.doomed ins (k r) := by
  induction p with
  | done a =>
    intro s out e doomed result not
    simp only [replay, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at result
    obtain ⟨rfl, _⟩ := result
    exact absurd (judgment.ended ins a doomed) not
  | halt why =>
    intro s out e _ result
    simp [replay] at result
  | call op k ih =>
    intro s out e doomed result not
    simp only [replay] at result
    cases on : stepOn T codes g ins op s with
    | none => rw [on] at result; cases result
    | some x =>
      obtain ⟨r, s'⟩ := x
      rw [on] at result
      by_cases still : judgment.doomed ins (k r)
      · obtain ⟨op', k', t, r', t', arrives, d, stepped, left⟩ := ih r s' out e still result not
        exact ⟨op', k', t, r', t', .later op k s r s' op' k' t on arrives, d, stepped, left⟩
      · exact ⟨op, k, s, r, s', .here op k s, doomed, on, still⟩

/-- **A key is bad in a table**: some run of the verifier against the table arrives, doomed, at
a coin with this key whose value in the table leaves doom. -/
def Bad (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    (key : T.Key ⊕ PKey Ins Code draws) (g : CellTable T codes) : Prop :=
  ∃ ins messages op k t, Arrives T codes g ins (verifier ins) ⟨messages, [], 0⟩ op k t ∧
    keyOf T ins op t = some key ∧ judgment.doomed ins (.call op k) ∧
    ∃ r t', stepOn T codes g ins op t = some (r, t') ∧ ¬ judgment.doomed ins (k r)

/-- **A heard coin of reach 0 keeps doom**: it reads no code, so no key would carry its
leaving. -/
def ZeroKeeps (dec : Decoding M Code)
    (judgment : RoundByRound M verifier draws rejected lost heard unheard) : Prop :=
  ∀ ins law hearers at_ operands payload τ (k : M.Val τ → Program M Out) value,
    hearers ≠ [] → dec.reach at_.site = 0 →
    Asks (.own (.coin law) hearers at_ operands payload τ) (verifier ins) →
    judgment.doomed ins (.call (.own (.coin law) hearers at_ operands payload τ) k) →
    (dec.reader at_ law τ).runOn [] = some value → judgment.doomed ins (k value)

omit [Fintype Code] [Nonempty Code] in
/-- **A step that leaves doom has a key**, when a heard coin of reach 0 keeps doom. -/
theorem keyOf_of_leaves (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    (zero : ZeroKeeps dec judgment) (g : CellTable T codes) (ins : Ins) {op : ROp M}
    {k : (RSig M).Reply op → Program M Out} {t : Feed M Code} {r : (RSig M).Reply op}
    {t' : Feed M Code} (asks : Asks op (verifier ins))
    (doomed : judgment.doomed ins (.call op k))
    (stepped : stepOn T codes g ins op t = some (r, t')) (left : ¬ judgment.doomed ins (k r)) :
    ∃ key : T.Key ⊕ PKey Ins Code draws, keyOf T ins op t = some key := by
  by_cases coin : isCoin op = false
  · exact absurd (judgment.kept ins op k doomed coin r (stepOn_replied T codes g ins op t stepped))
      left
  · rcases op with ⟨⟩ | ⟨⟩ | ⟨⟨law⟩ | ⟨⟩, _ | ⟨⟩, at_, operands, payload, τ⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      try exact absurd rfl coin
    · cases has : draws law operands payload τ with
      | none => rw [stepOn_private_none has] at stepped; cases stepped
      | some draw => exact ⟨_, keyOf_private_some has ins t at_⟩
    · by_cases reach : dec.reach at_.site = 0
      · exfalso
        cases run : (dec.reader at_ law τ).runOn [] with
        | none =>
          simp only [stepOn, codesOn, reach, ite_true, run] at stepped
          cases stepped
        | some value =>
          simp only [stepOn, codesOn, reach, ite_true, run, Option.some.injEq,
            Prod.mk.injEq] at stepped
          obtain ⟨rfl, -⟩ := stepped
          exact left (zero ins law _ at_ operands payload τ k value (List.cons_ne_nil _ _) reach
            asks doomed run)
      · exact ⟨.inl (T.key ins t.view at_.site), by simp [keyOf, reach]⟩

omit [Fintype Code] [Nonempty Code] in
/-- **The trace.** A winning run of the proof's game against a fixed table has a bad key in its
log. -/
theorem cellGame_trace (judgment : RoundByRound M verifier draws rejected lost heard unheard)
    (zero : ZeroKeeps dec judgment) (valid : Ins → Prop)
    (adversary : OracleComp T.spec (Claim M Ins)) (g : CellTable T codes) z
    (hz : z ∈ support (fixedTableLoggedRun (cellGame T codes verifier adversary) g ∅))
    (wins : Wins valid rejected lost z.1.1) :
    ∃ key ∈ freshKeysOfLog z.1.2, Bad T codes judgment key g := by
  obtain ⟨y, hy, w, hw, rfl⟩ := of_mem_support_fixedTableLoggedRun_bind _ _ g ∅ hz
  have agrees : y.2.AgreesWithFn (QueryImpl.ofFn g) :=
    agrees_of_mem_support_fixedTableLoggedRun _ g ∅ y (fun _ _ cached => by cases cached) hy
  obtain ⟨v, hv, u, hu, rfl⟩ := of_mem_support_fixedTableLoggedRun_bind _ _ g y.2 hw
  rw [of_mem_support_fixedTableLoggedRun_pure _ g _ hu] at wins ⊢
  obtain ⟨x, hx, rfl⟩ := of_mem_support_fixedTableLoggedRun_map _ _ g y.2 hv
  obtain ⟨result, keys⟩ :=
    runFrom_onTable T codes g y.1.1.1 (verifier y.1.1.1) ⟨y.1.1.2, [], 0⟩ y.2 x agrees hx
  obtain ⟨_, rejects, out, ending, kept⟩ := wins
  simp only at rejects ending kept ⊢
  rw [result] at ending
  cases replayed : replay T codes g y.1.1.1 (verifier y.1.1.1) ⟨y.1.1.2, [], 0⟩ with
  | none => rw [replayed] at ending; cases ending
  | some pair =>
    obtain ⟨ended, e⟩ := pair
    rw [replayed] at ending
    obtain rfl : ended = .inl out := Option.some.inj ending
    obtain ⟨op, k, t, r, t', arrives, doomed, stepped, left⟩ :=
      leaves T codes judgment g y.1.1.1 (verifier y.1.1.1) _ out e
        (judgment.start y.1.1.1 rejects) replayed kept
    obtain ⟨key, keyed⟩ := keyOf_of_leaves T codes judgment zero g y.1.1.1
      (arrives.asks T codes) doomed stepped left
    refine ⟨key, ?_, y.1.1.1, y.1.1.2, op, k, t, arrives, keyed, doomed, r, t', stepped, left⟩
    rw [mem_freshKeysOfLog_append, mem_freshKeysOfLog_append]
    exact Or.inr (Or.inl (keys op k t key arrives keyed))

end ZkcFormal.Transfer
