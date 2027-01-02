module

public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Source.Unsized.Speaking.Nodes

/-!
# A speaking group whose samples are drawn

What answers the operations of a group's own gives each sample a value (`Answering`). Here is the
one that draws it, uniformly and apart from every other, and that answers nothing else (`drawing`).

A run that passes a hearing there, with no error, passes it at every tape of samples
(`FailsAtMost.at_tape`), since drawing can give each value that the tape has. So what a proof of
completeness is asked of a program at every tape follows from what its roles pass whatever the
values of their samples are.
-/

namespace Demonstrandum.Source.Law

open Quod.Datum OracleSpec OracleComp

section Own

variable {Message CoinType : Type} {Coin : CoinType → Type} {ι : Type} {own : OracleSpec.{0, 0} ι}
  {α : Type}

/-- A coin is awaited alike whatever answers the operations of the speaker's own. -/
theorem said_awaited (first second : QueryImpl own (OptionT ProbComp))
    (source : (type : CoinType) → OptionT ProbComp (Coin type)) (type : CoinType)
    (start : Path Message CoinType Coin) :
    Speaking.said first (fun _ => source) (liftM ((wireSpec Message Coin + own).query
        (.inl (.coin type)))) start =
      Speaking.said second (fun _ => source) (liftM ((wireSpec Message Coin + own).query
        (.inl (.coin type)))) start := by
  rw [← bind_pure (liftM _), Speaking.said_coin, Speaking.said_coin]
  rfl

/-- What follows one value that an operation may be answered with is among what follows it. -/
theorem said_replied {answer : QueryImpl own (OptionT ProbComp)}
    {source : (type : CoinType) → OptionT ProbComp (Coin type)} {asked : ι}
    {next : own.Range asked → Speaking own Message Coin α} {start : Path Message CoinType Coin}
    {reply : own.Range asked} (answered : some reply ∈ support (answer asked).run) :
    support (Speaking.said answer (fun _ => source) (next reply) start).run ⊆
      support (Speaking.said answer (fun _ => source)
        (liftM ((wireSpec Message Coin + own).query (.inr asked)) >>= next) start).run := by
  rw [Speaking.said_own, OptionT.run_bind]
  simp only [Option.elimM, support_bind]
  exact Set.subset_iUnion₂_of_subset (some reply) answered subset_rfl

/-- The uniform source gives every value of a type. -/
theorem some_mem_uniformly [∀ type, SampleableType (Coin type)] {type : CoinType}
    (value : Coin type) : some value ∈ support (uniformly (Coin := Coin) type).run := by
  simp [uniformly, OptionT.run_lift]

/-- And it always gives one. -/
theorem none_notMem_uniformly [∀ type, SampleableType (Coin type)] (type : CoinType) :
    none ∉ support (uniformly (Coin := Coin) type).run := by
  simp [uniformly, OptionT.run_lift]

end Own

variable {v : Vocabulary} (I : Interpretation v) [∀ type, SampleableType (CoinOf I type)]

/-- A sample drawn uniformly and apart from every other, and no answer to another operation. -/
@[expose] public noncomputable def drawn : QueryImpl (signature I) (OptionT ProbComp) :=
  ⟨fun
    | .inl operation =>
      if coin : operation.declaration.key = Core.sample.key ∧
          GroundTy.isCoin v.coinType operation.reply = true then
        (uniformly (Coin := CoinOf I) ⟨operation.reply, coin.2⟩ :
          OptionT ProbComp (CoinOf I ⟨operation.reply, coin.2⟩))
      else OptionT.mk (pure none)
    | .inr _ => OptionT.mk (pure none)⟩

variable {I}

theorem drawn_sample (operation : Operation I)
    (samples : operation.declaration.key = Core.sample.key)
    (coin : GroundTy.isCoin v.coinType operation.reply = true) :
    drawn I (.inl operation) = (uniformly (Coin := CoinOf I) ⟨operation.reply, coin⟩ :
      OptionT ProbComp (CoinOf I ⟨operation.reply, coin⟩)) :=
  dite_eq_left ⟨samples, coin⟩

theorem drawn_other (operation : Operation I)
    (other : operation.declaration.key ≠ Core.sample.key) :
    drawn I (.inl operation) = OptionT.mk (pure none) :=
  dite_eq_right fun both => other both.1

variable (I) in
/-- **What draws every sample**, and answers no other operation. -/
@[expose] public noncomputable def drawing : Answering I where
  handler := drawn I
  samples operation key := by
    rw [drawn_sample operation key (sample_isCoin operation key)]
    exact none_notMem_uniformly (Coin := CoinOf I) _

/-- What is said of an operation that is no sample is the same where samples are drawn as where
nothing is answered. -/
theorem said_other (asked : (signature I).Domain)
    (other : ∀ operation : Operation I, asked = .inl operation →
      operation.declaration.key ≠ Core.sample.key)
    (start : Path (Val I.carrier) (CoinTypeOf v) (CoinOf I)) :
    Speaking.said (fixedly ⟨fun _ => none⟩) (fun _ => uniformly) (classify I asked) start =
      Speaking.said (drawn I) (fun _ => uniformly) (classify I asked) start := by
  have left (which : Ending) : Speaking.said (fixedly ⟨fun _ => none⟩) (fun _ => uniformly)
      (leave I which : LineSpeaking I ((signature I).Range asked)) start =
        Speaking.said (drawn I) (fun _ => uniformly) (leave I which) start := by
    unfold leave
    rw [Speaking.said_own, Speaking.said_own]
    rfl
  cases asked with
  | inl operation =>
    have silent := drawn_other operation (other operation rfl)
    by_cases sends : operation.declaration.key = Core.send.key
    · simp only [classify, sends, ite_true]
      split
      · rw [Speaking.said_say, Speaking.said_say]
        rfl
      · exact left _
    by_cases hears : operation.declaration.key = Core.getCoin.key
    · by_cases coin : GroundTy.isCoin v.coinType operation.reply = true
      · rw [classify_getCoin operation hears coin]
        exact said_awaited _ _ _ _ _
      · have leaves : classify I (.inl operation) = leave I .reject := by
          simp only [classify, hears, show (Core.getCoin.key = Core.send.key) = False from
            eq_false (by decide), ite_false, ite_true]
          exact dite_eq_right coin
        rw [leaves]
        exact left _
    · rw [show classify I (.inl operation) = liftM ((wireSpec (Val I.carrier) (CoinOf I) +
          signature I).query (.inr (.inl operation))) by
            simp only [classify, sends, hears, ite_false],
        ← bind_pure (liftM _), Speaking.said_own, Speaking.said_own, silent]
      rfl
  | inr which =>
    rw [show classify I (.inr which) = liftM ((wireSpec (Val I.carrier) (CoinOf I) +
      signature I).query (.inr (.inr which))) from rfl, ← bind_pure (liftM _), Speaking.said_own,
      Speaking.said_own]
    rfl

omit [∀ type, SampleableType (CoinOf I type)] in
theorem simulate_query {asked : (signature I).Domain} {α : Type}
    (next : (signature I).Range asked → Process I α) :
    simulateQ (classify I) (liftM ((signature I).query asked) >>= next) =
      classify I asked >>= fun reply => simulateQ (classify I) (next reply) := by
  rw [simulateQ_bind]
  exact congrArg (· >>= _) ((simulateQ_query (classify I) _).trans (id_map _))

/-- **What a program ends at, at a tape, it can end at where its samples are drawn.** -/
theorem tape_mem {α : Type} (process : Process I α) (tape : Tape I)
    (start : Path (Val I.carrier) (CoinTypeOf v) (CoinOf I)) :
    support (Speaking.said (fixedly ⟨fun _ => none⟩) (fun _ => uniformly)
        (simulateQ (classify I) (resolved I tape process)) start).run ⊆
      support (Speaking.said (drawn I) (fun _ => uniformly)
        (simulateQ (classify I) process) start).run := by
  induction process using OracleComp.inductionOn generalizing tape start with
  | pure value => simp [Speaking.said]
  | query_bind asked next ih =>
    by_cases samples : ∃ operation : Operation I, asked = .inl operation ∧
        operation.declaration.key = Core.sample.key
    · obtain ⟨operation, rfl, samples⟩ := samples
      have coin := sample_isCoin operation samples
      have passed : classify I (.inl operation) = liftM ((wireSpec (Val I.carrier) (CoinOf I) +
          signature I).query (.inr (.inl operation))) := by
        have first : (Core.sample.key = Core.send.key) = False := eq_false (by decide)
        have second : (Core.sample.key = Core.getCoin.key) = False := eq_false (by decide)
        simp only [classify, samples, first, second, ite_false]
      rw [resolved_sample operation samples coin, simulate_query, passed]
      have answered : some (tape 0 ⟨operation.reply, coin⟩) ∈
          support (drawn I (.inl operation)).run := by
        rw [drawn_sample operation samples coin]
        exact some_mem_uniformly (Coin := CoinOf I) (type := ⟨operation.reply, coin⟩) _
      exact (ih _ _ _).trans (said_replied (own := signature I)
        (next := fun reply => simulateQ (classify I) (next reply)) answered)
    · have same := said_other asked (fun operation is key => samples ⟨operation, is, key⟩) start
      have rest : resolved I tape (liftM ((signature I).query asked) >>= next) =
          liftM ((signature I).query asked) >>= fun reply => resolved I tape (next reply) := by
        cases asked with
        | inl operation =>
          exact resolved_other operation (fun key => samples ⟨operation, rfl, key⟩) _ _
        | inr which => rw [end_bind, end_bind, resolved_exit]
      rw [rest, simulate_query, simulate_query, Speaking.said_bind, Speaking.said_bind, same]
      simp only [OptionT.run_bind, Option.elimM, support_bind]
      refine Set.iUnion₂_mono fun out _ => ?_
      cases out with
      | none => exact subset_rfl
      | some out => exact ih _ _ _

/-- **A run that passes with each sample drawn passes at every tape.** -/
public theorem _root_.Demonstrandum.FailsAtMost.at_tape {α Transcript : Type}
    {process : Process I α}
    {hearing : Hearing (Val I.carrier) (CoinTypeOf v) (CoinOf I) Transcript}
    {good : Transcript → α → Prop}
    (bound : FailsAtMost (drawing I).handler uniformly hearing (simulateQ (classify I) process)
      good 0) (tape : Tape I) :
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly hearing
      (simulateQ (classify I) (resolved I tape process)) good 0 := by
  unfold FailsAtMost at bound ⊢
  rw [nonpos_iff_eq_zero, prEvent_eq_zero_iff] at bound ⊢
  exact fun ended inside => bound ended (tape_mem process tape [] inside)

end Demonstrandum.Source.Law
