module

public import Demonstrandum.Theory.Speaking.Bound
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds

/-!
A prover as a program at the wire, and the chance that it does not pass a hearing, at small
instances.

A prover with a private bit says the bit and hears a coin of four values; the verifier accepts
unless the coin is zero. The bit is the prover's own operation, answered at random, and the
prover fails with at most the chance one quarter, and not with none.

A counter: the verifier's claim is a number, it hears a number and rejects one that is not its
claim, draws a coin of four values, accepts unless the coin is zero, and its output claim is
the next number. The prover's state is the number that it believes the claim to be. A round
fails with one quarter where the prover's number is the claim; the rounds, at a symbolic count,
fail with the count of rounds times one quarter by the rule of rounds, whose invariant is that
the prover's number is the claim. The controls: a round is not perfect, and a prover whose
number is not the claim fails with every chance below one.

A prover that says seven and returns the coin that it hears passes with no error by the rules of
the leaves, keeps passing with a step that returns at once after it, and passes the same tree
with another transcript. With no error it passes at every chooser of coins, with no own
operation answered, and every coin of its path is then the chooser's. The controls of the
leaves: a prover that says nothing where the hearing hears, one that says a value more, and one
that awaits a coin of another type each fail with every chance below one. A whole that passes
does not give a first part that passes: the rule of a sequence is one way.
-/

namespace DemonstrandumTests.Theory.Speaking

open Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- The prover's own operation: a private bit. -/
@[reducible] def privateBit : OracleSpec.{0, 0} Unit := fun _ => Bool

/-- The private bit, drawn uniformly. -/
def flips : QueryImpl privateBit (OptionT ProbComp) := ⟨fun _ => OptionT.lift ($ᵗ Bool)⟩

section Wire

variable {Message CoinType : Type} {Coin : CoinType → Type}

/-- A value said. -/
def say (message : Message) : Speaking privateBit Message Coin Unit :=
  liftM ((wireSpec Message Coin + privateBit).query (.inl (.say message)))

/-- A coin awaited. -/
def await (type : CoinType) : Speaking privateBit Message Coin (Coin type) :=
  liftM ((wireSpec Message Coin + privateBit).query (.inl (.coin type)))

/-- The private bit asked. -/
def flip : Speaking privateBit Message Coin Bool :=
  liftM ((wireSpec Message Coin + privateBit).query (.inr ()))

end Wire

/-- A coin of four values. -/
abbrev Quarter : Unit → Type := fun _ => Fin 4

/-! ## A private bit -/

/-- A bit heard and then a coin: the transcript is the two. -/
def bitThenCoin : Hearing Bool Unit Quarter (Bool × Fin 4) :=
  .hear fun bit => .coin () fun value => .done (bit, value)

/-- The prover asks its private bit, says it and awaits the coin. -/
def secret : Speaking privateBit Bool Quarter Unit :=
  flip >>= fun bit => say bit >>= fun _ => await () >>= fun _ => pure ()

/-- What the prover says: a bit and a coin, each uniform. -/
theorem secret_said :
    (Speaking.said flips (fun _ => uniformly) secret []).run =
      ($ᵗ Bool >>= fun bit => $ᵗ (Fin 4) >>= fun value =>
        pure (some ((), [.heard bit, .coin () value]))) := by
  simp only [secret, flip, say, await]
  rw [Speaking.said_own]
  simp only [flips, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim]
  refine bind_congr fun bit => ?_
  rw [Speaking.said_say, Speaking.said_coin]
  simp [uniformly, Speaking.said]

/-- **The prover with a private bit fails with one quarter**: where the coin is zero. -/
theorem secret_fails :
    FailsAtMost flips uniformly bitThenCoin secret (fun transcript _ => transcript.2 ≠ 0)
      (1 / 4) := by
  unfold FailsAtMost
  rw [secret_said]
  have event : ∀ (bit : Bool) (value : Fin 4),
      (¬ Ends bitThenCoin (fun transcript (_ : Unit) => transcript.2 ≠ 0)
        (some ((), [.heard bit, .coin () value]))) ↔ value = 0 := by
    intro bit value
    simp [Ends, bitThenCoin, Hearing.advance]
  refine (prEvent_bind_le_add _ _ (fun _ => False) _ (before := 0) (later := 1 / 4) (by simp)
    fun bit _ _ => ?_).trans (by simp)
  rw [bind_pure_comp, prEvent_map]
  refine (le_of_eq (prEvent_congr _ _ _ fun value => event bit value)).trans ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp

/-- The control of the error: the prover does not pass with no error. -/
theorem secret_not_perfect :
    ¬ FailsAtMost flips uniformly bitThenCoin secret (fun transcript _ => transcript.2 ≠ 0)
      0 := by
  intro perfect
  have zero := nonpos_iff_eq_zero.mp perfect
  rw [secret_said, prEvent_eq_zero_iff] at zero
  refine zero (some ((), [.heard true, .coin () 0])) ?_ ?_
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨true, mem_support_uniformSample _, 0, mem_support_uniformSample _, rfl⟩
  · simp [Ends, bitThenCoin, Hearing.advance]

-- With no own operation answered the prover does not return: it asks its private bit.
example : Speaking.said (m := Option) ⟨fun _ => none⟩ (fun _ _ => some (0 : Fin 4)) secret [] =
    none := by
  simp only [secret, flip]
  rw [Speaking.said_own]
  rfl

/-! ## The rounds of a counter -/

/-- A round of the counter: a number is heard, which is rejected unless it is the claim, and a
coin drawn; it is accepted unless the coin is zero, with the next number as the output claim. -/
def counter : Interaction Nat Unit Quarter Nat (Fin 4) Nat where
  hearing claim := .hear fun said =>
    if said = claim then .coin () fun value => .done value else .reject
  accepts claim transcript output := transcript ≠ 0 ∧ output = claim + 1

/-- The prover of a round at the number that it knows: it says the number, awaits the coin, and
returns the next number and the coin. -/
def count (known : Nat) : Speaking privateBit Nat Quarter (Nat × Fin 4) :=
  say known >>= fun _ => await () >>= fun value => pure (known + 1, value)

/-- What the prover of a round says: its number and a uniform coin. -/
theorem count_said (known : Nat) :
    (Speaking.said flips (fun _ => uniformly) (count known) []).run =
      ($ᵗ (Fin 4) >>= fun value =>
        pure (some ((known + 1, value), [.heard known, .coin () value]))) := by
  simp only [count, say, await]
  rw [Speaking.said_say, Speaking.said_coin]
  simp [uniformly, Speaking.said]

/-- **A round of the counter fails with one quarter** where the prover's number is the claim:
the round is accepted with the next number, which the prover returns with the coin that was
drawn. -/
theorem count_round (claim : Nat) :
    FailsAtMost flips uniformly (counter.hearing claim) (count claim)
      (fun transcript out => counter.accepts claim transcript (claim + 1) ∧
        out.1 = claim + 1 ∧ out.2 = transcript) (1 / 4) := by
  unfold FailsAtMost
  rw [count_said, bind_pure_comp, prEvent_map]
  have event : ∀ value : Fin 4,
      (¬ Ends (counter.hearing claim) (fun transcript (out : Nat × Fin 4) =>
          counter.accepts claim transcript (claim + 1) ∧ out.1 = claim + 1 ∧ out.2 = transcript)
        (some ((claim + 1, value), [.heard claim, .coin () value]))) ↔ value = 0 := by
    intro value
    simp [Ends, counter, Hearing.advance]
  refine (le_of_eq (prEvent_congr _ _ _ fun value => event value)).trans ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp

/-- The control of the error: a round is not passed with no error. -/
theorem count_not_perfect :
    ¬ FailsAtMost flips uniformly (counter.hearing 0) (count 0)
      (fun transcript _ => counter.accepts 0 transcript 1) 0 := by
  intro perfect
  have zero := nonpos_iff_eq_zero.mp perfect
  rw [count_said, prEvent_eq_zero_iff] at zero
  refine zero (some ((1, 0), [.heard 0, .coin () 0])) ?_ ?_
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨0, mem_support_uniformSample _, rfl⟩
  · simp [Ends, counter, Hearing.advance]

/-- **The rounds of the counter fail with the count of rounds times one quarter**, at a symbolic
count, by the rule of rounds: the invariant is that the prover's number is the claim, and the
prover returns the last number and the coins of the rounds. -/
theorem count_rounds (rounds start : Nat) :
    FailsAtMost flips uniformly
      ((Interaction.iterate (fun _ => counter) (fun _ claim _ => claim + 1) rounds 0).hearing
        start)
      (roundsFrom (fun _ known => count known) rounds 0 start)
      (fun transcript out =>
        (Interaction.iterate (fun _ => counter) (fun _ claim _ => claim + 1) rounds 0).accepts
            start transcript
            (Interaction.iterateOutput (fun _ claim _ => claim + 1) rounds 0 start transcript) ∧
          out.1 =
            Interaction.iterateOutput (fun _ claim _ => claim + 1) rounds 0 start transcript ∧
          RoundsGood (fun _ claim _ => claim + 1) (fun _ _ heard value => value = heard) rounds 0
            start transcript out.2)
      (rounds * (1 / 4)) := by
  have whole := FailsAtMost.rounds (answer := flips) (source := uniformly) (fun _ => counter)
    (fun _ claim _ => claim + 1) (fun _ known => count known)
    (fun _ claim known => known = claim) (fun _ _ heard value => value = heard) (1 / 4) rounds 0
    start start rfl fun _ claim known _ _ same => by
      subst same
      exact count_round known
  exact whole

/-- The control of the invariant: a prover whose number is not the claim fails with every chance
below one. -/
theorem count_stale_fails {error : ENNReal}
    (bound : FailsAtMost flips uniformly (counter.hearing 0) (count 1) (fun _ _ => True)
      error) : 1 ≤ error := by
  unfold FailsAtMost at bound
  rw [count_said, prEvent_eq_one_of_forall_mem_support _ _ fun ended inside => ?_] at bound
  · exact bound
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at inside
    obtain ⟨value, -, rfl⟩ := inside
    simp [Ends, counter, Hearing.advance]

-- At the chooser of the coin zero the run of a round does not pass, though it returns.
example : ¬ Ends (counter.hearing 0) (fun transcript (_ : Nat × Fin 4) => transcript ≠ 0)
    (Speaking.said (m := Option) ⟨fun _ => none⟩ (fun _ _ => some 0) (count 0) []) := by
  simp only [count, say, await]
  rw [Speaking.said_say, Speaking.said_coin]
  simp [Speaking.said, Ends, counter, Hearing.advance]

/-! ## The leaves, a step after, and another transcript -/

/-- A number heard and then a coin: the transcript is the two. -/
def numberThenCoin : Hearing Nat Unit Quarter (Nat × Fin 4) :=
  .hear fun said => .coin () fun value => .done (said, value)

/-- The same tree with the coin alone as its transcript. -/
def coinAlone : Hearing Nat Unit Quarter (Fin 4) :=
  .hear fun _ => .coin () fun value => .done value

/-- The prover says seven and returns the coin that it then hears. -/
def seven : Speaking privateBit Nat Quarter (Fin 4) :=
  say 7 >>= fun _ => await () >>= fun value => pure value

/-- **The prover passes with no error**, whatever answers its own operations, by the rules of
the leaves: the transcript is seven and the coin that it returns. -/
theorem seven_passes (answer : QueryImpl privateBit (OptionT ProbComp)) :
    FailsAtMost answer uniformly numberThenCoin seven
      (fun transcript result => transcript = (7, result)) 0 :=
  FailsAtMost.say (FailsAtMost.coin fun _ => FailsAtMost.pure rfl)

/-- A step that returns at once after the prover keeps the chance. -/
theorem seven_twice (answer : QueryImpl privateBit (OptionT ProbComp)) :
    FailsAtMost answer uniformly numberThenCoin (seven >>= fun value => pure (value, value))
      (fun transcript out => out = (transcript.2, transcript.2)) 0 :=
  (seven_passes answer).andThen fun _ transcript result _ same =>
    ⟨(result, result), rfl, by rw [same]⟩

/-- The prover passes the same tree with the coin alone as its transcript: the two hearings are
in step. -/
theorem seven_alone (answer : QueryImpl privateBit (OptionT ProbComp)) :
    FailsAtMost answer uniformly coinAlone seven (fun later result => later = result) 0 :=
  (FailsAtMost.inStep (related := fun transcript later => later = transcript.2)
    (.hear fun _ => .coin () fun _ => .done rfl) (seven_passes answer)).mono
    (fun _ later result _ ⟨transcript, paired, same⟩ => by rw [paired, same]) le_rfl

-- With no error, the prover passes at every chooser of coins, with no own operation answered.
example (choose : Path Nat Unit Quarter → (type : Unit) → Quarter type) :
    Ends numberThenCoin (fun transcript (result : Fin 4) => transcript = (7, result))
      (Speaking.said (m := Option) ⟨fun _ => none⟩ (fun path type => some (choose path type))
        seven []) :=
  (seven_passes (fixedly ⟨fun _ => none⟩)).chosen choose

-- And where it returns so, its run with the own operations passed on is that return.
example (choose : Path Nat Unit Quarter → (type : Unit) → Quarter type) :
    ∃ out, Speaking.said onward (fun path type => pure (choose path type)) seven [] =
      pure out := by
  have passed := (seven_passes (fixedly ⟨fun _ => none⟩)).chosen choose
  rcases found : Speaking.said (m := Option) ⟨fun _ => none⟩
      (fun path type => some (choose path type)) seven [] with _ | out
  · rw [found] at passed
    exact passed.elim
  · exact ⟨out, Speaking.said_onward_of_some choose seven [] found⟩

-- And every coin of its path is then the chooser's at the path before it.
example (choose : Path Nat Unit Quarter → (type : Unit) → Quarter type)
    {out : Fin 4 × Path Nat Unit Quarter}
    (found : Speaking.said (m := Option) ⟨fun _ => none⟩
      (fun path type => some (choose path type)) seven [] = some out) :
    ∀ before value rest, out.2 = before ++ .coin () value :: rest → value = choose before () := by
  obtain ⟨after, extended, coins⟩ := Speaking.said_chosen_coins _ choose seven [] found
  rw [List.nil_append] at extended
  intro before value rest split
  simpa using coins before () value rest (extended.symm.trans split)

/-! ## The controls of the leaves, and the sequence one way -/

/-- A hearing of one bit. -/
def oneBit : Hearing Bool Unit Quarter Bool := .hear fun bit => .done bit

/-- A first speaker that says nothing and a second that says a bit pass the hearing of one bit
and then nothing, with no error. -/
theorem late_passes :
    FailsAtMost flips uniformly (oneBit.bind fun _ => (.done () : Hearing Bool Unit Quarter Unit))
      ((pure () : Speaking privateBit Bool Quarter Unit) >>= fun _ => say true)
      (fun _ _ => True) 0 := by
  unfold FailsAtMost
  rw [pure_bind, say, ← bind_pure (liftM _), Speaking.said_say]
  simp [Speaking.said, Ends, oneBit, Hearing.bind, Hearing.advance]

/-- The first speaker alone does not pass the hearing of one bit: it fails with every chance
below one. So a whole that passes does not give a first part that passes. -/
theorem silent_fails {error : ENNReal}
    (bound : FailsAtMost flips uniformly oneBit (pure () : Speaking privateBit Bool Quarter Unit)
      (fun _ _ => True) error) : 1 ≤ error := by
  unfold FailsAtMost at bound
  simpa [Speaking.said, Ends, oneBit, Hearing.advance] using bound

/-- A speaker that says a value more than the hearing hears fails with every chance below
one. -/
theorem extra_fails {error : ENNReal}
    (bound : FailsAtMost flips uniformly oneBit
      (say true >>= fun _ => say false : Speaking privateBit Bool Quarter Unit)
      (fun _ _ => True) error) : 1 ≤ error := by
  unfold FailsAtMost at bound
  rw [say, Speaking.said_say, say, ← bind_pure (liftM _), Speaking.said_say] at bound
  simpa [Speaking.said, Ends, oneBit, Hearing.advance] using bound

/-- A speaker that awaits a coin of another type than the hearing draws fails with every chance
below one. -/
theorem other_type_fails {error : ENNReal}
    (bound : FailsAtMost flips uniformly
      (.coin true fun value => .done value : Hearing Bool Bool (fun _ => Bool) Bool)
      (await false : Speaking privateBit Bool (fun _ : Bool => Bool) Bool)
      (fun _ _ => True) error) : 1 ≤ error := by
  unfold FailsAtMost at bound
  rw [await, ← bind_pure (liftM _), Speaking.said_coin] at bound
  simpa [Speaking.said, Ends, Hearing.advance, uniformly, Option.elimM] using bound

end

end DemonstrandumTests.Theory.Speaking
