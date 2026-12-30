module

import Demonstrandum.Source.Speaks
import DemonstrandumTests.Source.Follows

/-!
The steps of a speaking group against a hearing, at a place written by hand whose child returns
one value at once.

A loop of an empty body that carries a value passes the rounds of a round that hears nothing, at
a symbolic count, by the rule of a loop: the invariant is that the group holds the claim, and it
ends with the empty wire before the claim. A call that keeps one result passes the hearing that
is done where the child returns a packet of fields, an output claim and one result, by the rule
of a call, and holds the three after it.

A loop that reads a sequence has an item of it at each round: the two premises of the rule on what
is read are met by a loop of two rounds that reads a sequence of two items, and by no items where
the loop has three rounds, whose run ends with a fault.

Controls. A run that ends with no value fails every hearing with every chance below one,
whatever answers its own operations: an end answers nothing. So a loop does not pass where it
carries a value that the group does not hold, or where its body yields one; and a call does not
pass where its child returns a value that is no packet, or a packet with another count of
results than the call keeps.

The rules at a description with a wire, a loop of calls of a child that says a value and hears a
coin, are at the repeated round (`QuodSchemes.RepeatedRound.Speaks`).
-/

namespace DemonstrandumTests.Source.Speaks

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources OracleSpec OracleComp
open DemonstrandumTests.Source.Follows

variable {α Transcript : Type} (answer : QueryImpl (signature I) (OptionT ProbComp))
  (source : (type : CoinTypeOf vocabulary) → OptionT ProbComp (CoinOf I type))

/-- A place that is no linked description's: what fills the place of the child returns one value
at once. -/
def placed (returned : Val I.carrier) : LocalPlace I where
  environment := ⟨[], [], []⟩
  child := fun _ _ => some fun _ _ => pure returned
  naturals := []
  addresses := []

/-! ## A run that ends -/

/-- An end of a program, read at the wire, is the speaker's own. -/
theorem classify_exit (which : Ending) :
    simulateQ (classify I) (exit which : Process I α) = leave I which := by
  have first : simulateQ (classify I) (liftM ((signature I).query (.inr which)) :
      Process I Empty) = (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inr (.inr which))) : LineSpeaking I Empty) :=
    (simulateQ_query (classify I) ((signature I).query (.inr which))).trans (id_map _)
  unfold exit leave
  rw [simulateQ_bind, first]
  exact bind_congr fun impossible => impossible.elim

/-- **A run that ends with no value fails every hearing with every chance below one.** -/
theorem exit_fails (which : Ending)
    (hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Transcript)
    (good : Transcript → α → Prop) {error : ENNReal}
    (bound : FailsAtMost answer source hearing
      (simulateQ (classify I) (exit which : Process I α)) good error) : 1 ≤ error := by
  unfold FailsAtMost at bound
  rw [prEvent_eq_one_of_forall_mem_support _ _ fun ended inside => ?_] at bound
  · exact bound
  · rw [classify_exit, leave, Speaking.said_own] at inside
    simp only [OptionT.run_bind, Option.elimM, support_bind, Set.mem_iUnion] at inside
    obtain ⟨reply, -, inside⟩ := inside
    rcases reply with _ | impossible
    · simp only [Option.elim, support_pure, Set.mem_singleton_iff] at inside
      subst inside
      exact Ends.not_none
    · exact impossible.elim

/-! ## A loop -/

/-- A round that hears nothing and keeps its claim. -/
def idle : Nat → Part I (Val I.carrier) (Val I.carrier × Val I.carrier) Unit
    (Val I.carrier × Val I.carrier) :=
  fun _ => Interaction.identity

/-- A loop of an empty body at a literal count, which carries the value at a position and whose
body yields the value at another. -/
def bare (count carried yielded : Nat) : Local :=
  .loop (.literal count) [(.bool, carried)] [] (.mk [] [yielded])

/-- The rounds of the idle round. -/
def idleRounds (count : Nat) :=
  loopPart idle (fun _ frame _ => frame) (fun _ _ _ => []) id id count

/-- **The loop passes its rounds at a symbolic count**, with no error: the group holds the claim
along the rounds, and ends with the empty wire before it. -/
theorem bare_speaks (count : Nat) (claim : Val I.carrier) :
    FailsAtMost answer source ((idleRounds count).hearing claim)
      (simulateQ (classify I) (Local.runs (placed (.tuple [])) [bare count 0 0] [] [claim]))
      (fun transcript out =>
        out = ([loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id count claim transcript,
            claim, claim],
          [loopWire (fun _ _ _ => []) (fun _ frame _ => frame) id id count claim transcript]))
      0 := by
  have whole := speaks_loop (answer := answer) (source := source) (placed (.tuple [])) []
    [claim] (.literal count) [(.bool, 0)] [] [] [0] count idle (fun _ frame _ => frame)
    (fun _ _ _ => []) id id claim (fun _ _ current => current = [claim]) [claim] [] (fun _ => []) 0
    (by simp [sized_eq, Size.wellScoped_literal, Size.eval_literal, placed]) rfl rfl
    (fun _ _ => rfl) rfl
    (fun _ _ _ held => by rw [held]; rfl)
    fun round frame current _ held => by
      subst held
      exact FailsAtMost.pure ⟨rfl, ⟨[claim], rfl, rfl⟩, rfl⟩
  rw [mul_zero] at whole
  refine whole.mono ?_ le_rfl
  rintro - transcript out - ⟨-, finals, rfl, rfl⟩
  rfl

/-- **Without the carried values held, a loop does not pass**: where the loop carries the value
at a position that the group does not hold, its run ends with no value. -/
example (claim : Val I.carrier) {error : ENNReal}
    (bound : FailsAtMost answer source ((idleRounds 0).hearing claim)
      (simulateQ (classify I) (Local.runs (placed (.tuple [])) [bare 0 5 0] [] [claim]))
      (fun _ _ => True) error) : 1 ≤ error := by
  rw [show Local.runs (placed (.tuple [])) [bare 0 5 0] [] [claim] = exit .fault from
    eq_exit_of_exitAt rfl] at bound
  exact exit_fails answer source .fault _ _ bound

/-- **Without the next carried values yielded, a loop does not pass**: where the body of a round
yields the value at a position that the group does not hold after it, the run ends with no
value. -/
example (claim : Val I.carrier) {error : ENNReal}
    (bound : FailsAtMost answer source ((idleRounds 1).hearing claim)
      (simulateQ (classify I) (Local.runs (placed (.tuple [])) [bare 1 0 7] [] [claim]))
      (fun _ _ => True) error) : 1 ≤ error := by
  rw [show Local.runs (placed (.tuple [])) [bare 1 0 7] [] [claim] = exit .fault from
    eq_exit_of_exitAt rfl] at bound
  exact exit_fails answer source .fault _ _ bound

/-! ## A loop that reads sequences -/

/-- **The rule of a loop that reads no sequence** is the rule at no positions, no sequences and no
items. The premise of a round is the one given up to the empty list between the carried values and
what the group holds. -/
example {v : Vocabulary} {I : Interpretation v} {Before State Transcript Inner : Type}
    {answer : QueryImpl (signature I) (OptionT ProbComp)}
    {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    (place : LocalPlace I) (indices : List Nat) (held : List (Val I.carrier))
    (bound : Size) (carried : List (Ty × Nat)) (steps : List Local) (positions : List Nat)
    (count : Nat) (body : Nat → Part I (Val I.carrier) (Before × State) Transcript Inner)
    (next : Nat → Before × State → Transcript → Inner)
    (fields : Nat → Before × State → Transcript → List (Val I.carrier))
    (keep : Inner → Before × State) (start : Before → State) (frame : Before)
    (holds : Nat → Before × State → List (Val I.carrier) → Prop)
    (initial : List (Val I.carrier)) (error : ENNReal)
    (sizedHere : sized place.naturals indices bound = .ok count)
    (found : valuesAt held (carried.map (·.2)) = some initial)
    (starts : holds 0 (frame, start frame) initial)
    (wide : ∀ round claim current, holds round claim current → current.length = carried.length)
    (each : ∀ round claim current, round < count → holds round claim current →
      FailsAtMost answer source ((body round).hearing claim)
        (simulateQ (classify I) (Local.runs place steps
          (round :: (count - round - 1) :: indices) (current.reverse ++ held)))
        (fun transcript inner =>
          (body round).accepts claim transcript (next round claim transcript) ∧
          (∃ after, valuesAt inner.1 positions = some after ∧
            holds (round + 1) (loopOutput next keep round claim transcript) after) ∧
          inner.2 = fields round claim transcript) error) :
    FailsAtMost answer source ((loopPart body next fields keep start count).hearing frame)
      (simulateQ (classify I)
        (Local.runs place [.loop bound carried [] (.mk steps positions)] indices held))
      (fun transcript out =>
        (loopPart body next fields keep start count).accepts frame transcript
          (loopNext next fields keep start count frame transcript) ∧
        ∃ finals, holds count (Interaction.iterateOutput (loopOutput next keep) count 0
            (frame, start frame) transcript) finals ∧
          out = (loopWire fields next keep start count frame transcript :: finals.reverse ++ held,
            [loopWire fields next keep start count frame transcript]))
      (count * error) :=
  speaks_loop place indices held bound carried [] steps positions count body next fields
    keep start frame holds initial [] (fun _ => []) error sizedHere found rfl (fun _ _ => rfl)
    starts wide (by simpa only [List.reverse_nil, List.append_nil] using each)

/-- What a group holds whose latest value is a sequence of two items, before another value. -/
def heldPair (first second other : Val I.carrier) : List (Val I.carrier) :=
  [.sequence #[first, second], other]

/-- The items of the rounds of a loop that reads a sequence of two items. -/
def pairItems (first second : Val I.carrier) : Nat → List (Val I.carrier)
  | 0 => [first]
  | _ => [second]

/-- **The two premises of what is read are met** by a loop of two rounds that reads the latest
value held, a sequence of two items. -/
example (first second other : Val I.carrier) :
    valuesAt (heldPair first second other) [0] = some [.sequence #[first, second]] ∧
      ∀ round, round < 2 →
        itemsAt [.sequence #[first, second]] round = some (pairItems first second round) :=
  ⟨rfl, fun
    | 0, _ => rfl
    | 1, _ => rfl⟩

/-- **A sequence that is too short has no item at a round below the count**: a loop of three rounds
that reads a sequence of two items has none at the last. -/
theorem itemsAt_short (first second : Val I.carrier) :
    itemsAt [.sequence #[first, second]] 2 = none := rfl

/-- So no items meet the premise of the rule there. -/
example (first second : Val I.carrier) (items : Nat → List (Val I.carrier)) :
    ¬ ∀ round, round < 3 → itemsAt [.sequence #[first, second]] round = some (items round) :=
  fun aligned => by simpa [itemsAt_short] using aligned 2 (by omega)

/-- **The run of such a loop ends with a fault**, at every place: a loop of three rounds of an empty
body, which carries nothing and reads the sequence of two items, gives no wire and no values
held. -/
theorem run_short (place : LocalPlace I) (indices : List Nat) (first second other : Val I.carrier) :
    Local.runs place [.loop (.literal 3) [] [0] (.mk [] [])] indices
      (heldPair first second other) = exit .fault :=
  eq_exit_of_exitAt rfl

/-- The same loop of two rounds returns, so what ends the run above is the item that is missing. -/
example (place : LocalPlace I) (indices : List Nat) (first second other : Val I.carrier) :
    Local.runs place [.loop (.literal 2) [] [0] (.mk [] [])] indices
        (heldPair first second other) =
      pure (.sequence #[.tuple [], .tuple []] :: heldPair first second other,
        [.sequence #[.tuple [], .tuple []]]) := rfl

/-! ## A call -/

/-- A call of the child at the claim that keeps as many results as the types given. -/
def kept (results : List Ty) : Local := .invoke 0 [] [] 0 [] [] .bool unit results

/-- **The call passes the hearing that is done**, with no error, where the child returns a
packet with one result: it holds the result, the output claim and the fields after it. -/
theorem kept_speaks (claim wire output result : Val I.carrier) :
    FailsAtMost answer source
      (.done () : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Unit)
      (simulateQ (classify I) (Local.runs (placed (.tuple [wire, output, .tuple [result]]))
        [kept [unit]] [] [claim]))
      (fun _ out => out = ([result, output, wire, claim], [wire])) 0 := by
  refine (speaks_call (placed (.tuple [wire, output, .tuple [result]])) [] [claim] 0 [] [] 0 []
    [] .bool unit [unit] (fun _ _ => pure (.tuple [wire, output, .tuple [result]])) [] []
    [claim] (.done ()) (fun _ fields given results =>
      fields = wire ∧ given = output ∧ results = [result]) 0 rfl rfl rfl rfl
    (FailsAtMost.pure ⟨wire, output, [result], rfl, rfl, rfl, rfl, rfl⟩)).mono ?_ le_rfl
  rintro - - out - ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩
  rfl

/-- **Without the shape of the packet, a call does not pass**: where what fills the place of the
child returns a value that is no packet, the group's run ends with no value. -/
example (claim : Val I.carrier) {error : ENNReal}
    (bound : FailsAtMost answer source
      (.done () : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Unit)
      (simulateQ (classify I) (Local.runs (placed (.tuple [])) [kept [unit]] [] [claim]))
      (fun _ _ => True) error) : 1 ≤ error := by
  rw [show Local.runs (placed (.tuple [])) [kept [unit]] [] [claim] = exit .fault from
    eq_exit_of_exitAt rfl] at bound
  exact exit_fails answer source .fault _ _ bound

/-- **Without as many results as the call keeps, a call does not pass**: where the child returns
one result and the call keeps two, the group's run ends with no value. -/
example (claim wire output result : Val I.carrier) {error : ENNReal}
    (bound : FailsAtMost answer source
      (.done () : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Unit)
      (simulateQ (classify I) (Local.runs (placed (.tuple [wire, output, .tuple [result]]))
        [kept [unit, unit]] [] [claim]))
      (fun _ _ => True) error) : 1 ≤ error := by
  rw [show Local.runs (placed (.tuple [wire, output, .tuple [result]])) [kept [unit, unit]] []
    [claim] = exit .fault from eq_exit_of_exitAt rfl] at bound
  exact exit_fails answer source .fault _ _ bound

end DemonstrandumTests.Source.Speaks
