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
    [claim] (.literal count) [(.bool, 0)] [] [0] count idle (fun _ frame _ => frame)
    (fun _ _ _ => []) id id claim (fun _ _ current => current = [claim]) [claim] 0
    (by simp [sized_eq, Size.wellScoped_literal, Size.eval_literal, placed]) rfl rfl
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
