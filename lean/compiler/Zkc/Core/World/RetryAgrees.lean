module

public import Zkc.Core.World.Retry
public import Zkc.Core.World.Stack

@[expose] public section

/-!
The retry as a function and the retry inside a handler's run are one.

The deployment stage retries an attempt inside the run of a handler (`Handler.run` with
`retryOf`). `Program.retry_eq_handler`: for the handler that asks everything below, that run is
the retry as a function of `World/Retry.lean`, for every process. So the two definitions of a
retry cannot differ in what they do to a role's process: which coins go under an attempt's
frame, where a body ends, which stop is retried, and the stop when the attempts run out. It
says nothing of a handler with a state of its own, whose `again` decides what a line keeps from
a failed attempt; a line on channels that must keep something is placed below the retry.
-/

namespace Zkc.Core

variable {V : Vocabulary} (M : Model V)

private theorem recover_agrees {S : Sig} {H H' K K' A B : Type} (f : A → B) (g : H → K) (g' : H' → K')
    (F : K → Process S K' B) (G : H → Process S H' A)
    (same : ∀ w, F (g w) = ((G w).map f).mapHalt g') :
    ∀ q : Process S H A, ((q.map f).mapHalt g).recover F = ((q.recover G).map f).mapHalt g'
  | .done _ => rfl
  | .halt w => by simp only [Process.map, Process.mapHalt, Process.recover]; exact same w
  | .call op k => by
      simp only [Process.map, Process.mapHalt, Process.recover]
      exact congrArg _ (funext fun x => recover_agrees f g g' F G same (k x))

private theorem attempts_agree {A : Type} (exhausted : Stop)
    (hb : Nat → Unit → Process (RSig M) ((Bool × Stop) × Unit) (A × Unit))
    (pb : Nat → Process (RSig M) (Bool × Stop) A)
    (same : ∀ i, hb i () = ((pb i).map fun a => (a, ())).mapHalt fun w => (w, ())) :
    ∀ n i, attempts Stop.isAbort exhausted (Handler.none (RSig M) Stop).again hb () n i () =
      ((Program.attempts M exhausted pb n i).map fun a => (a, ())).mapHalt fun w => (w, ())
  | 0, _ => rfl
  | n + 1, i => by
      rw [attempts, Program.attempts, same]
      refine recover_agrees _ _ _ _ _ (fun w => ?_) _
      obtain ⟨b, why⟩ := w
      cases b <;> cases hab : why.isAbort <;> simp only [Bool.true_and, Bool.false_and]
      · rfl
      · rfl
      · rfl
      · cases n with
        | zero => rfl
        | succ n => exact attempts_agree exhausted hb pb same (n + 1) (i + 1)

private theorem retry_and_body_agree (site : Site) (bound : Nat) {A : Type} (p : Program M A) :
    ((Handler.none (RSig M) Stop).run (retryOf M (some (bound, site))) p () =
        ((Program.retry M site bound p).map fun a => (a, ())).mapHalt fun w => (w, ())) ∧
    ∀ i, (Handler.none (RSig M) Stop).inside (retryOf M (some (bound, site))) i p () =
        ((Program.retryBody M site bound i p).map fun a => (a, ())).mapHalt fun w => (w, ()) := by
  induction p with
  | done _ => exact ⟨by rw [Handler.run, Program.retry]; rfl,
      fun i => by rw [Handler.inside, Program.retryBody]; rfl⟩
  | halt _ => exact ⟨by rw [Handler.run, Program.retry]; rfl,
      fun i => by rw [Handler.inside, Program.retryBody]; rfl⟩
  | call op k ih =>
    constructor
    · cases op with
      | «begin» at_ =>
          by_cases here : at_.site = site
          · rw [Handler.run]
            simp only [retryOf, here, ite_true, Program.retry]
            exact attempts_agree M _ _ _ (fun i => (ih i).2 i) bound 0
          · rw [Handler.run]
            simp only [retryOf, here, ite_false, Program.retry, Handler.none, Process.bind,
              Process.map, Process.mapHalt]
            exact congrArg _ (funext fun n => (ih n).1)
      | _ =>
          rw [Handler.run]
          simp only [retryOf, Program.retry, Handler.none, Process.bind, Process.map,
            Process.mapHalt]
          exact congrArg _ (funext fun x => (ih x).1)
    · intro i
      cases op with
      | settle at_ =>
          by_cases here : at_.site = site
          · have run := (ih ()).1
            rw [Handler.inside]
            simp only [retryOf, here, ite_true, Program.retryBody, Numbering.onRole,
              Process.mapHalt, Process.bind]
            simp only [retryOf] at run
            rw [run, mapHalt_mapHalt, ← mapHalt_map, mapHalt_mapHalt]
          · rw [Handler.inside]
            simp only [retryOf, here, ite_false, Program.retryBody, Numbering.onRole,
              Handler.none, Process.markOwn, Process.bind, Process.map, Process.mapHalt]
            exact congrArg _ (funext fun u => (ih u).2 i)
      | own kind hearers at_ ins payload τ =>
          cases kind with
          | request service =>
              rw [Handler.inside]
              simp only [retryOf, Program.retryBody, Numbering.onRole, Handler.none,
                Process.markOwn, Process.bind, Process.map, Process.mapHalt]
              exact congrArg _ (funext fun u => (ih u).2 i)
          | coin law =>
              cases hearers with
              | nil =>
                  rw [Handler.inside]
                  simp only [retryOf, Program.retryBody, Numbering.onRole, Handler.none,
                    Process.markOwn, Process.bind, Process.map, Process.mapHalt]
                  exact congrArg _ (funext fun u => (ih u).2 i)
              | cons first rest =>
                  rw [Handler.inside]
                  simp only [retryOf, Program.retryBody, Numbering.onRole, Handler.none,
                    Process.markOwn, Process.bind, Process.map, Process.mapHalt]
                  exact congrArg _ (funext fun u => (ih u).2 i)
      | _ =>
          rw [Handler.inside]
          simp only [retryOf, Program.retryBody, Numbering.onRole, Handler.none,
            Process.markOwn, Process.bind, Process.map, Process.mapHalt]
          exact congrArg _ (funext fun u => (ih u).2 i)

/-- **The retry as a function is the retry inside the handler's run**, for the handler that
asks everything below: the same process, with the handler's state of no content beside each
result and each stop. -/
theorem Program.retry_eq_handler (site : Site) (bound : Nat) {A : Type} (p : Program M A) :
    (Handler.none (RSig M) Stop).run (retryOf M (some (bound, site))) p () =
      ((Program.retry M site bound p).map fun a => (a, ())).mapHalt fun w => (w, ()) :=
  (retry_and_body_agree M site bound p).1

end Zkc.Core
