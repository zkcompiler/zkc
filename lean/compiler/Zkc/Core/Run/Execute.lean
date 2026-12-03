module

public import Zkc.Core.Run.Run
public import Zkc.Core.World.Network

@[expose] public section

/-!
The reference executor of a role's process, and the scheduler of two roles.

1. `runProcess`: the run of a process of a role against a source, to a limit of steps, with
   its soundness and completeness against the runs of a role alone (`runProcess_sound`,
   `runProcess_complete`). A deployed role of a scheme (`Lines.proves`, `Lines.verifies`) is
   such a process, so this is what runs a scheme.
2. `runProtocol`: the run of a protocol's process against a source, to a limit of events,
   with its soundness against the runs of a protocol (`runProtocol_sound`). The protocol
   under a scheme's lines is such a process, so a run that a statement about a scheme speaks
   of is made by evaluation.
3. `runInteractive`: a deterministic scheduler of two projected roles over a network and a
   source, to a limit of steps. An interactive scheme is run so.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## Fuel-bounded single-role execution -/

/-- Run a single role's process against `source` for at most `limit` effect steps.
Returning, halting, or waiting on an unhandled `.get` finishes immediately; running out of
fuel or encountering an unanswered `source` returns `.limit` with the legal prefix executed
so far. -/
def runProcess (source : Source M) (r : Role) {B : Type} :
    Process (RSig M) Stop B → Nat → Outcome B × List (Happened M)
  | .done res, _ => (.ended (.returned res), [])
  | .halt why, _ => (.ended (.stopped why), [])
  | .call (.get _ _ at_ _) _, _ => (.ended (.blocked at_), [])
  | .call (.give ..) _, 0 => (.limit, [])
  | .call (.own ..) _, 0 => (.limit, [])
  | .call (.hear ..) _, 0 => (.limit, [])
  | .call (.begin _) _, 0 => (.limit, [])
  | .call (.settle _) _, 0 => (.limit, [])
  | .call (.give kind getters at_ τ x) k, n + 1 =>
      let (out, rec) := runProcess source r (k ()) n
      (out, .gave r kind getters at_ τ x :: rec)
  | .call (.own kind _ at_ _ _ τ) k, n + 1 =>
      match source at_ τ with
      | some v =>
          let (out, rec) := runProcess source r (k v) n
          (out, .owned r kind at_ τ v :: rec)
      | none => (.limit, [])
  | .call (.hear kind owner at_ τ) k, n + 1 =>
      match source at_ τ with
      | some v =>
          let (out, rec) := runProcess source r (k v) n
          (out, .heard r kind owner at_ τ v :: rec)
      | none => (.limit, [])
  | .call (.begin at_) k, n + 1 =>
      let (out, rec) := runProcess source r (k 0) n
      (out, .began r at_ :: rec)
  | .call (.settle at_) k, n + 1 =>
      let (out, rec) := runProcess source r (k ()) n
      (out, .settled r at_ :: rec)

/-- Soundness of `runProcess`: every `.ended` result witnesses an `Alone` derivation, and
every `.limit` result witnesses an `AlonePrefix`. -/
theorem runProcess_sound (source : Source M) (r : Role) {B : Type} :
    ∀ (limit : Nat) (p : Process (RSig M) Stop B),
      match runProcess M source r p limit with
      | (.ended ending, record) => Alone M source r p record ending
      | (.limit, record) => AlonePrefix M source r p record
  | 0, .done _ => Alone.done
  | 0, .halt _ => Alone.halt
  | 0, .call (.get ..) _ => Alone.waits
  | 0, .call (.give ..) _ => AlonePrefix.start
  | 0, .call (.own ..) _ => AlonePrefix.start
  | 0, .call (.hear ..) _ => AlonePrefix.start
  | 0, .call (.begin _) _ => AlonePrefix.start
  | 0, .call (.settle _) _ => AlonePrefix.start
  | _ + 1, .done _ => Alone.done
  | _ + 1, .halt _ => Alone.halt
  | _ + 1, .call (.get ..) _ => Alone.waits
  | n + 1, .call (.give kind getters at_ τ x) k => by
      have ih := runProcess_sound source r n (k ())
      simp only [runProcess]
      cases h : runProcess M source r (k ()) n with
      | mk out rec =>
          rw [h] at ih
          cases out with
          | ended ending => exact Alone.give ih
          | limit => exact AlonePrefix.give ih
  | n + 1, .call (.own kind hearers at_ ins payload τ) k => by
      simp only [runProcess]
      cases hsrc : source at_ τ with
      | none => exact AlonePrefix.start
      | some v =>
          dsimp only
          have ih := runProcess_sound source r n (k v)
          cases h : runProcess M source r (k v) n with
          | mk out rec =>
              rw [h] at ih
              dsimp only
              cases out with
              | ended ending => exact Alone.own hsrc ih
              | limit => exact AlonePrefix.own hsrc ih
  | n + 1, .call (.hear kind owner at_ τ) k => by
      simp only [runProcess]
      cases hsrc : source at_ τ with
      | none => exact AlonePrefix.start
      | some v =>
          dsimp only
          have ih := runProcess_sound source r n (k v)
          cases h : runProcess M source r (k v) n with
          | mk out rec =>
              rw [h] at ih
              dsimp only
              cases out with
              | ended ending => exact Alone.hear hsrc ih
              | limit => exact AlonePrefix.hear hsrc ih
  | n + 1, .call (.begin at_) k => by
      have ih := runProcess_sound source r n (k 0)
      simp only [runProcess]
      cases h : runProcess M source r (k 0) n with
      | mk out rec =>
          rw [h] at ih
          cases out with
          | ended ending => exact Alone.begin ih
          | limit => exact AlonePrefix.begin ih
  | n + 1, .call (.settle at_) k => by
      have ih := runProcess_sound source r n (k ())
      simp only [runProcess]
      cases h : runProcess M source r (k ()) n with
      | mk out rec =>
          rw [h] at ih
          cases out with
          | ended ending => exact Alone.settle ih
          | limit => exact AlonePrefix.settle ih

/-- Completeness of `runProcess`: every `Alone` derivation is reproduced exactly once
`limit` reaches the number of steps in the derivation. -/
theorem runProcess_complete {source : Source M} {r : Role} {B : Type}
    {p : Process (RSig M) Stop B} {record : List (Happened M)}
    {ending : Ending B Stop}
    (h : Alone M source r p record ending) :
    ∃ limit, runProcess M source r p limit = (.ended ending, record) := by
  induction h with
  | done => exact ⟨0, rfl⟩
  | halt => exact ⟨0, rfl⟩
  | waits => exact ⟨0, rfl⟩
  | give _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [runProcess, hn]⟩
  | own hsrc _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [runProcess, hsrc, hn]⟩
  | hear hsrc _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [runProcess, hsrc, hn]⟩
  | begin _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [runProcess, hn]⟩
  | settle _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [runProcess, hn]⟩

/-! ## Fuel-bounded execution of a protocol -/

/-- Run a protocol's process against `source` for at most `limit` events: its events, in
order, and how it ends; none where the limit is reached or the source has no answer. -/
def runProtocol (source : Source M) {A : Type} :
    Protocol M A → Nat → Option (List (Event M) × GEnd A)
  | .done a, _ => some ([], .returned a)
  | .halt (who, why), _ => some ([], .stopped who why)
  | .call _ _, 0 => none
  | .call (.flow kind giver getters at_ τ x) k, n + 1 =>
      (runProtocol source (k ()) n).map fun out =>
        (.flow kind giver getters at_ τ x :: out.1, out.2)
  | .call (.given kind owner hearers at_ _ _ τ) k, n + 1 =>
      match source at_ τ with
      | some v =>
          (runProtocol source (k v) n).map fun out =>
            (.given kind owner hearers at_ τ v :: out.1, out.2)
      | none => none

/-- Soundness of `runProtocol`: what it gives is a run of the protocol against the source. -/
theorem runProtocol_sound (source : Source M) {A : Type} :
    ∀ (limit : Nat) (p : Protocol M A) {events : List (Event M)} {e : GEnd A},
      runProtocol M source p limit = some (events, e) → GRun M source p events e
  | limit, .done _, _, _, ran => by
      cases limit <;> (simp only [runProtocol] at ran; cases ran; exact .done)
  | limit, .halt (_, _), _, _, ran => by
      cases limit <;> (simp only [runProtocol] at ran; cases ran; exact .halt)
  | 0, .call _ _, _, _, ran => by simp only [runProtocol] at ran; cases ran
  | n + 1, .call (.flow kind giver getters at_ τ x) k, _, _, ran => by
      simp only [runProtocol] at ran
      cases rest : runProtocol M source (k ()) n with
      | none => rw [rest] at ran; cases ran
      | some out =>
          rw [rest] at ran
          cases ran
          exact .flow (runProtocol_sound source n (k ()) rest)
  | n + 1, .call (.given kind owner hearers at_ ins payload τ) k, _, _, ran => by
      simp only [runProtocol] at ran
      cases answer : source at_ τ with
      | none => rw [answer] at ran; cases ran
      | some v =>
          rw [answer] at ran
          dsimp only at ran
          cases rest : runProtocol M source (k v) n with
          | none => rw [rest] at ran; cases ran
          | some out =>
              rw [rest] at ran
              cases ran
              exact .given answer (runProtocol_sound source n (k v) rest)

end

/-! ## Fuel-bounded two-role interactive scheduler -/

section InteractiveScheduler
variable {V : Vocabulary} (M : Model V)

/-- Attempt one network step for a single role `r` against `(pending, source)`. -/
def stepOneRole {A : Type} (source : Source M) (r : Role)
    (p : Program M A) (pending : Pending M) :
    Option (Program M A × Pending M × Happened M) :=
  match p with
  | .done _ => none
  | .halt _ => none
  | .call (.give kind getters at_ τ x) k =>
      some (k (), pending.post M at_ getters ⟨r, kind, τ, x⟩, .gave r kind getters at_ τ x)
  | .call (.get kind giver at_ τ) k =>
      match pending at_ r with
      | some ⟨sender, kind', τ', x⟩ =>
          if h : sender = giver ∧ kind' = kind ∧ τ' = τ then
            some (k (cast (congrArg M.Val h.2.2) x), pending.take M at_ r,
              .got r kind giver at_ τ (cast (congrArg M.Val h.2.2) x))
          else none
      | none => none
  | .call (.own kind _ at_ _ _ τ) k =>
      (source at_ τ).map fun v => (k v, pending, .owned r kind at_ τ v)
  | .call (.hear kind owner at_ τ) k =>
      (source at_ τ).map fun v => (k v, pending, .heard r kind owner at_ τ v)
  | .call (.begin at_) k =>
      some (k 0, pending, .began r at_)
  | .call (.settle at_) k =>
      some (k (), pending, .settled r at_)

/-- Convert a quiescent or fuel-exhausted role process into its `Outcome`. -/
def roleOutcome {A : Type} (fuelExhausted : Bool) : Program M A → Outcome A
  | .done a => .ended (.returned a)
  | .halt why => .ended (.stopped why)
  | .call (.get _ _ at_ _) _ => if fuelExhausted then .limit else .ended (.blocked at_)
  | .call _ _ => .limit

/-- Deterministically schedule two online roles `r1` and `r2` together for at most `limit`
total steps against a shared `Pending` network and `Source`. -/
def runInteractiveAux {A B : Type} (source : Source M) (r1 r2 : Role) :
    Program M A → Program M B → Pending M → Nat →
    Outcome A × Outcome B × List (Happened M)
  | p1, p2, _, 0 => (roleOutcome M true p1, roleOutcome M true p2, [])
  | p1, p2, pending, n + 1 =>
      match stepOneRole M source r1 p1 pending with
      | some (p1', pending', ev) =>
          let (o1, o2, rec) := runInteractiveAux source r1 r2 p1' p2 pending' n
          (o1, o2, ev :: rec)
      | none =>
          match stepOneRole M source r2 p2 pending with
          | some (p2', pending', ev) =>
              let (o1, o2, rec) := runInteractiveAux source r1 r2 p1 p2' pending' n
              (o1, o2, ev :: rec)
          | none =>
              (roleOutcome M false p1, roleOutcome M false p2, [])

/-- Run two projected roles of an interactive protocol against `source` starting from an empty
network, for at most `limit` steps. -/
def runInteractive {A B : Type} (source : Source M) (r1 r2 : Role)
    (p1 : Program M A) (p2 : Program M B) (limit : Nat) :
    Outcome A × Outcome B × List (Happened M) :=
  runInteractiveAux M source r1 r2 p1 p2 (Pending.empty M) limit

end InteractiveScheduler

end Zkc.Core
