module

public import Zkc.Core.Process.Process

@[expose] public section

/-!
A process follows an automaton over its effects.

`Process.Follows permitted allowed next onDone onHalt q p`: on every path of permitted replies
from the state `q`, each effect is one that the automaton allows there (`allowed q op`, a
proposition) and moves it by the effect and its reply (`next q op reply`), and a result and a
stop meet conditions of the state reached. A fact about a process that depends on where the
path is (before, inside or after an attempt's body; what was asked so far; what was received)
is such an automaton, and has its sequencing, its map of results, its change of stops and its
iteration from the lemmas here, once; its lifting under a channel is in `Process/Channel.lean`
(`Process.Follows.under`). The automaton of one state that allows the effects that satisfy a
condition is `Process.Each` (`Process/Each.lean`), by definition. Nothing here depends on a
vocabulary.

The allowance is a proposition and not a decision, so a condition that nothing decides (that a
payload is valid in a model) is an automaton. The move reads the reply, so a state can hold
what the process was given: the number of an attempt, a message that it got, a coin that it
heard.
-/

namespace Zkc.Core

variable {S : Sig} {H A B Q : Type}

/-- **On every path of permitted replies, from the state `q`, each effect is one that the
automaton allows there, and the effect and its reply move it; a result and a stop meet
conditions of the state reached.** -/
def Process.Follows (permitted : ∀ op, S.Reply op → Prop) (allowed : Q → S.Op → Prop)
    (next : Q → (op : S.Op) → S.Reply op → Q) (onDone : Q → A → Prop) (onHalt : Q → H → Prop) :
    Q → Process S H A → Prop
  | q, .done a => onDone q a
  | q, .halt why => onHalt q why
  | q, .call op k => allowed q op ∧
      ∀ reply, permitted op reply →
        Process.Follows permitted allowed next onDone onHalt (next q op reply) (k reply)

namespace Process.Follows

variable {permitted : ∀ op, S.Reply op → Prop} {allowed : Q → S.Op → Prop}
  {next : Q → (op : S.Op) → S.Reply op → Q} {onHalt : Q → H → Prop}

/-- Sequencing: the first process's results, at the state that it returns in, are those from
which the rest follows. -/
theorem bind_iff {onDone : Q → B → Prop} (f : A → Process S H B) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.bind f) ↔
        Process.Follows permitted allowed next
          (fun q' a => Process.Follows permitted allowed next onDone onHalt q' (f a)) onHalt q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        bind_iff f (k reply) (next q op reply))

/-- Weaker conditions: fewer replies permitted, more effects allowed, and weaker conditions on
the results and the stops. -/
theorem mono {permitted' : ∀ op, S.Reply op → Prop} {allowed' : Q → S.Op → Prop}
    {onDone onDone' : Q → A → Prop} {onHalt' : Q → H → Prop}
    (replies : ∀ op reply, permitted' op reply → permitted op reply)
    (effects : ∀ q op, allowed q op → allowed' q op)
    (done : ∀ q a, onDone q a → onDone' q a) (halt : ∀ q why, onHalt q why → onHalt' q why) :
    ∀ (p : Process S H A) (q : Q), Process.Follows permitted allowed next onDone onHalt q p →
      Process.Follows permitted' allowed' next onDone' onHalt' q p
  | .done a, q, h => done q a h
  | .halt why, q, h => halt q why h
  | .call op k, q, h =>
      ⟨effects q op h.1, fun reply ok =>
        mono replies effects done halt (k reply) _ (h.2 reply (replies op reply ok))⟩

/-- Sequencing: what follows the first part follows from the state that it returns in. -/
theorem bind {onDone : Q → A → Prop} {onDone' : Q → B → Prop} {f : A → Process S H B}
    {p : Process S H A} {q : Q} (first : Process.Follows permitted allowed next onDone onHalt q p)
    (rest : ∀ q' a, onDone q' a → Process.Follows permitted allowed next onDone' onHalt q' (f a)) :
    Process.Follows permitted allowed next onDone' onHalt q (p.bind f) :=
  (bind_iff f p q).mpr
    (mono (fun _ _ ok => ok) (fun _ _ ok => ok) rest (fun _ _ stop => stop) p q first)

/-- A map of the results. -/
theorem map_iff {onDone : Q → B → Prop} (f : A → B) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.map f) ↔
        Process.Follows permitted allowed next (fun q' a => onDone q' (f a)) onHalt q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        map_iff f (k reply) (next q op reply))

/-- A change of the stops. -/
theorem mapHalt_iff {H' : Type} {onDone : Q → A → Prop} {onHalt : Q → H' → Prop} (f : H → H') :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.mapHalt f) ↔
        Process.Follows permitted allowed next onDone (fun q' why => onHalt q' (f why)) q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        mapHalt_iff f (k reply) (next q op reply))

/-- A recovery: the stops are those from which the recovery follows, at the state that the
process stopped in. -/
theorem recover_iff {H' : Type} {onDone : Q → A → Prop} {onHalt : Q → H' → Prop}
    (f : H → Process S H' A) :
    ∀ (p : Process S H A) (q : Q),
      Process.Follows permitted allowed next onDone onHalt q (p.recover f) ↔
        Process.Follows permitted allowed next onDone
          (fun q' why => Process.Follows permitted allowed next onDone onHalt q' (f why)) q p
  | .done _, _ => Iff.rfl
  | .halt _, _ => Iff.rfl
  | .call op k, q =>
      and_congr Iff.rfl (forall_congr' fun reply => imp_congr_right fun _ =>
        recover_iff f (k reply) (next q op reply))

/-- Iteration: an invariant of the state and the value that each step keeps is kept by the
steps from `start`. -/
theorem iterate {inv : Q → A → Prop} {step : Nat → A → Process S H A}
    (kept : ∀ i q a, inv q a → Process.Follows permitted allowed next inv onHalt q (step i a)) :
    ∀ (count start : Nat) (q : Q) (a : A), inv q a →
      Process.Follows permitted allowed next inv onHalt q (Process.iterate count step start a)
  | 0, _, _, _, holds => holds
  | count + 1, start, q, a, holds =>
      bind (kept start q a holds) fun q' b later => iterate kept count (start + 1) q' b later

end Process.Follows

end Zkc.Core
