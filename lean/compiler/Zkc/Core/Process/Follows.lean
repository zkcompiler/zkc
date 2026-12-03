module

public import Zkc.Core.Process.Channel

@[expose] public section

/-!
A process follows an automaton over its effects.

`Process.Follows permitted step onDone onHalt q p`: on every path of permitted replies from the
state `q`, each effect is one that the automaton allows there (`step q op` is a state) and
moves it, and a result and a stop meet conditions of the state reached. A fact about a process
that depends on where the path is (before, inside or after an attempt's body; what was asked
so far) is such an automaton, and has its sequencing, its map of results and its lifting under
a channel from the lemmas here, once. `Process.Each` is the automaton of one state that allows
the effects that satisfy `here`. Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S T : Sig} {H σ A B Q : Type}

/-- **On every path of permitted replies, from the state `q`, each effect is one that the
automaton allows there and moves it; a result and a stop meet conditions of the state
reached.** -/
def Process.Follows (permitted : ∀ op, S.Reply op → Prop) (step : Q → S.Op → Option Q)
    (onDone : Q → A → Prop) (onHalt : Q → H → Prop) : Q → Process S H A → Prop
  | q, .done a => onDone q a
  | q, .halt why => onHalt q why
  | q, .call op k =>
      match step q op with
      | none => False
      | some q' =>
          ∀ reply, permitted op reply → Process.Follows permitted step onDone onHalt q' (k reply)

namespace Process.Follows

variable {permitted : ∀ op, S.Reply op → Prop} {step : Q → S.Op → Option Q}
  {onHalt : Q → H → Prop}

/-- At an effect: the automaton allows it, and the rest follows from the state that it moves
to, for every permitted reply. -/
theorem call_iff {onDone : Q → A → Prop} {q : Q} {op : S.Op} {k : S.Reply op → Process S H A} :
    (Process.call op k).Follows permitted step onDone onHalt q ↔
      ∃ q', step q op = some q' ∧
        ∀ reply, permitted op reply → (k reply).Follows permitted step onDone onHalt q' := by
  rw [Process.Follows]
  split
  · next none_ => exact ⟨False.elim, fun ⟨_, same, _⟩ => nomatch none_.symm.trans same⟩
  · next q' some_ =>
      exact ⟨fun h => ⟨q', some_, h⟩,
        fun ⟨_, same, h⟩ => Option.some.inj (some_.symm.trans same) ▸ h⟩

/-- Sequencing: what follows the first part follows from the state that it returns in. -/
theorem bind {onDone : Q → A → Prop} {onDone' : Q → B → Prop} {f : A → Process S H B} :
    ∀ (p : Process S H A) (q : Q), p.Follows permitted step onDone onHalt q →
      (∀ q' a, onDone q' a → (f a).Follows permitted step onDone' onHalt q') →
      (p.bind f).Follows permitted step onDone' onHalt q
  | .done a, q, h, rest => rest q a h
  | .halt _, _, h, _ => h
  | .call op k, q, h, rest => by
      obtain ⟨q', moved, later⟩ := call_iff.mp h
      exact call_iff.mpr ⟨q', moved, fun reply allowed =>
        bind (k reply) q' (later reply allowed) rest⟩

/-- A map of the results. -/
theorem map {onDone : Q → B → Prop} (f : A → B) :
    ∀ (p : Process S H A) (q : Q),
      p.Follows permitted step (fun q a => onDone q (f a)) onHalt q →
      (p.map f).Follows permitted step onDone onHalt q
  | .done _, _, h => h
  | .halt _, _, h => h
  | .call op k, q, h => by
      obtain ⟨q', moved, later⟩ := call_iff.mp h
      exact call_iff.mpr ⟨q', moved, fun reply allowed => map f (k reply) q' (later reply allowed)⟩

/-- Weaker conditions on the results and the stops. -/
theorem mono {onDone onDone' : Q → A → Prop} {onHalt' : Q → H → Prop}
    (done : ∀ q a, onDone q a → onDone' q a) (halt : ∀ q why, onHalt q why → onHalt' q why) :
    ∀ (p : Process S H A) (q : Q), p.Follows permitted step onDone onHalt q →
      p.Follows permitted step onDone' onHalt' q
  | .done a, q, h => done q a h
  | .halt why, q, h => halt q why h
  | .call op k, q, h => by
      obtain ⟨q', moved, later⟩ := call_iff.mp h
      exact call_iff.mpr ⟨q', moved, fun reply allowed =>
        mono done halt (k reply) q' (later reply allowed)⟩

/-- **A channel keeps what its clause keeps at one effect**: where, at each effect that the
automaton above allows from `q` to `q'`, the clause runs from `q` to `q'` below with a
permitted reply, the run under the channel follows the automaton below. -/
theorem under {permitted' : ∀ op, T.Reply op → Prop} {step' : Q → T.Op → Option Q}
    (c : Channel S T H σ) {onDone : Q → A → Prop}
    (atEffect : ∀ op s q q', step q op = some q' →
      (c.clause op s).Follows permitted' step' (fun q'' out => q'' = q' ∧ permitted op out.1)
        onHalt q) :
    ∀ (p : Process S H A) (s : σ) (q : Q), p.Follows permitted step onDone onHalt q →
      (c.run p s).Follows permitted' step' (fun q out => onDone q out.1) onHalt q
  | .done _, _, _, h => h
  | .halt _, _, _, h => h
  | .call op k, s, q, h => by
      obtain ⟨q', moved, later⟩ := call_iff.mp h
      exact bind _ q (atEffect op s q q' moved) fun q'' out held => by
        obtain ⟨rfl, allowed⟩ := held
        exact under c atEffect (k out.1) out.2 q'' (later out.1 allowed)

end Process.Follows

end Zkc.Core
