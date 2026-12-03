module

public import Zkc.Core.Process.Each
public import Zkc.Core.Process.Process

@[expose] public section

/-!
Channels.

A channel answers each effect of a process by a process of the signature below, from a state.
A clause is `σ → Process T H (Reply × σ)`; a run returns the result with the state and stops
with the stop alone, which does not carry the state. Channels compose (`Channel.over`): the run under two channels composed is the run under
the upper, under the lower (`run_over`). A channel keeps what its clause keeps at one effect
(`Process.Each.under`). Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S T U : Sig} {H σ τ A B : Type}

/-- What answers the effects of `S` by processes of `T`, from a state. -/
structure Channel (S T : Sig) (H σ : Type) where
  clause : (op : S.Op) → σ → Process T H (S.Reply op × σ)

/-- A process under a channel, from a state: the result with the state reached; a stop of the
process, or of a clause, as it is. -/
def Channel.run (c : Channel S T H σ) : Process S H A → σ → Process T H (A × σ)
  | .done a, s => .done (a, s)
  | .halt why, _ => .halt why
  | .call op k, s => (c.clause op s).bind fun out => c.run (k out.1) out.2

/-- The channel that asks every effect below as it is, and keeps its state. -/
def Channel.pass (S : Sig) (H σ : Type) : Channel S S H σ where
  clause op s := .call op fun reply => .done (reply, s)

/-- A channel above another: an effect is answered by the upper channel's clause, run under the
lower channel. The state is the pair. -/
def Channel.over (upper : Channel S T H σ) (lower : Channel T U H τ) : Channel S U H (σ × τ) where
  clause op s := (lower.run (upper.clause op s.1) s.2).map fun out => (out.1.1, out.1.2, out.2)

namespace Channel

/-- The run of a sequence is the sequence of the runs, the state carried. -/
theorem run_bind (c : Channel S T H σ) (p : Process S H A) (f : A → Process S H B) (s : σ) :
    c.run (p.bind f) s = (c.run p s).bind fun out => c.run (f out.1) out.2 := by
  induction p generalizing s with
  | done a => rfl
  | halt why => rfl
  | call op k ih =>
      simp only [Process.bind, Channel.run, Process.bind_assoc]
      exact congrArg _ (funext fun out => ih out.1 out.2)

/-- The run of a process with its results mapped is the run with its results mapped. -/
theorem run_map (c : Channel S T H σ) (p : Process S H A) (f : A → B) (s : σ) :
    c.run (p.map f) s = (c.run p s).map fun out => (f out.1, out.2) := by
  rw [Process.map_eq_bind, Channel.run_bind, Process.map_eq_bind]
  rfl

/-- **A process under two channels composed is the process under the upper, under the
lower.** -/
theorem run_over (upper : Channel S T H σ) (lower : Channel T U H τ) (p : Process S H A)
    (s : σ) (t : τ) :
    (upper.over lower).run p (s, t) =
      (lower.run (upper.run p s) t).map fun out => (out.1.1, out.1.2, out.2) := by
  induction p generalizing s t with
  | done a => rfl
  | halt why => rfl
  | call op k ih =>
      show ((lower.run (upper.clause op s) t).map _).bind _ =
        (lower.run ((upper.clause op s).bind _) t).map _
      rw [Process.bind_map, Channel.run_bind, Process.map_bind]
      exact congrArg _ (funext fun out => ih out.1.1 out.1.2 out.2)

/-- The process under the channel that asks everything below is the process, with the state. -/
theorem run_pass (s : σ) :
    ∀ p : Process S H A, (Channel.pass S H σ).run p s = p.map fun a => (a, s)
  | .done _ => rfl
  | .halt _ => rfl
  | .call op k => by
      simp only [Channel.run, Channel.pass, Process.bind, Process.map]
      exact congrArg _ (funext fun reply => run_pass s (k reply))

end Channel

/-- **A channel keeps an automaton that its clause keeps at one effect.** The state above, the
state below and the channel's state are related by `related`, which is an invariant of the
channel's state where it names it alone. If at every effect that the automaton above allows,
from related states, the channel's clause follows the automaton below and returns a permitted
reply in states that are related again (above, the state that the effect and that reply move
to), then a process that follows the automaton above follows the automaton below under the
channel. One induction, for every channel and every pair of automata. -/
theorem Process.Follows.under {Q Q' : Type} {permitted : ∀ op, S.Reply op → Prop}
    {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
    {permitted' : ∀ op, T.Reply op → Prop} {allowed' : Q' → T.Op → Prop}
    {next' : Q' → (op : T.Op) → T.Reply op → Q'} {onHalt : Q → H → Prop}
    {onHalt' : Q' → H → Prop} {onDone : Q → A → Prop} (c : Channel S T H σ)
    (related : Q → Q' → σ → Prop)
    (atEffect : ∀ op s q q', allowed q op → related q q' s →
      Process.Follows permitted' allowed' next'
        (fun q'' out => permitted op out.1 ∧ related (next q op out.1) q'' out.2) onHalt' q'
        (c.clause op s))
    (halt : ∀ q q' s why, related q q' s → onHalt q why → onHalt' q' why) :
    ∀ (p : Process S H A) (s : σ) (q : Q) (q' : Q'), related q q' s →
      Process.Follows permitted allowed next onDone onHalt q p →
      Process.Follows permitted' allowed' next'
        (fun q'' out => ∃ q₁, related q₁ q'' out.2 ∧ onDone q₁ out.1) onHalt' q' (c.run p s)
  | .done _, _, q, _, holds, result => ⟨q, holds, result⟩
  | .halt why, s, q, q', holds, stopped => halt q q' s why holds stopped
  | .call op k, s, q, q', holds, follows =>
      Process.Follows.bind (atEffect op s q q' follows.1 holds) fun q'' out kept => by
        obtain ⟨replied, again⟩ := kept
        exact Process.Follows.under c related atEffect halt (k out.1) out.2 (next q op out.1) q''
          again (follows.2 out.1 replied)

/-- **A channel keeps what its clause keeps at one effect, with an invariant of its state.** If
at every effect where `here` holds, from a state in `inv`, the channel's clause satisfies the
property below and returns a permitted reply with a state in `inv`, then a process that
satisfies the property above satisfies the property below under the channel from a state in
`inv`: the automaton's lifting at one state, with the relation that names the channel's state
alone. -/
theorem Process.Each.underInv {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop}
    {permitted' : ∀ op, T.Reply op → Prop} {here' : T.Op → Prop} {onHalt : H → Prop}
    (c : Channel S T H σ) (inv : σ → Prop) {onDone : A → Prop}
    (atEffect : ∀ op s, here op → inv s →
      (c.clause op s).Each permitted' here' (fun out => permitted op out.1 ∧ inv out.2) onHalt)
    (p : Process S H A) (s : σ) (holds : inv s) (each : p.Each permitted here onDone onHalt) :
    (c.run p s).Each permitted' here' (fun out => onDone out.1 ∧ inv out.2) onHalt :=
  Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun _ _ kept => by obtain ⟨_, kept, result⟩ := kept; exact ⟨result, kept⟩)
    (fun _ _ stop => stop) _ ()
    (Process.Follows.under c (fun _ _ s => inv s) (fun op s _ _ at_ kept => atEffect op s at_ kept)
      (fun _ _ _ _ _ stop => stop) p s () () holds each)

/-- **A channel keeps what its clause keeps at one effect**, with no condition on the channel's
state. -/
theorem Process.Each.under {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop}
    {permitted' : ∀ op, T.Reply op → Prop} {here' : T.Op → Prop} {onHalt : H → Prop}
    (c : Channel S T H σ) {onDone : A → Prop}
    (atEffect : ∀ op s, here op →
      (c.clause op s).Each permitted' here' (fun out => permitted op out.1) onHalt)
    (p : Process S H A) (s : σ) (each : p.Each permitted here onDone onHalt) :
    (c.run p s).Each permitted' here' (fun out => onDone out.1) onHalt :=
  Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ kept => kept.1) (fun _ stop => stop)
    (Process.Each.underInv c (fun _ => True)
      (fun op s at_ _ => Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
        (fun _ ok => ⟨ok, trivial⟩) (fun _ stop => stop) (atEffect op s at_))
      p s trivial each)

end Zkc.Core
