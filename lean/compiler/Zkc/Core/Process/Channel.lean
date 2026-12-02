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

/-- **A channel keeps what its clause keeps at one effect.** If at every effect where `here`
holds the channel's clause satisfies the property below and returns a permitted reply, then a
process that satisfies the property above satisfies the property below under the channel. One
induction, for every channel and every such property. -/
theorem Process.Each.under {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop}
    {permitted' : ∀ op, T.Reply op → Prop} {here' : T.Op → Prop} {onHalt : H → Prop}
    (c : Channel S T H σ) {onDone : A → Prop}
    (atEffect : ∀ op s, here op →
      (c.clause op s).Each permitted' here' (fun out => permitted op out.1) onHalt) :
    ∀ (p : Process S H A) (s : σ), p.Each permitted here onDone onHalt →
      (c.run p s).Each permitted' here' (fun out => onDone out.1) onHalt
  | .done _, _, result => result
  | .halt _, _, stopped => stopped
  | .call op k, s, each =>
      Process.Each.bind (atEffect op s each.1) fun out allowed =>
        Process.Each.under c atEffect (k out.1) out.2 (each.2 out.1 allowed)

end Zkc.Core
