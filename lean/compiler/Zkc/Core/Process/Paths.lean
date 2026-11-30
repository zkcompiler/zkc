module

public import Zkc.Core.Process.Channel

@[expose] public section

/-!
Paths of a process, and the run of a process under a channel taken apart.

`Path p steps e`: the process `p`, answered by the replies of `steps` in order, ends with `e`:
it returns a result, it stops, or it asks an effect that `steps` does not answer. It names no
source and no role. A run of a role that is given its messages is such a path with a condition
on its steps (`Served.iff_path`, `World/Restricted.lean`); the run of a protocol against a
source and the run of a role alone are relations of their own, not yet stated as paths.

`Path.bind`: a path of `p.bind f` is a returning path of `p` followed by a path of `f` at its
result, or a path of `p` that does not return.

`Carried c s upper lower s'`: along the steps `upper` of the process above, the channel `c`
from the state `s` asks and is answered `lower` below and ends in the state `s'`: each step
above is a returning path of the channel's clause. `Channel.run_returned`,
`Channel.run_stopped`: a path of the process under the channel is a path of the process and
what the channel carried along it. One induction, for every channel; what a line then owes
about runs is about one clause. Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S T : Sig} {H σ A B : Type}

/-- An effect with its reply. -/
abbrev Process.Step (S : Sig) := (op : S.Op) × S.Reply op

/-- How a path ends: with a result, with a stop, or at an effect that is not answered. -/
inductive PathEnd (S : Sig) (H A : Type) where
  | returned (a : A)
  | stopped (why : H)
  | asks (op : S.Op)

/-- The ending of a path that does not return, at another type of result. -/
def PathEnd.recast : PathEnd S H A → Option (PathEnd S H B)
  | .returned _ => none
  | .stopped why => some (.stopped why)
  | .asks op => some (.asks op)

/-- A path of a process: the replies that it is given, in order, and how it ends. -/
inductive Process.Path : Process S H A → List (Process.Step S) → PathEnd S H A → Prop where
  | done {a} : Process.Path (.done a) [] (.returned a)
  | halt {why} : Process.Path (.halt why) [] (.stopped why)
  | asks {op k} : Process.Path (.call op k) [] (.asks op)
  | step {op k reply steps e} : Process.Path (k reply) steps e → Process.Path (.call op k) (⟨op, reply⟩ :: steps) e

/-- **A path of a sequence**: a returning path of the first part followed by a path of the rest,
or a path of the first part that does not return. -/
theorem Process.Path.bind (p : Process S H A) (f : A → Process S H B) :
    ∀ {steps : List (Process.Step S)} {e : PathEnd S H B}, Process.Path (p.bind f) steps e ↔
      (∃ first rest a, Process.Path p first (.returned a) ∧ Process.Path (f a) rest e ∧ steps = first ++ rest) ∨
      (∃ e', Process.Path p steps e' ∧ e'.recast = some e) := by
  induction p with
  | done a =>
      intro steps e
      constructor
      · exact fun path => .inl ⟨[], steps, a, .done, path, rfl⟩
      · rintro (⟨first, rest, a', first_, rest_, rfl⟩ | ⟨e', path, recast⟩)
        · cases first_; exact rest_
        · cases path; cases recast
  | halt why =>
      intro steps e
      constructor
      · intro path
        cases path
        exact .inr ⟨.stopped why, .halt, rfl⟩
      · rintro (⟨first, rest, a', first_, _, _⟩ | ⟨e', path, recast⟩)
        · cases first_
        · cases path; cases recast; exact .halt
  | call op k ih =>
      intro steps e
      constructor
      · intro path
        cases path with
        | asks => exact .inr ⟨.asks op, .asks, rfl⟩
        | step tail =>
            rcases (ih _).mp tail with ⟨first, rest, a, first_, rest_, rfl⟩ | ⟨e', path', recast⟩
            · exact .inl ⟨_ :: first, rest, a, .step first_, rest_, rfl⟩
            · exact .inr ⟨e', .step path', recast⟩
      · rintro (⟨first, rest, a, first_, rest_, rfl⟩ | ⟨e', path, recast⟩)
        · cases first_ with
          | step tail => exact .step ((ih _).mpr (.inl ⟨_, rest, a, tail, rest_, rfl⟩))
        · cases path with
          | asks => cases recast; exact .asks
          | step tail => exact .step ((ih _).mpr (.inr ⟨e', tail, recast⟩))

/-- What a channel asks and is answered below along the steps of the process above, and the
state that it ends in. -/
inductive Channel.Carried (c : Channel S T H σ) : σ → List (Process.Step S) → List (Process.Step T) → σ → Prop where
  | nil {s} : Channel.Carried c s [] [] s
  | cons {s op reply s₁ lower upper rest s'} :
      Process.Path (c.clause op s) lower (.returned (reply, s₁)) → Channel.Carried c s₁ upper rest s' →
      Channel.Carried c s (⟨op, reply⟩ :: upper) (lower ++ rest) s'

/-- **A returning path under a channel** is a returning path of the process and what the channel
carried along it. -/
theorem Channel.run_returned (c : Channel S T H σ) (p : Process S H A) :
    ∀ {s : σ} {lower : List (Process.Step T)} {a : A} {s' : σ},
      Process.Path (c.run p s) lower (.returned (a, s')) ↔
        ∃ upper, Process.Path p upper (.returned a) ∧ Channel.Carried c s upper lower s' := by
  induction p with
  | done a₀ =>
      intro s lower a s'
      constructor
      · intro path
        cases path
        exact ⟨[], .done, .nil⟩
      · rintro ⟨upper, path, carried⟩
        cases path
        cases carried
        exact .done
  | halt why =>
      intro s lower a s'
      constructor
      · intro path; cases path
      · rintro ⟨upper, path, _⟩; cases path
  | call op k ih =>
      intro s lower a s'
      show Process.Path ((c.clause op s).bind fun out => c.run (k out.1) out.2) lower _ ↔ _
      rw [Process.Path.bind]
      constructor
      · rintro (⟨first, rest, out, first_, rest_, rfl⟩ | ⟨e', _, recast⟩)
        · obtain ⟨upper, path, carried⟩ := (ih out.1).mp rest_
          exact ⟨_ :: upper, .step path, .cons first_ carried⟩
        · cases e' <;> cases recast
      · rintro ⟨upper, path, carried⟩
        cases path with
        | step tail =>
            cases carried with
            | cons first_ rest_ => exact .inl ⟨_, _, _, first_, (ih _).mpr ⟨_, tail, rest_⟩, rfl⟩

/-- **A stopping path under a channel**: the process stopped, or the channel's clause stopped at
an effect that the process asked. -/
theorem Channel.run_stopped (c : Channel S T H σ) (p : Process S H A) :
    ∀ {s : σ} {lower : List (Process.Step T)} {why : H},
      Process.Path (c.run p s) lower (.stopped why) ↔
        (∃ upper s', Process.Path p upper (.stopped why) ∧ Channel.Carried c s upper lower s') ∨
        (∃ upper op s₁ before last, Process.Path p upper (.asks op) ∧ Channel.Carried c s upper before s₁ ∧
          Process.Path (c.clause op s₁) last (.stopped why) ∧ lower = before ++ last) := by
  induction p with
  | done a₀ =>
      intro s lower why
      constructor
      · intro path; cases path
      · rintro (⟨upper, s', path, _⟩ | ⟨upper, op, s₁, before, last, path, _⟩) <;> cases path
  | halt why₀ =>
      intro s lower why
      constructor
      · intro path
        cases path
        exact .inl ⟨[], s, .halt, .nil⟩
      · rintro (⟨upper, s', path, carried⟩ | ⟨upper, op, s₁, before, last, path, _⟩)
        · cases path; cases carried; exact .halt
        · cases path
  | call op k ih =>
      intro s lower why
      show Process.Path ((c.clause op s).bind fun out => c.run (k out.1) out.2) lower _ ↔ _
      rw [Process.Path.bind]
      constructor
      · rintro (⟨first, rest, out, first_, rest_, rfl⟩ | ⟨e', path, recast⟩)
        · rcases (ih out.1).mp rest_ with ⟨upper, s', path, carried⟩ |
            ⟨upper, op', s₁, before, last, path, carried, stops, rfl⟩
          · exact .inl ⟨_ :: upper, s', .step path, .cons first_ carried⟩
          · exact .inr ⟨_ :: upper, op', s₁, first ++ before, last, .step path,
              .cons first_ carried, stops, (List.append_assoc _ _ _).symm⟩
        · cases e' with
          | returned _ => cases recast
          | asks _ => cases recast
          | stopped why' =>
              cases recast
              exact .inr ⟨[], op, s, [], lower, .asks, .nil, path, rfl⟩
      · rintro (⟨upper, s', path, carried⟩ | ⟨upper, op', s₁, before, last, path, carried, stops, rfl⟩)
        · cases path with
          | step tail =>
              cases carried with
              | cons first_ rest_ =>
                  exact .inl ⟨_, _, _, first_, (ih _).mpr (.inl ⟨_, _, tail, rest_⟩), rfl⟩
        · cases path with
          | asks =>
              cases carried
              exact .inr ⟨.stopped why, stops, rfl⟩
          | step tail =>
              cases carried with
              | cons first_ rest_ =>
                  exact .inl ⟨_, _, _, first_,
                    (ih _).mpr (.inr ⟨_, _, _, _, _, tail, rest_, stops, rfl⟩),
                    List.append_assoc _ _ _⟩

end Zkc.Core
