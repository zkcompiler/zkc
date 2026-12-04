module

public import Zkc.Core.Process.Channel

@[expose] public section

/-!
Paths of a process, and the run of a process under a channel taken apart.

`Path p steps e`: the process `p`, answered by the replies of `steps` in order, ends with `e`:
it returns a result, it stops, or it asks an effect that `steps` does not answer. It names no
source and no role. Each relation of runs is such a path with a condition on its steps and a
reading of them (`World/RunsAsPaths.lean`): a run of a protocol against a source, a run of a
role alone and a legal prefix of one, and a run of a role that is given its messages.

`Path.bind`: a path of `p.bind f` is a returning path of `p` followed by a path of `f` at its
result, or a path of `p` that does not return. `Process.Follows.on_path`: what an automaton
asks on every path of a process holds on one path, at the state that its moves reach along
it (`Process.stateAlong`): the condition of its result or of its stop, and where the path
arrives at an effect, that the automaton allows it (`Process.Follows.at_path`). `Process.pathBy`: the
path that a choice of replies gives, by a function (`Process.pathBy_path`).

`Carried c s upper lower s'`: along the steps `upper` of the process above, the channel `c`
from the state `s` asks and is answered `lower` below and ends in the state `s'`: each step
above is a returning path of the channel's clause. `Channel.run_returned`,
`Channel.run_stopped`: a path of the process under the channel is a path of the process and
what the channel carried along it. One induction, for every channel; what a line then owes
about runs is about one clause.

Parts of a path: the state along steps and then more (`Process.stateAlong_append`); a
returning path of a process with mapped results is one of the process
(`Process.Path.returned_of_map`); the steps of a path before one of them arrive at its effect
(`Process.Path.arrives`); what a channel carried has, at each step above, a returning path of
its clause with that step's reply (`Channel.Carried.at`); and a returning path of an effect
that is asked as it is, is that one step (`Process.Path.of_passed`). Nothing here depends on a
vocabulary.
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

/-- The state that an automaton's moves reach along the steps of a path. -/
def Process.stateAlong {Q : Type} (next : Q → (op : S.Op) → S.Reply op → Q) :
    Q → List (Process.Step S) → Q
  | q, [] => q
  | q, step :: rest => Process.stateAlong next (next q step.1 step.2) rest

/-- **What holds on every path holds on a path**: a process that follows an automaton from a
state, on a path of permitted replies, meets at the state that the automaton's moves reach
along the path the condition of how the path ends: of its result, of its stop, or, where it
ends at an effect, that the automaton allows the effect there. -/
theorem Process.Follows.on_path {Q : Type} {permitted : ∀ op, S.Reply op → Prop}
    {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
    {onDone : Q → A → Prop} {onHalt : Q → H → Prop} {e : PathEnd S H A} :
    ∀ {steps : List (Process.Step S)} {p : Process S H A} (q : Q),
      Process.Follows permitted allowed next onDone onHalt q p →
      Process.Path p steps e → (∀ step, step ∈ steps → permitted step.1 step.2) →
      match e with
      | .returned a => onDone (Process.stateAlong next q steps) a
      | .stopped why => onHalt (Process.stateAlong next q steps) why
      | .asks op => allowed (Process.stateAlong next q steps) op
  | [], _, _, follows, path, _ => by
      cases path with
      | done => exact follows
      | halt => exact follows
      | asks => exact follows.1
  | _ :: rest, _, q, follows, path, answered => by
      cases path with
      | step later =>
          exact Process.Follows.on_path (steps := rest) _
            (follows.2 _ (answered _ List.mem_cons_self)) later
            (fun step inside => answered step (List.mem_cons_of_mem _ inside))

/-- **What an automaton allows on every path, it allows where a path arrives**: the case of
`Process.Follows.on_path` at a path that ends at an effect. -/
theorem Process.Follows.at_path {Q : Type} {permitted : ∀ op, S.Reply op → Prop}
    {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
    {onDone : Q → A → Prop} {onHalt : Q → H → Prop} {op : S.Op}
    {steps : List (Process.Step S)} {p : Process S H A} (q : Q)
    (follows : Process.Follows permitted allowed next onDone onHalt q p)
    (path : Process.Path p steps (.asks op))
    (answered : ∀ step, step ∈ steps → permitted step.1 step.2) :
    allowed (Process.stateAlong next q steps) op :=
  Process.Follows.on_path q follows path answered

/-- **The path that chosen replies give, to a number of steps**: the steps and how it ends,
where each effect is answered by the choice until the number runs out or the choice gives
nothing. Computable, so a path of a closed process is an evaluation. -/
def Process.pathBy (choose : (op : S.Op) → Option (S.Reply op)) :
    Process S H A → Nat → List (Process.Step S) × PathEnd S H A
  | .done a, _ => ([], .returned a)
  | .halt why, _ => ([], .stopped why)
  | .call op _, 0 => ([], .asks op)
  | .call op k, n + 1 =>
      match choose op with
      | some reply =>
          ((⟨op, reply⟩ : Process.Step S) :: (Process.pathBy choose (k reply) n).1,
            (Process.pathBy choose (k reply) n).2)
      | none => ([], .asks op)

/-- What `Process.pathBy` gives is a path of the process. -/
theorem Process.pathBy_path (choose : (op : S.Op) → Option (S.Reply op)) :
    ∀ (p : Process S H A) (n : Nat),
      Process.Path p (p.pathBy choose n).1 (p.pathBy choose n).2
  | .done _, _ => .done
  | .halt _, _ => .halt
  | .call _ _, 0 => .asks
  | .call op k, n + 1 => by
      unfold Process.pathBy
      cases chosen : choose op with
      | none => exact .asks
      | some reply => exact .step (Process.pathBy_path choose (k reply) n)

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

/-! ## Parts of a path -/

/-- The state that an automaton's moves reach along steps and then more. -/
theorem Process.stateAlong_append {Q : Type} (next : Q → (op : S.Op) → S.Reply op → Q) :
    ∀ (first rest : List (Process.Step S)) (q : Q),
      Process.stateAlong next q (first ++ rest) =
        Process.stateAlong next (Process.stateAlong next q first) rest
  | [], _, _ => rfl
  | step :: first, rest, q => Process.stateAlong_append next first rest (next q step.1 step.2)

/-- A returning path of a process with its results mapped is a returning path of the
process. -/
theorem Process.Path.returned_of_map {f : A → B} :
    ∀ {p : Process S H A} {steps : List (Process.Step S)} {b : B},
      Process.Path (p.map f) steps (.returned b) →
      ∃ a, Process.Path p steps (.returned a) ∧ f a = b
  | .done a, _, _, path => by
      cases path
      exact ⟨a, .done, rfl⟩
  | .halt _, _, _, path => nomatch path
  | .call _ _, _, _, path => by
      cases path with
      | step later =>
          obtain ⟨a, path', same⟩ := Process.Path.returned_of_map later
          exact ⟨a, .step path', same⟩

/-- **The steps of a path before one of them arrive at its effect.** -/
theorem Process.Path.arrives {e : PathEnd S H A} :
    ∀ {pre : List (Process.Step S)} {p : Process S H A} {step : Process.Step S}
      {post : List (Process.Step S)},
      Process.Path p (pre ++ step :: post) e → Process.Path p pre (.asks step.1)
  | [], _, _, _, path => by
      cases path with
      | step _ => exact .asks
  | _ :: _, _, _, _, path => by
      cases path with
      | step later => exact .step (Process.Path.arrives later)

/-- **What a channel carried along the steps of a process, at one of them**: a returning path
of its clause at that step's effect, from some state, with that step's reply and some state
after. The two states are not said to be the ones that the channel had there. -/
theorem Channel.Carried.at {T : Sig} {σ : Type} {c : Channel S T H σ} :
    ∀ {pre : List (Process.Step S)} {s : σ} {op : S.Op} {reply : S.Reply op}
      {post : List (Process.Step S)} {lower : List (Process.Step T)} {s' : σ},
      Channel.Carried c s (pre ++ ⟨op, reply⟩ :: post) lower s' →
      ∃ s₁ s₂ lower₁, Process.Path (c.clause op s₁) lower₁ (.returned (reply, s₂))
  | [], _, _, _, _, _, _, carried => by
      cases carried with
      | cons here _ => exact ⟨_, _, _, here⟩
  | _ :: _, _, _, _, _, _, _, carried => by
      cases carried with
      | cons _ rest => exact Channel.Carried.at rest

/-- A returning path of an effect that is asked as it is, with a state beside its reply: that
one step. What the clause of a channel that passes an effect below has. -/
theorem Process.Path.of_passed {op : S.Op} {s : σ} {lower : List (Process.Step S)}
    {reply : S.Reply op} {s' : σ}
    (path : Process.Path (H := H) (.call op fun v => .done (v, s)) lower
      (.returned (reply, s'))) : lower = [⟨op, reply⟩] := by
  cases path with
  | step later =>
      cases later
      rfl

end Zkc.Core
