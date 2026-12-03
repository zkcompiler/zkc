module

public import Zkc.Core.Process.Paths

@[expose] public section

/-!
A process that does what another does until it stops.

`Process.Within permitted early R p q`: along every path of permitted replies the process `p`
asks the effects that `q` asks, in the same order; where both return, their results are
related by `R`; where both stop, they stop with one stop; and `p` may stop where `q` goes on,
with a stop that `early` holds of. The results may be of two types, so a state that one of the
two carries and the other does not is in the relation.

It is what one way of computing owes another that computes more lazily: the first may fail
where it computes, before the second has computed anything. It is kept by sequencing
(`Process.Within.bind`), by a map of the results, and from weaker conditions. On a path
(`Process.Path`): a returning path of `p` is a returning path of `q` with a related result
(`Process.Within.returned`), and a path of `p` that arrives at an effect is a path of `q` that
arrives at it (`Process.Within.asks`).

Three facts of paths that a use of it under a channel needs are here too: a returning path of
a process with mapped results is one of the process (`Process.Path.returned_of_map`); the
steps of a path before one of them arrive at its effect (`Process.Path.arrives`); and what a
channel carried along the steps of a process has, at each step, a returning path of its clause
with that step's reply (`Channel.Carried.at`). Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S : Sig} {H A B C D : Type}

/-- **A process does what another does until it stops**, on every path of permitted
replies. -/
inductive Process.Within (permitted : ∀ op, S.Reply op → Prop) (early : H → Prop)
    (R : A → B → Prop) : Process S H A → Process S H B → Prop where
  | done {a : A} {b : B} (related : R a b) : Within permitted early R (.done a) (.done b)
  | halt (why : H) : Within permitted early R (.halt why) (.halt why)
  | stops {why : H} (first : early why) (q : Process S H B) :
      Within permitted early R (.halt why) q
  | call (op : S.Op) {k : S.Reply op → Process S H A} {k' : S.Reply op → Process S H B}
      (next : ∀ reply, permitted op reply → Within permitted early R (k reply) (k' reply)) :
      Within permitted early R (.call op k) (.call op k')

namespace Process.Within

variable {permitted : ∀ op, S.Reply op → Prop} {early : H → Prop}

/-- Sequencing: where the first parts are within, and what follows related results is. -/
theorem bind {R : A → B → Prop} {R' : C → D → Prop} {p : Process S H A} {q : Process S H B}
    {f : A → Process S H C} {g : B → Process S H D} (first : Within permitted early R p q)
    (rest : ∀ a b, R a b → Within permitted early R' (f a) (g b)) :
    Within permitted early R' (p.bind f) (q.bind g) := by
  induction first with
  | done related => exact rest _ _ related
  | halt why => exact .halt why
  | stops first q => exact .stops first _
  | call op _ ih => exact .call op fun reply ok => ih reply ok

/-- A weaker relation of the results, and more stops allowed first. -/
theorem mono {R R' : A → B → Prop} {early' : H → Prop} {p : Process S H A} {q : Process S H B}
    (within : Within permitted early R p q) (results : ∀ a b, R a b → R' a b)
    (stops_ : ∀ why, early why → early' why) : Within permitted early' R' p q := by
  induction within with
  | done related => exact .done (results _ _ related)
  | halt why => exact .halt why
  | stops first q => exact .stops (stops_ _ first) q
  | call op _ ih => exact .call op fun reply ok => ih reply ok

/-- The results mapped. -/
theorem map {R : A → B → Prop} {R' : C → D → Prop} {p : Process S H A} {q : Process S H B}
    (within : Within permitted early R p q) (f : A → C) (g : B → D)
    (related : ∀ a b, R a b → R' (f a) (g b)) :
    Within permitted early R' (p.map f) (q.map g) := by
  induction within with
  | done kept => exact .done (related _ _ kept)
  | halt why => exact .halt why
  | stops first q => exact .stops first _
  | call op _ ih => exact .call op fun reply ok => ih reply ok

/-- **A returning path of the first is a returning path of the second**, with a related
result, where the path's replies are permitted. -/
theorem returned {R : A → B → Prop} :
    ∀ {steps : List (Process.Step S)} {p : Process S H A} {q : Process S H B} {a : A},
      Within permitted early R p q → Process.Path p steps (.returned a) →
      (∀ step, step ∈ steps → permitted step.1 step.2) →
      ∃ b, Process.Path q steps (.returned b) ∧ R a b
  | [], _, _, _, within, path, _ => by
      cases path
      cases within with
      | done related => exact ⟨_, .done, related⟩
  | _ :: rest, _, _, _, within, path, answered => by
      cases path with
      | step later =>
          cases within with
          | call op next =>
              obtain ⟨b, path', related⟩ := returned (steps := rest)
                (next _ (answered _ List.mem_cons_self)) later
                (fun step inside => answered step (List.mem_cons_of_mem _ inside))
              exact ⟨b, .step path', related⟩

/-- **A path of the first that arrives at an effect is a path of the second that arrives at
it.** -/
theorem asks {R : A → B → Prop} {op : S.Op} :
    ∀ {steps : List (Process.Step S)} {p : Process S H A} {q : Process S H B},
      Within permitted early R p q → Process.Path p steps (.asks op) →
      (∀ step, step ∈ steps → permitted step.1 step.2) → Process.Path q steps (.asks op)
  | [], _, _, within, path, _ => by
      cases path
      cases within with
      | call op next => exact .asks
  | _ :: rest, _, _, within, path, answered => by
      cases path with
      | step later =>
          cases within with
          | call op next =>
              exact .step (asks (steps := rest) (next _ (answered _ List.mem_cons_self)) later
                (fun step inside => answered step (List.mem_cons_of_mem _ inside)))

end Process.Within

/-! ## Parts of a path -/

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
of its clause at that step's effect, with that step's reply. -/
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

end Zkc.Core
