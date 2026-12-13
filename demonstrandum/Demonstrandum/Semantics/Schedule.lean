module

public import Demonstrandum.Semantics.Exits

/-!
# Comparing the order of effects in two processes

Matching public results do not determine the schedule of a run. Record every
exchange of two operations separately from the law used to justify it. The label
on exits specifies what an observer can distinguish.
-/

namespace Demonstrandum

@[expose] public section

open Quod.Datum OracleSpec OracleComp

variable {v : Vocabulary} {I : Interpretation v} {α β γ Label : Type}

/-- A comparison of two processes, before choosing any handler. A common operation
requires the comparison at every reply. An exchange names two independent requests,
neither of which needs the other's reply. The continuations still receive both
replies in their original positions. Use `before` to compose exchanges, including
ones under a common prefix. -/
inductive Schedule (allowed : Operation I → Operation I → Prop) (label : Ending → Label) :
    {α β : Type} → (α → β → Prop) → Process I α → Process I β → Prop where
  | done {α β : Type} {R : α → β → Prop} {x y} (result : R x y) :
      Schedule allowed label R (pure x) (pure y)
  | ends {α β : Type} {R : α → β → Prop} {a b} (same : label a = label b) :
      Schedule allowed label R (exit a) (exit b)
  | step {α β : Type} {R : α → β → Prop} (op : Operation I)
      {f : El I.carrier op.reply → Process I α} {g : El I.carrier op.reply → Process I β}
      (rest : ∀ x, Schedule allowed label R (f x) (g x)) :
      Schedule allowed label R (perform op >>= f) (perform op >>= g)
  | exchange {α : Type} (a b : Operation I) (can : allowed a b)
      (k : El I.carrier a.reply → El I.carrier b.reply → Process I α) :
      Schedule allowed label Eq
        (perform a >>= fun x => perform b >>= fun y => k x y)
        (perform b >>= fun y => perform a >>= fun x => k x y)
  | before {α β : Type} {R : α → β → Prop} {p q : Process I α} {r : Process I β}
      (order : Schedule allowed label Eq p q) (rest : Schedule allowed label R q r) :
      Schedule allowed label R p r

namespace Schedule

variable {allowed : Operation I → Operation I → Prop} {label : Ending → Label}
  {m : Type → Type} [Monad m] (world : QueryImpl (operations I) m)

/-- Compare the named replies in the world monad. In a state monad this requires
the same final state as well, for every initial state. -/
def Commutes (a b : Operation I) : Prop :=
  (world a >>= fun x => world b >>= fun y => pure (x, y)) =
  (world b >>= fun y => world a >>= fun x => pure (x, y))

/-- The final computation may use the result on success or the chosen label on exit.
The effects of the handler up to that point remain visible in both cases. -/
def observe (label : Ending → Label) (program : Process I α)
    (success : α → m γ) (failure : Label → m γ) : m γ := do
  match ← (simulateQ (withExits world) program).run with
  | .ok x => success x
  | .error e => failure (label e)

variable [LawfulMonad m]

private theorem onExit (e : Ending) (ok : α → m γ) (fail : Label → m γ) :
    observe world label (exit e) ok fail = fail (label e) := by
  unfold observe exit
  erw [withExits_exit_bind]
  simp

private theorem onStep (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (ok : α → m γ) (fail : Label → m γ) :
    observe world label (perform op >>= k) ok fail =
      world op >>= fun x => observe world label (k x) ok fail := by
  unfold observe perform
  erw [withExits_operation_bind]
  simp only [bind_assoc]

/-- An allowed exchange must commute in this world. Every use of successful
results must respect the relation. The equality includes the handler's effects. -/
theorem observe_eq (law : ∀ a b, allowed a b → Commutes world a b)
    {R : α → β → Prop} {p : Process I α} {q : Process I β}
    (steps : Schedule allowed label R p q) (left : α → m γ) (right : β → m γ)
    (fail : Label → m γ) (agree : ∀ x y, R x y → left x = right y) :
    observe world label p left fail = observe world label q right fail := by
  induction steps with
  | done h => simpa [observe] using agree _ _ h
  | ends same => rw [onExit, onExit, same]
  | step op _ ih =>
    rw [onStep, onStep]
    exact congrArg (world op >>= ·) (funext fun x => ih x right agree)
  | exchange a b can k =>
    have same : left = right := funext fun x => agree x x rfl
    subst right
    have exchange := congrArg (fun action => action >>= fun pair =>
      observe world label (k pair.1 pair.2) left fail) (law a b can)
    simp only [bind_assoc, pure_bind, onStep] at exchange ⊢
    exact exchange
  | before _ _ first second =>
    exact (first left (by rintro x _ rfl; rfl)).trans (second right agree)

end Schedule

end

end Demonstrandum
