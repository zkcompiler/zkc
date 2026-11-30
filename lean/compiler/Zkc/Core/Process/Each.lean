module

public import Zkc.Core.Process.Process

@[expose] public section

/-!
What is given at each effect of a process.

`Process.Each permitted here onDone onHalt`: on every path of permitted replies, each effect
satisfies `here`, a result `onDone` and a stop `onHalt`. It is `Process.Every` with a condition
on the effects (`Process.Each.iff_every`). A condition on the permitted replies of an effect ("every
permitted reply here is such") is a condition on the effect, so there is no second one. It is
kept by sequencing, a map of the results, a change of the stops, a recovery, weakening,
conjunction and iteration. The deployment stage's conditions on a role's process are stated
with it. Nothing here depends on a vocabulary.
-/

namespace Zkc.Core

variable {S : Sig} {H A B : Type}

/-- On every path of permitted replies, each effect satisfies `here`, what the process returns
satisfies `onDone`, and how it stops satisfies `onHalt`. -/
def Process.Each (permitted : ∀ op, S.Reply op → Prop) (here : S.Op → Prop)
    (onDone : A → Prop) (onHalt : H → Prop) : Process S H A → Prop
  | .done a => onDone a
  | .halt why => onHalt why
  | .call op k => here op ∧ ∀ reply, permitted op reply → (k reply).Each permitted here onDone onHalt

namespace Process.Each

variable {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop} {onHalt : H → Prop}

/-- With no condition on an effect it is `Process.Every`. -/
theorem iff_every {onDone : A → Prop} :
    ∀ p : Process S H A,
      p.Each permitted (fun _ => True) onDone onHalt ↔ p.Every permitted onDone onHalt
  | .done _ => Iff.rfl
  | .halt _ => Iff.rfl
  | .call _ k =>
      ⟨fun each reply allowed => (iff_every (k reply)).mp (each.2 reply allowed),
       fun every => ⟨trivial, fun reply allowed => (iff_every (k reply)).mpr (every reply allowed)⟩⟩

/-- The results and the stops alone. -/
theorem every {onDone : A → Prop} :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt → p.Every permitted onDone onHalt
  | .done _, result => result
  | .halt _, stopped => stopped
  | .call _ _, each => fun reply allowed => every (each.2 reply allowed)

/-- From the results and the stops alone, with no condition on an effect. -/
theorem of_every {onDone : A → Prop} {p : Process S H A}
    (h : p.Every permitted onDone onHalt) : p.Each permitted (fun _ => True) onDone onHalt :=
  (iff_every p).mpr h

/-- Sequencing: the first process's results are those from which the rest holds. -/
theorem bind_iff {onDone : B → Prop} (p : Process S H A) (f : A → Process S H B) :
    (p.bind f).Each permitted here onDone onHalt ↔
      p.Each permitted here (fun a => (f a).Each permitted here onDone onHalt) onHalt := by
  induction p with
  | done a => exact Iff.rfl
  | halt why => exact Iff.rfl
  | call op k ih =>
      simp only [Process.bind, Process.Each]
      exact and_congr_right fun _ => forall_congr' fun reply => imp_congr_right fun _ => ih reply

/-- Weakening, of the permitted replies too: fewer replies are permitted, and more is allowed
at an effect, a result and a stop. -/
theorem mono {permitted' : ∀ op, S.Reply op → Prop} {here' : S.Op → Prop}
    {onDone onDone' : A → Prop} {onHalt' : H → Prop}
    (replies : ∀ op reply, permitted' op reply → permitted op reply)
    (effects : ∀ op, here op → here' op) (results : ∀ a, onDone a → onDone' a)
    (stops : ∀ why, onHalt why → onHalt' why) :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt →
      p.Each permitted' here' onDone' onHalt'
  | .done a, result => results a result
  | .halt why, stopped => stops why stopped
  | .call op _, each =>
      ⟨effects op each.1, fun reply allowed =>
        mono replies effects results stops (each.2 reply (replies op reply allowed))⟩

theorem bind {onDone : A → Prop} {onDone' : B → Prop} {p : Process S H A}
    {f : A → Process S H B} (first : p.Each permitted here onDone onHalt)
    (rest : ∀ a, onDone a → (f a).Each permitted here onDone' onHalt) :
    (p.bind f).Each permitted here onDone' onHalt :=
  (bind_iff p f).mpr (mono (fun _ _ allowed => allowed) (fun _ at_ => at_) rest (fun _ stopped => stopped) first)

/-- A map of the results. -/
theorem map_iff {onDone : B → Prop} (f : A → B) (p : Process S H A) :
    (p.map f).Each permitted here onDone onHalt ↔
      p.Each permitted here (fun a => onDone (f a)) onHalt := by
  rw [Process.map_eq_bind, bind_iff]
  exact Iff.rfl

theorem map {onDone : B → Prop} (f : A → B) {p : Process S H A}
    (h : p.Each permitted here (fun a => onDone (f a)) onHalt) :
    (p.map f).Each permitted here onDone onHalt :=
  (map_iff f p).mpr h

/-- A change of the stops. -/
theorem mapHalt_iff {H' : Type} {onDone : A → Prop} {onHalt : H' → Prop} (f : H → H') :
    ∀ p : Process S H A,
      (p.mapHalt f).Each permitted here onDone onHalt ↔
        p.Each permitted here onDone (fun why => onHalt (f why))
  | .done _ => Iff.rfl
  | .halt _ => Iff.rfl
  | .call _ k => by
      simp only [Process.mapHalt, Process.Each]
      exact and_congr_right fun _ => forall_congr' fun reply =>
        imp_congr_right fun _ => mapHalt_iff f (k reply)

/-- A recovery from the stops: the stops of the process are those from which the recovery
holds. -/
theorem recover_iff {H' : Type} {onDone : A → Prop} {onHalt : H' → Prop}
    (p : Process S H A) (f : H → Process S H' A) :
    (p.recover f).Each permitted here onDone onHalt ↔
      p.Each permitted here onDone (fun why => (f why).Each permitted here onDone onHalt) := by
  induction p with
  | done _ => exact Iff.rfl
  | halt _ => exact Iff.rfl
  | call _ k ih =>
      simp only [Process.recover, Process.Each]
      exact and_congr_right fun _ => forall_congr' fun reply => imp_congr_right fun _ => ih reply

theorem and {here' : S.Op → Prop} {onDone onDone' : A → Prop} {onHalt' : H → Prop} :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt →
      p.Each permitted here' onDone' onHalt' →
      p.Each permitted (fun op => here op ∧ here' op) (fun a => onDone a ∧ onDone' a)
        (fun why => onHalt why ∧ onHalt' why)
  | .done _, first, second => ⟨first, second⟩
  | .halt _, first, second => ⟨first, second⟩
  | .call _ _, first, second =>
      ⟨⟨first.1, second.1⟩, fun reply allowed => and (first.2 reply allowed) (second.2 reply allowed)⟩

/-- A loop: an invariant that each iteration keeps. -/
theorem iterate {inv : A → Prop} {step : Nat → A → Process S H A}
    (each : ∀ i a, inv a → (step i a).Each permitted here inv onHalt) :
    ∀ n i a, inv a → (Process.iterate n step i a).Each permitted here inv onHalt
  | 0, _, _, holds => holds
  | n + 1, i, a, holds =>
      bind (each i a holds) fun a' holds' => iterate each n (i + 1) a' holds'

end Process.Each

end Zkc.Core
