module

public import Zkc.Core.Process.Process

@[expose] public section

/-!
What is given at each effect of a process.

`Process.Each permitted here onDone onHalt`: on every path of permitted replies, each effect
satisfies `here`, a result `onDone` and a stop `onHalt`. It is `Process.Every` with a condition
on the effects (`Process.Each.iff_every`). A condition on the permitted replies of an effect ("every
permitted reply here is such") is a condition on the effect, so there is no second one. It is
kept by sequencing, weakening, conjunction and iteration. Nothing here depends on a vocabulary.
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

theorem bind {onDone : A → Prop} {onDone' : B → Prop} :
    ∀ {p : Process S H A} {f : A → Process S H B}, p.Each permitted here onDone onHalt →
      (∀ a, onDone a → (f a).Each permitted here onDone' onHalt) →
      (p.bind f).Each permitted here onDone' onHalt
  | .done a, _, result, rest => rest a result
  | .halt _, _, stopped, _ => stopped
  | .call _ _, _, each, rest =>
      ⟨each.1, fun reply allowed => bind (each.2 reply allowed) rest⟩

theorem map {onDone : B → Prop} (f : A → B) :
    ∀ {p : Process S H A}, p.Each permitted here (fun a => onDone (f a)) onHalt →
      (p.map f).Each permitted here onDone onHalt
  | .done _, result => result
  | .halt _, stopped => stopped
  | .call _ _, each => ⟨each.1, fun reply allowed => map f (each.2 reply allowed)⟩

theorem mono {here' : S.Op → Prop} {onDone onDone' : A → Prop} {onHalt' : H → Prop}
    (effects : ∀ op, here op → here' op) (results : ∀ a, onDone a → onDone' a)
    (stops : ∀ why, onHalt why → onHalt' why) :
    ∀ {p : Process S H A}, p.Each permitted here onDone onHalt →
      p.Each permitted here' onDone' onHalt'
  | .done a, result => results a result
  | .halt why, stopped => stops why stopped
  | .call op _, each =>
      ⟨effects op each.1, fun reply allowed => mono effects results stops (each.2 reply allowed)⟩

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
