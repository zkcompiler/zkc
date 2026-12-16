module

public import Demonstrandum.Theory.Compose.Heard
import Demonstrandum.Theory.Interaction.Paths

/-!
The values that a hearing hears on the way to an end, at small instances. A hearing that hears
a number and ends only at an even one hears only even numbers; one that ends at every number
does not, since it ends after an odd one. Two of the first in sequence hear only even numbers
by the rule of a sequence, and so does the first with its transcript through a function; a
sequence whose second part ends at every number does not.
-/

namespace DemonstrandumTests.Theory.Compose.Heard

open Demonstrandum

@[expose] public section

/-- A number heard: the hearing ends at an even one and rejects an odd one. -/
def evenOnly : Hearing Nat Unit (fun _ => Unit) Nat :=
  .hear fun said => if said % 2 = 0 then .done said else .reject

/-- A number heard: the hearing ends at every one. -/
def anyNumber : Hearing Nat Unit (fun _ => Unit) Nat := .hear fun said => .done said

/-- The hearing that ends only at an even number hears only even numbers. -/
theorem evenOnly_hears : evenOnly.HearsOnly (· % 2 = 0) := by
  intro path transcript reached message inside
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases reached
  · rename_i said
    simp only [evenOnly, Hearing.advance] at reached
    split at reached
    · rename_i even
      rcases rest with _ | ⟨_, _⟩
      · simp only [Path.messages, List.mem_singleton] at inside
        subst inside
        exact even
      · cases reached
    · rcases rest with _ | ⟨_, _⟩ <;> cases reached
  · cases reached

-- The control: the hearing that ends at every number ends after the number one.
example : ¬ anyNumber.HearsOnly (· % 2 = 0) := fun holds =>
  absurd (holds [.heard 1] 1 rfl 1 (by simp)) (by decide)

-- Two in sequence, by the rule of a sequence, and one with its transcript through a function.
example : (evenOnly.bind fun _ => evenOnly).HearsOnly (· % 2 = 0) :=
  evenOnly_hears.bind fun _ => evenOnly_hears
example : (evenOnly.map (· + 1)).HearsOnly (· % 2 = 0) := evenOnly_hears.map _

-- The control: a sequence whose second part ends at every number ends after zero and one.
example : ¬ (evenOnly.bind fun _ => anyNumber).HearsOnly (· % 2 = 0) := fun holds =>
  absurd (holds [.heard 0, .heard 1] 1 rfl 1 (by simp)) (by decide)

end

end DemonstrandumTests.Theory.Compose.Heard
