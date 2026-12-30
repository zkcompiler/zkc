module

public import Demonstrandum.Theory.Interaction

/-!
# A function of what two hearings in turn give

A function of what a hearing and then another give is a function of what the other gives
(`Hearing.map_bind`).

SKELETON: real.
-/

namespace Demonstrandum

public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {α β : Type}

/-- A function of what a hearing and then another give is a function of what the other gives. -/
theorem Hearing.map_bind {γ : Type} (after : α → Hearing Message CoinType Coin β)
    (change : β → γ) : (hearing : Hearing Message CoinType Coin α) →
    (hearing.bind after).map change = hearing.bind fun value => (after value).map change
  | .done _ => rfl
  | .reject => rfl
  | .hear next => by
    simp only [Hearing.bind, Hearing.map]
    exact congrArg _ (funext fun message => Hearing.map_bind after change (next message))
  | .coin type next => by
    simp only [Hearing.bind, Hearing.map]
    exact congrArg _ (funext fun value => Hearing.map_bind after change (next value))

end

end Demonstrandum
