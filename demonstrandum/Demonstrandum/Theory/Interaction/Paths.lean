module

public import Demonstrandum.Theory.Interaction

/-!
# The values heard along a path

The lemmas of `Path.messages`, the values that a path hears in order: along no step, along a
step that hears and one that draws, and along two paths in sequence. They are simplification
lemmas of every module that follows a path.
-/

namespace Demonstrandum

variable {Message CoinType : Type} {Coin : CoinType → Type}

public section

@[simp] theorem Path.messages_nil : Path.messages ([] : Path Message CoinType Coin) = [] := rfl

@[simp] theorem Path.messages_heard (message : Message) (path : Path Message CoinType Coin) :
    Path.messages (.heard message :: path) = message :: Path.messages path := rfl

@[simp] theorem Path.messages_coin (type : CoinType) (value : Coin type)
    (path : Path Message CoinType Coin) :
    Path.messages (.coin type value :: path) = Path.messages path := rfl

/-- The values heard along two paths in sequence. -/
@[simp] theorem Path.messages_append (first second : Path Message CoinType Coin) :
    Path.messages (first ++ second) = Path.messages first ++ Path.messages second := by
  induction first with
  | nil => rfl
  | cons step rest holds => cases step <;> simp [holds]

end

end Demonstrandum
