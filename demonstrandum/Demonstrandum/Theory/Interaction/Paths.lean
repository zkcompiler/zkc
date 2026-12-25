module

public import Demonstrandum.Theory.Interaction

/-!
# The values heard along a path, and the coins since the last of them

The lemmas of `Path.messages`, the values that a path hears in order: along no step, along a
step that hears and one that draws, and along two paths in sequence. They are simplification
lemmas of every module that follows a path.

`Path.coinsSince` counts the coins at the end of a path after the last value heard: the index
of the next coin of the block that is open there. After a value heard it is zero
(`Path.coinsSince_heard`), and after a coin it is one more (`Path.coinsSince_coin`).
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

/-! ## The coins since the last value heard -/

/-- The coins at the end of a path, after the last value heard: the index of the next coin of the
open block. -/
@[expose] def Path.coinsSince (path : Path Message CoinType Coin) : Nat :=
  path.foldl (fun count step => match step with
    | .heard _ => 0
    | .coin _ _ => count + 1) 0

/-- The coins at the end of a path after a value heard: none. -/
theorem Path.coinsSince_heard (path : Path Message CoinType Coin) (message : Message) :
    Path.coinsSince (path ++ [.heard message]) = 0 := by
  simp only [Path.coinsSince, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The coins at the end of a path after a coin: one more. -/
theorem Path.coinsSince_coin (path : Path Message CoinType Coin) (type : CoinType)
    (value : Coin type) :
    Path.coinsSince (path ++ [.coin type value]) = Path.coinsSince path + 1 := by
  simp only [Path.coinsSince, List.foldl_append, List.foldl_cons, List.foldl_nil]

end

end Demonstrandum
