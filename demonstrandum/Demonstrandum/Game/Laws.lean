module

public import Demonstrandum.Game

/-!
# Laws of games

What holds of a game and its players whatever the game is.
-/

namespace Demonstrandum

public section

/-- A player within a budget is within every budget that is not below it. -/
theorem Game.within_mono (game : Game) {small large : Budget} (below : ∀ counted, small counted ≤ large counted)
    {player : game.Player} (held : game.within small player) : game.within large player :=
  fun input entry member => (held input entry member).mono (below entry.1)

end

end Demonstrandum
