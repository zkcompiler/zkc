module

public import Demonstrandum.Game

/-!
# Laws of games

What holds of a game and its players whatever the game is.
-/

namespace Demonstrandum

public section

/-- A player within a budget is within every budget that is not below it at the names of the
game's classes: a budget is read at those names and at no other. -/
theorem Game.within_names (game : Game) {small large : Budget}
    (below : ∀ counted ∈ game.names, small counted ≤ large counted)
    {player : game.Player} (held : game.within small player) : game.within large player :=
  fun input entry member =>
    (held input entry member).mono (below entry.1 (List.mem_map.mpr ⟨entry, member, rfl⟩))

/-- A player within a budget is within every budget that is not below it. -/
theorem Game.within_mono (game : Game) {small large : Budget} (below : ∀ counted, small counted ≤ large counted)
    {player : game.Player} (held : game.within small player) : game.within large player :=
  game.within_names (fun counted _ => below counted) held

/-- Two budgets that agree at the names of a game's classes hold the same players within
them. -/
theorem Game.within_congr (game : Game) {first second : Budget}
    (same : ∀ counted ∈ game.names, first counted = second counted) (player : game.Player) :
    game.within first player ↔ game.within second player :=
  ⟨game.within_names fun counted member => (same counted member).le,
    game.within_names fun counted member => (same counted member).ge⟩

end

end Demonstrandum
