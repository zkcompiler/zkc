module

import Demonstrandum.Theory.Transport.Seeds

/-!
The stream of a path's frames, at a small instance.

A hearing hears a bit, draws two coins of one block, hears a second bit and draws one coin of the
next block (`hearing`). A seed is the count of the bits heard that are true, and the draw of a
seed at an index is ten times the seed and the index. Along `path` every coin is that draw at
the seed of the bits heard before it, at its index in its block, so the stream over the frames of
the path's bits returns the path and the hearing's end (`stream_of_path`); the stream evaluated
gives the same.

The control: a path over the same bits with one coin that is not the draw (`other`). The hearing
ends along it too, and the stream of its frames returns the path of the draws, not that path.
-/

namespace DemonstrandumTests.Theory.Transport.PathStream

open Demonstrandum

/-- A bit as one byte, zero or one. Any other byte is no frame. -/
def bits : Frames Bool where
  frame bit := [if bit then 1 else 0]
  next
    | 0 :: rest => some (false, rest)
    | 1 :: rest => some (true, rest)
    | _ => none
  nonempty _ := by simp
  readsBack bit rest := by cases bit <;> rfl
  canonical bytes bit rest found := by
    split at found
    · cases found; rfl
    · cases found; rfl
    · cases found

/-- A coin is a number. -/
abbrev Number : Unit → Type := fun _ => Nat

/-- A bit heard, two coins, a bit heard and one coin. -/
def hearing : Hearing Bool Unit Number (Bool × Nat × Nat × Bool × Nat) :=
  .hear fun first => .coin () fun one => .coin () fun two => .hear fun second =>
    .coin () fun three => .done (first, one, two, second, three)

/-- The seed of the bits heard: how many of them are true. -/
def seeds (heard : List Bool) : Nat := heard.count true

/-- The draw of a seed at an index: ten times the seed and the index. -/
def draw (index : Nat) (_ : Unit) (seed : Nat) : Option Nat := some (10 * seed + index)

/-- The path of the draws: one bit heard gives the seed one, two bits the seed two. -/
def path : Path Bool Unit Number :=
  [.heard true, .coin () 10, .coin () 11, .heard true, .coin () 20]

/-- Every coin of the path is the draw at the seed of the bits heard before it. -/
theorem path_hits (more : Path Bool Unit Number) (type : Unit) (value : Nat)
    (rest : Path Bool Unit Number) (split : path = more ++ .coin type value :: rest) :
    draw (Path.coinsSince more) type (seeds (Path.messages more)) = some value := by
  rcases more with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, more⟩⟩⟩⟩⟩
  all_goals first
    | (cases split; rfl)
    | (cases split)
    | (simp [path] at split)

-- The stream of the frames of the path's bits returns the path and the end.
example : stream (m := Id) draw seeds bits.next hearing [] none
    (bits.write (Path.messages path)) = some (path, (true, 10, 11, true, 20)) :=
  stream_of_path draw seeds bits hearing path _ rfl path_hits

-- The stream evaluated gives the same.
example : stream (m := Id) draw seeds bits.next hearing [] none [1, 1] =
    some (path, (true, 10, 11, true, 20)) := rfl

/-- A path over the same bits whose second coin is not the draw. -/
def other : Path Bool Unit Number :=
  [.heard true, .coin () 10, .coin () 12, .heard true, .coin () 20]

-- The control: the hearing ends along the other path too,
example : hearing.advance other = some (.done (true, 10, 12, true, 20)) := rfl

/-- The other path up to its second coin. -/
def front : Path Bool Unit Number := [.heard true, .coin () 10]

-- its coin at the second place of the block is not the draw,
example : draw (Path.coinsSince front) () (seeds (Path.messages front)) ≠ some 12 := by decide

-- and the stream of its frames returns the path of the draws.
example : stream (m := Id) draw seeds bits.next hearing [] none
    (bits.write (Path.messages other)) = some (path, (true, 10, 11, true, 20)) := rfl

end DemonstrandumTests.Theory.Transport.PathStream
