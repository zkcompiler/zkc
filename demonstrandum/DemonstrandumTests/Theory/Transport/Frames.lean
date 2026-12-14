module

import Demonstrandum.Theory.Transport.Frames

/-! A format of frames with one byte a message: what it reads and refuses, and the line
under a root. -/

namespace DemonstrandumTests.Theory.Transport.Frames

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

example : bits.write [true, false, true] = [1, 0, 1] := rfl
example : bits.parse [1, 0, 1] = some [true, false, true] := rfl
example : bits.parse [] = some [] := rfl
-- A byte that is no frame, anywhere, and the whole is no list.
example : bits.parse [1, 2, 0] = none := rfl

-- A line under a root: the root, the claim and the messages, each a frame.
example : framedLine bits bits bits (true, true, [false]) = [1, 1, 0] := rfl

example (key key' : Bool × List Bool) :
    framedLine bits bits bits (true, key) ≠ framedLine bits bits bits (false, key') :=
  framedLine_apart bits bits bits (by decide) key key'

example : Function.Injective fun key : Bool × List Bool => framedLine bits bits bits (true, key) :=
  framedLine_injective_at bits bits bits true

end DemonstrandumTests.Theory.Transport.Frames
