module

public import Mathlib.Tactic.Common

/-!
# Frames: bytes that say where each message ends

A non-interactive proof is the bytes of what a verifier hears. A format of frames writes
each message as bytes of its own from which the message is read back off the front of any
longer bytes, with no knowledge of what comes after and of what the verifier expects there.
So the whole proof is read before anything else happens: bytes are the frames of exactly
one list of messages or of none.

The laws are the ones that a proof uses. A frame is never empty, so a list of messages has
a length that its bytes bound. A frame reads back before any rest. A read says what was
written: the bytes are the frame of the message followed by the rest. From these, writing
then reading a list gives the list, bytes that read as a list are what the list writes, and
writing is injective.

A line is the bytes that a hash is asked at: a root, a claim and the messages heard so far.
With the root and the claim framed as well, the line is injective in all three together, so
two roots have no line in common whatever their lengths.

SKELETON: real.
-/

namespace Demonstrandum

@[expose] public section

/-- A format of frames for messages: the bytes of one message, and a reader that takes one
message off the front of bytes. -/
structure Frames (Message : Type) where
  /-- The bytes of a message. -/
  frame : Message → List UInt8
  /-- The first message of bytes and the bytes after it. -/
  next : List UInt8 → Option (Message × List UInt8)
  nonempty : ∀ message, frame message ≠ []
  readsBack : ∀ message rest, next (frame message ++ rest) = some (message, rest)
  canonical : ∀ bytes message rest, next bytes = some (message, rest) →
    bytes = frame message ++ rest

namespace Frames

variable {Message : Type} (F : Frames Message)

/-- The bytes of a list of messages: their frames in order. -/
def write : List Message → List UInt8
  | [] => []
  | message :: rest => F.frame message ++ write rest

/-- Reads frames until the bytes are used up, at most as many as the fuel. -/
def parseWith : Nat → List UInt8 → Option (List Message)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, byte :: bytes =>
    match F.next (byte :: bytes) with
    | none => none
    | some (message, rest) => (message :: ·) <$> parseWith fuel rest

/-- The messages of bytes, or none where the bytes are not frames from end to end. -/
def parse (bytes : List UInt8) : Option (List Message) := F.parseWith bytes.length bytes

theorem next_nil : F.next [] = none := by
  cases found : F.next [] with
  | none => rfl
  | some read =>
    obtain ⟨message, rest⟩ := read
    have length := congrArg List.length (F.canonical _ _ _ found)
    simp only [List.length_nil, List.length_append] at length
    exact absurd (List.length_eq_zero_iff.mp (by omega)) (F.nonempty message)

theorem length_frame_pos (message : Message) : 0 < (F.frame message).length :=
  List.length_pos_iff.mpr (F.nonempty message)

theorem parseWith_write (messages : List Message) :
    ∀ fuel, (F.write messages).length ≤ fuel →
      F.parseWith fuel (F.write messages) = some messages := by
  induction messages with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons message messages ih =>
    intro fuel enough
    obtain ⟨byte, bytes, eq⟩ :
        ∃ byte bytes, F.frame message ++ F.write messages = byte :: bytes := by
      cases frame : F.frame message with
      | nil => exact absurd frame (F.nonempty message)
      | cons byte bytes => exact ⟨byte, bytes ++ F.write messages, rfl⟩
    have positive := F.length_frame_pos message
    simp only [write, List.length_append] at enough
    obtain ⟨fuel, rfl⟩ : ∃ less, fuel = less + 1 := ⟨fuel - 1, by omega⟩
    simp only [write, eq, parseWith]
    rw [← eq, F.readsBack]
    simp [ih fuel (by omega)]

/-- Written frames are read back as the list that was written, with nothing left. -/
theorem parse_write (messages : List Message) : F.parse (F.write messages) = some messages :=
  F.parseWith_write messages _ (Nat.le_refl _)

theorem write_of_parseWith :
    ∀ fuel bytes messages, F.parseWith fuel bytes = some messages → F.write messages = bytes
  | fuel, [], messages, parsed => by
    cases fuel <;> simp [parseWith] at parsed <;> subst parsed <;> rfl
  | 0, _ :: _, _, parsed => by simp [parseWith] at parsed
  | fuel + 1, byte :: bytes, messages, parsed => by
    simp only [parseWith] at parsed
    split at parsed
    · cases parsed
    · rename_i message rest found
      cases tail : F.parseWith fuel rest with
      | none => rw [tail] at parsed; cases parsed
      | some later =>
        rw [tail] at parsed
        cases parsed
        rw [write, write_of_parseWith fuel rest later tail]
        exact (F.canonical _ _ _ found).symm

/-- Bytes that are read as a list are the frames of that list: nothing reads that no list
writes. -/
theorem write_of_parse {bytes : List UInt8} {messages : List Message}
    (parsed : F.parse bytes = some messages) : F.write messages = bytes :=
  F.write_of_parseWith _ _ _ parsed

theorem write_injective : Function.Injective F.write := fun first second same => by
  have read := F.parse_write first
  rw [same, F.parse_write] at read
  exact (Option.some.inj read).symm

end Frames

section Line

variable {Root Claim Message : Type}

/-- The line of a cell under a root: the frame of the root, the frame of the claim, and the
frames of the messages heard so far. -/
def framedLine (roots : Frames Root) (claims : Frames Claim) (frames : Frames Message)
    (key : Root × Claim × List Message) : List UInt8 :=
  roots.frame key.1 ++ (claims.frame key.2.1 ++ frames.write key.2.2)

/-- A line is the line of one root, one claim and one list of messages. -/
theorem framedLine_injective (roots : Frames Root) (claims : Frames Claim)
    (frames : Frames Message) : Function.Injective (framedLine roots claims frames) := by
  rintro ⟨root, claim, heard⟩ ⟨root', claim', heard'⟩ same
  have read := roots.readsBack root (claims.frame claim ++ frames.write heard)
  simp only [framedLine] at same
  rw [same, roots.readsBack] at read
  obtain ⟨sameRoot, rest⟩ := Prod.mk.inj (Option.some.inj read)
  subst sameRoot
  have read' := claims.readsBack claim (frames.write heard)
  rw [← rest, claims.readsBack] at read'
  obtain ⟨sameClaim, sameHeard⟩ := Prod.mk.inj (Option.some.inj read')
  subst sameClaim
  rw [frames.write_injective sameHeard.symm]

/-- Under one root, a line is the line of one claim and one list of messages. -/
theorem framedLine_injective_at (roots : Frames Root) (claims : Frames Claim)
    (frames : Frames Message) (root : Root) :
    Function.Injective fun key : Claim × List Message =>
      framedLine roots claims frames (root, key) := fun _ _ same =>
  congrArg Prod.snd (framedLine_injective roots claims frames same)

/-- Two roots have no line in common, whatever their claims and messages. -/
theorem framedLine_apart (roots : Frames Root) (claims : Frames Claim) (frames : Frames Message)
    {root root' : Root} (different : root ≠ root') (key key' : Claim × List Message) :
    framedLine roots claims frames (root, key) ≠ framedLine roots claims frames (root', key') :=
  fun same => different (congrArg Prod.fst (framedLine_injective roots claims frames same))

end Line

end

end Demonstrandum
