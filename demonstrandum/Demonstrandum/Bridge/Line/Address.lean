module

public import Demonstrandum.Bridge.Line.Chunks
import Quod.Bytes.Natural.Laws

/-!
# The address of a cell

A cell of the hash of a line is asked at bytes of three parts, each a frame of chunks: the
root of a deployment, the input of a run and the chunks heard so far.

The input of a run is the tag that a player chooses, the naturals of the instance that runs,
and the canonical bytes of the claim (`taggedInput`); the naturals are the frames of their
bytes (`naturalFrames`). The cell is the frame of the root, the frame of the input and the
frames of the chunks heard (`addressCell`), so a chunk heard after others is its frame appended
to the cell (`addressCell_append`). Every part of an input is bytes under a frame, so an input is
the input of one tag, one list of naturals and one claim's bytes (`taggedInput_injective`), with
no assumption on any of them.

SKELETON: real. The root of a deployment is bytes here. The line's unit computes it where the
verifier is built, from the canonical bytes of the code that its verifier links
(`Quod.Datum.Resolved.write`) and from the profile and the sizes, written there from their
naturals (`QuodLibrary.Transport.lineFields`). Owed and not stated: the canonical bytes of a
setup from its data.
-/

namespace Demonstrandum

@[expose] public section

/-- The naturals of an instance as bytes: the frames of the bytes of each natural, in order. -/
def naturalFrames (naturals : List Nat) : List UInt8 :=
  chunkFrames.write (naturals.map Quod.Datum.Bytes.writeNatural)

/-- The input of a run: the frames of the tag that a player chooses, of the naturals of the
instance and of the canonical bytes of the claim. -/
def taggedInput (tag : List UInt8) (naturals : List Nat) (claimBytes : List UInt8) :
    List UInt8 :=
  chunkFrames.write [tag, naturalFrames naturals, claimBytes]

/-- The cell of a root, an input and the chunks heard: the frame of the root, the frame of the
input and the frames of the chunks. -/
def addressCell (root input : List UInt8) (heard : List (List UInt8)) : List UInt8 :=
  framedLine chunkFrames chunkFrames chunkFrames (root, input, heard)

end

public section

/-- A chunk heard is its frame appended to the cell. -/
theorem addressCell_append (root input : List UInt8) (before : List (List UInt8))
    (chunk : List UInt8) :
    addressCell root input (before ++ [chunk]) =
      addressCell root input before ++ chunkFrames.frame chunk := by
  have writes : ∀ heard : List (List UInt8), chunkFrames.write (heard ++ [chunk]) =
      chunkFrames.write heard ++ chunkFrames.frame chunk := by
    intro heard
    induction heard with
    | nil => simp [Frames.write]
    | cons message rest ih => simp [Frames.write, ih]
  simp [addressCell, framedLine, writes]

/-- The bytes of naturals are the bytes of one list of naturals. -/
theorem naturalFrames_injective : Function.Injective naturalFrames := by
  intro naturals naturals' same
  have written := chunkFrames.write_injective same
  clear same
  induction naturals generalizing naturals' with
  | nil => cases naturals' with
    | nil => rfl
    | cons _ _ => cases written
  | cons natural rest ih => cases naturals' with
    | nil => cases written
    | cons natural' rest' =>
      simp only [List.map_cons, List.cons.injEq] at written
      rw [Quod.Datum.Bytes.writeNatural_injective natural natural' written.1, ih written.2]

/-- An input is the input of one tag, one list of naturals and one claim's bytes. -/
theorem taggedInput_injective {tag tag' claimBytes claimBytes' : List UInt8}
    {naturals naturals' : List Nat}
    (same : taggedInput tag naturals claimBytes = taggedInput tag' naturals' claimBytes') :
    tag = tag' ∧ naturals = naturals' ∧ claimBytes = claimBytes' := by
  have equal := chunkFrames.write_injective same
  simp only [List.cons.injEq, and_true] at equal
  exact ⟨equal.1, naturalFrames_injective equal.2.1, equal.2.2⟩

end

end Demonstrandum
