module

public import Demonstrandum.Bridge.Chunks

/-!
# The address of a cell

A cell of the hash of a line is asked at bytes of three parts, each a frame of chunks: the
root of a deployment, the input of a run and the chunks heard so far.

The root is computed from the public specification of a deployment: the version of the
encoding, the public semantics (what the verifier runs), the profile of the formats and of the
coins, the sizes, the setup and the purpose. Each field is the canonical bytes of what it
names, and the root is their frames in that order (`Public.root`). The purpose is what tells
two deployments of one verifier apart. The root is built before it is embedded in a verifier:
it is no digest of a verifier that holds it.

The input of a run is the tag that a player chooses, with the canonical bytes of the claim
(`taggedInput`). The cell is the frame of the root, the frame of the input and the frames of
the chunks heard (`addressCell`). Every part is bytes under a frame, so a cell is the cell of
one public specification, one tag, one claim's bytes and one list of chunks
(`addressCell_injective`): two deployments whose public fields differ anywhere have no cell
in common, with no assumption on any field.

SKELETON: real for fields that are bytes. Owed and not stated: the canonical bytes of the
public semantics computed from the linked code of a verifier (the canonical bytes of
definitions and of code in hand do not exist yet), and of a profile, sizes and a setup from
their data.
-/

namespace Demonstrandum

@[expose] public section

/-- The public specification of a deployment: each field is the canonical bytes of what it
names. -/
structure Public where
  /-- The version of the encoding. -/
  version : List UInt8
  /-- What the verifier runs, its public code. -/
  semantics : List UInt8
  /-- The formats and the coins. -/
  profile : List UInt8
  /-- The sizes. -/
  sizes : List UInt8
  /-- The setup, or the mark of none. -/
  setup : List UInt8
  /-- What tells two deployments of one verifier apart. -/
  purpose : List UInt8
  deriving DecidableEq

/-- The fields of a public specification, in order. -/
def Public.fields (spec : Public) : List (List UInt8) :=
  [spec.version, spec.semantics, spec.profile, spec.sizes, spec.setup,
    spec.purpose]

/-- The root of a deployment: the frames of the fields of its public specification. -/
def Public.root (spec : Public) : List UInt8 := chunkFrames.write spec.fields

/-- The input of a run: the frames of the tag that a player chooses and of the canonical bytes
of the claim. -/
def taggedInput (tag claimBytes : List UInt8) : List UInt8 := chunkFrames.write [tag, claimBytes]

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

theorem Public.fields_injective : Function.Injective Public.fields := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ same
  simp only [Public.fields, List.cons.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- A root is the root of one public specification. -/
theorem Public.root_injective : Function.Injective Public.root := fun _ _ same =>
  Public.fields_injective (chunkFrames.write_injective same)

/-- An input is the input of one tag and one claim's bytes. -/
theorem taggedInput_injective {tag tag' claimBytes claimBytes' : List UInt8}
    (same : taggedInput tag claimBytes = taggedInput tag' claimBytes') :
    tag = tag' ∧ claimBytes = claimBytes' := by
  have equal := chunkFrames.write_injective same
  simp only [List.cons.injEq, and_true] at equal
  exact equal

/-- The key of a cell is injective in the public specification, the tag, the claim's bytes and
the chunks, with no assumption. -/
theorem addressCell_injective :
    Function.Injective fun key : Public × (List UInt8 × List UInt8) × List (List UInt8) =>
      addressCell key.1.root (taggedInput key.2.1.1 key.2.1.2) key.2.2 := by
  rintro ⟨spec, ⟨tag, claimBytes⟩, heard⟩ ⟨spec', ⟨tag', claimBytes'⟩, heard'⟩ same
  have parts := framedLine_injective chunkFrames chunkFrames chunkFrames same
  simp only [Prod.mk.injEq] at parts
  obtain ⟨roots, inputs, rfl⟩ := parts
  obtain ⟨rfl, rfl⟩ := taggedInput_injective inputs
  rw [Public.root_injective roots]

/-- Two public specifications that differ have no cell in common, whatever the inputs and the
chunks heard: two purposes of one verifier give two roots and no common cell. -/
theorem addressCell_apart {spec spec' : Public} (different : spec ≠ spec')
    (input input' : List UInt8) (heard heard' : List (List UInt8)) :
    addressCell spec.root input heard ≠ addressCell spec'.root input' heard' :=
  framedLine_apart chunkFrames chunkFrames chunkFrames
    (fun same => different (Public.root_injective same)) (input, heard) (input', heard')

end

end Demonstrandum
