module

import Demonstrandum.Bridge.Line
import Demonstrandum.Bridge.Chunks

/-! The bound of a verifier on hashed lines, on a small interaction with one coin between
two heard values: a record of soundness with the unit for a witness
gives the bound for any check in code that is the verifier of the line. Then the theory's
side of that equation for a reader of chunks. The table and the check stay free here; a
check that is the meaning of a program comes with the program. -/

namespace DemonstrandumTests.Bridge.Line

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- The coin of a type: a natural up to the type. -/
abbrev Draw (bound : Nat) : Type := Fin (bound + 1)

/-- A value is heard, a bit is said, and a second value is heard. It is accepted only for a
claim that holds. -/
def honest : Interaction Nat Nat Draw Bool (Nat × Nat) Unit where
  hearing := fun _ => .hear fun first => .coin 1 fun _ => .hear fun second => .done (first, second)
  accepts := fun claim _ _ => claim = true

/-- The record of soundness of the interaction, over the backward maps of soundness. -/
noncomputable def sound :
    RoundByRound honest (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True)
      (Backward.unit Nat Nat Draw Bool) (fun _ _ => 0) where
  holds := fun claim _ _ => claim = true
  start := fun _ _ held => ⟨(), rfl, held⟩
  heard := fun _ _ _ _ held => ⟨(), rfl, held⟩
  finish := fun _ _ _ _ _ _ accepted _ => ⟨(), rfl, accepted⟩
  bound := fun claim path _ _ _ =>
    le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun drawn _ lost =>
      lost.choose_spec.2 ⟨(), Backward.unit_along claim drawn.1 path _, lost.choose_spec.1⟩)

/-- A line that writes the claim before the values heard. -/
def write (key : Bool × List Nat) : List Nat := (if key.1 then 1 else 0) :: key.2

theorem write_injective : Function.Injective write := by
  rintro ⟨claim, heard⟩ ⟨claim', heard'⟩ same
  simp only [write, List.cons.injEq] at same
  obtain ⟨sameClaim, rfl⟩ := same
  cases claim <;> cases claim' <;> simp_all

-- The interaction has one block.
theorem oneBlock (claim : Bool) : (honest.hearing claim).blocksAtMost 1 := fun _ _ _ => trivial

-- Any check in code that is the verifier of the line has the bound, here with no error.
example {v : Vocabulary} {A : Type} (drawing : Drawing Nat Draw)
    (a : OracleTable v (List Nat) drawing.Seed) (installed : a.assembly.valid = true)
    (read : A → Bool × Option (List Nat)) (check : A → StateT a.model.world.State ProbComp Bool)
    (same : ∀ input cache, (check input).run' (a.state cache) =
      lineScore honest drawing write (fun claim => claim = true) (read input) cache) :
    (a.model.search check).bounded fun budget =>
      ((budget a.charge + 1 : Nat) : ENNReal) * (drawing.ratio * 0) :=
  a.line_bound honest (fun claim => claim = true) sound 1 oneBlock 0 (fun _ _ => le_rfl)
    drawing write write_injective installed read check same

/-- A claim and one chunk, accepted where the claim holds. -/
def heard : Interaction (List UInt8) Nat Draw Bool (List UInt8) Unit where
  hearing := fun _ => .coin 1 fun _ => .hear fun chunk => .done chunk
  accepts := fun claim _ _ => claim = true

/-- The line of a claim and chunks under a root: each a chunk by its length. -/
def line (root : List UInt8) (key : Bool × List (List UInt8)) : List UInt8 :=
  framedLine chunkFrames chunkFrames chunkFrames (root, [if key.1 then 1 else 0], key.2)

-- A reader of chunks behind the guard, asking the random function at the framed line of
-- what it has read, is the verifier of the line at the parsed proof.
example (drawing : Drawing Nat Draw) (root : List UInt8) (claim : Bool) (bytes : List UInt8)
    (cache : (List UInt8 →ₒ drawing.Seed).QueryCache) :
    lineOutcome heard.accepts (fun claim => claim = true) claim <$>
        (chunkFrames.guarded drawing.draw
          (fun before => (List UInt8 →ₒ drawing.Seed).randomOracle (line root (claim, before)))
          (heard.hearing claim) bytes).run cache =
      lineScore heard drawing (line root) (fun claim => claim = true)
        (claim, chunkFrames.parse bytes) cache :=
  chunkFrames.guarded_score heard drawing (line root) _ claim bytes cache

end DemonstrandumTests.Bridge.Line
